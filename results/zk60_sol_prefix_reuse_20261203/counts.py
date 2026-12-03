#!/usr/bin/env python3
"""Source-derived workload and reuse counts. Does not build or time anything."""

import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
NATIVE = Path('ops/zkp-mvp/gpu-metal/hashline/src/private_block')
HEADLINE = Path('results/zk60_astra_d101_headline_20261203')
INPUTS = [
    NATIVE / p for p in ('shape.rs', 'trained_block.rs', 'witness_accuracy.rs',
                         'joint_boundary.rs', 'd101_j31_stream.rs',
                         'token_io/classify.rs', 'token_io/stage_out_c.rs')
] + [HEADLINE / 'J.json', HEADLINE / 'J31.json']


def raw(p):
    return (ROOT / p).read_bytes()


def read(p):
    return raw(p).decode()


def rust_nat(s, name):
    return int(re.search(rf'\bconst {name}: usize = (\d+);', s)[1])


def const_array_len(s, name):
    return int(re.search(rf'\bconst {name}: \[u64; (\d+)\]', s)[1])


def geometry(s, symbol, blocks):
    row = re.search(rf'AccuracyProfile\{{profile:{symbol},[^\n]+', s)[0]
    g = {key: int(re.search(rf'\b{key}:(\d+)', row)[1]) for key in
         ('tokens', 'width', 'hidden', 'q_heads', 'head_dim', 'kv_heads')}
    g['blocks'] = blocks
    return g


def count(g, prefix, batch):
    t, blocks, d, f = [g[k] for k in ('tokens', 'blocks', 'width', 'hidden')]
    q, kv = (g['head_dim'] * g[k] for k in ('q_heads', 'kv_heads'))
    token_mac = blocks * d * (2 * q + 2 * kv + 3 * f)
    suffix = t - prefix
    pair = lambda n: n * (n + 1) // 2
    dense_score_retained = t * t - prefix * prefix
    assert dense_score_retained == prefix * suffix + suffix * t
    gross_mac = prefix * token_mac
    batch_net = gross_mac * (batch - 1)
    return dict(geometry=g, batch_requests=batch, prefix_positions=prefix,
                remaining_original_positions=suffix,
                projection_ffn_mac_per_position=token_mac,
                projection_ffn_mac_T128=t * token_mac,
                projection_ffn_mac_saved_per_request_if_cache_preverified=gross_mac,
                projection_ffn_mac_saved_in_batch_charging_one_prefix=batch_net,
                projection_ffn_mac_saved_per_request_charging_one_prefix=batch_net // batch,
                projection_ffn_mac_amortization_fractional_remainder=batch_net % batch,
                qk_pairs_per_head_layer=dict(baseline=t*t, cached=prefix*prefix,
                                             retained=dense_score_retained,
                                             retained_prefix_query_suffix_key=prefix*suffix,
                                             retained_suffix_query_all_keys=suffix*t),
                pv_causal_pairs_per_head_layer=dict(baseline=pair(t), cached=pair(prefix),
                                                    retained=pair(t)-pair(prefix)),
                qk_mac_saved_per_request=prefix*prefix*q*blocks,
                pv_mac_saved_per_request=pair(prefix)*q*blocks,
                prefix_qk_future_check_mac_per_request=prefix*suffix*q*blocks,
                stored_rotated_q_k_and_v_int16_raw_bytes=2*prefix*(q+2*kv)*blocks,
                stored_rotated_k_and_v_only_int16_raw_bytes=2*prefix*(2*kv)*blocks)


def main():
    s = read(NATIVE / 'token_io/classify.rs')
    prefix = sum(const_array_len(s, k) for k in
                 ('CATEGORY_TEMPLATE_HEAD', 'CATEGORY_TEMPLATE_TAIL', 'QUERY_SEXUAL'))
    suffix = len(re.search(r'fn policy_shieldstral_category\b.*?suffix: vec!\[([^]]+)\]', s, re.S)[1].split(','))
    shape = read(NATIVE / 'shape.rs')
    boundary = read(NATIVE / 'joint_boundary.rs')
    j = geometry(shape, 'W16B6B_SHIELD_T128_H24_V2', rust_nat(boundary, 'BLOCKS'))
    j31 = geometry(shape, 'W16B6B_8B_T128_H24_V2', rust_nat(boundary, 'LLAMA_8B_BLOCKS'))
    run = json.loads(read(HEADLINE / 'J.json'))
    run31 = json.loads(read(HEADLINE / 'J31.json'))
    content = [r['content_tokens'] for r in run['requests'] if r['phase'] == 'steady']
    n = len(content)
    t = j['tokens']
    total = n*t
    required = n*(prefix+suffix)+sum(content)
    n31, leftover = divmod(run31['windows']['queue_to_last_proof']['positions'], j31['tokens'])
    assert leftover == 0 and n31 <= run31['verified']
    assert (prefix, suffix, n, sum(content), t, j31['tokens'], n31) == (72, 1, 48, 822, 128, 128, 6)
    assert n == run['verified_steady']
    assert total == run['windows']['steady']['proved_positions']
    assert sum(content) == run['windows']['steady']['content_positions']
    print(json.dumps(dict(
        source_sha256={str(p): hashlib.sha256(raw(p)).hexdigest() for p in INPUTS},
        workload_J=dict(prefix=prefix, suffix=suffix, requests=n, total_positions=total,
                        fixed_template_positions=n*(prefix+suffix),
                        reusable_prefix_positions=n*prefix, content_positions=sum(content),
                        trailing_pad_positions=total-required, min_content=min(content),
                        max_content=max(content), min_required=prefix+min(content)+suffix,
                        max_required=prefix+max(content)+suffix,
                        hypothetical_T96_positions=96*n, hypothetical_T96_pad=96*n-required),
        J=count(j,prefix,n), J31_dimensions_only=count(j31,prefix,n31),
        scope='MACs count scalar model/witness arithmetic, not field proofs, timing, or receipt size. '
              'The 72-position case for J31 is a hypothetical portability count, not part of its synthetic run.'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
