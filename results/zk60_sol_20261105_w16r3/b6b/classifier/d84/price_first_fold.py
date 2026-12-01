"""Count the installed /2 first fold and price it with retained host measurements.

No proof, model arrays, compiler, or accelerator is needed. The geometry census
follows the native /2 layout and slot builders. It is a source-derived count,
not a new instrumented count taken during a proof.
"""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[5]
PHASE = ROOT / 'results/zk60_astra_20261026/app_small_receipt_20261129/REVISION2_PHASES.json'
MTL = ROOT / 'results/zk60_metal_20261031/logs/m18field/bench.log'
DISPATCH = ROOT / 'results/zk60_metal_20261031/logs/m6_probe/probe.log'
METAL_NOTES = ROOT / 'results/zk60_metal_20261031/README.md'
WIDTH, PAD, K, BLOCKS = 1 << 20, 275, 7, 26
NATIVE_ROW = 1 << 14


def count_terms():
    """Source geometry from Shape/AccuracyIds and the private tables of the 23 slots."""
    domain_log = dict(T=7, Ht=12, L=14, D=19, Q=19, Kv=17, S=19, F=21, Tab=14)
    a_names = {
        'T': 'D DSQ DM DSQM', 'Ht': 'MX SUM', 'L': 'LIMB LIMBM',
        'D': 'X Y NR0 NR1 NS0 NS1 AO RAL0 RAL1 X1 YM MR0 MR1 MS0 MS1 Z RDL0 RDL1 X2',
        'Q': 'Q RQL QR RQRL O RO', 'Kv': 'K RKL V RVL KR RKRL',
        'S': 'S RSL0 RSL1 ZSEL E P SR SG', 'F': 'G RGL0 RGL1 ASCALED U RU H HT RH',
        'Tab': ' '.join(f'table{i}' for i in range(16)),
    }
    # H helpers in the native plane order. The table list here also includes
    # the zero-sum pair u, which has its own evaluation site in slot 20.
    h_sizes = dict(L=1, D=10, Q=3, Kv=3, S=5, F=5, Tab=17)
    a, h = {}, {}
    pos = 0
    for dom, words in a_names.items():
        for name in words.split():
            log = domain_log[dom]
            a[name] = (pos, log)
            pos += max(NATIVE_ROW, 1 << log)
    assert pos == 2280 * NATIVE_ROW
    pos = 0
    for dom, count in h_sizes.items():
        h[dom] = []
        for _ in range(count):
            log = domain_log[dom]
            stride = max(NATIVE_ROW, 1 << log)
            h[dom].extend(((pos, log), (pos + stride, log)))
            pos += 2 * stride
    assert pos == 2516 * NATIVE_ROW
    av = list(a.values()) + [a[n] for n in 'X X1 Y Y Y QR KR P V O YM YM H X X2 Q K D DM E ZSEL'.split()]
    av += [(a[n][0] + j * (1 << 7), 7) for n in ('LIMB', 'LIMBM') for j in range(9)]
    hv = [part for parts in h.values() for part in parts]
    assert len(av) == 111 and len(hv) == 2 * 44
    terms = []

    def push(parts, base, evaluate):
        for offset, log in parts:
            logical, limit = 0, 1 << log
            while logical < limit:
                col = offset + logical
                span = min(WIDTH, 1 << ((limit-logical).bit_length()-1),
                           (logical & -logical) or WIDTH, (col & -col) or WIDTH)
                assert span and col % span == 0 and span <= WIDTH
                terms.append((base + col // WIDTH, span.bit_length() - 1, evaluate))
                logical += span

    for parts, words, sites, base in ((av, 2280 * NATIVE_ROW, 111, 0), (hv, 2516 * NATIVE_ROW, 44, 36)):
        push(parts, base, True)
        push(((words + j, 0) for j in range(2*sites)), base, False)
    push(hv, 36, False)  # The all-ones H LogUp balance, including the zero-sum pair.
    assert sum(1 << log for _, log, eval_ in terms if eval_) == sum(1 << log for _, log in av+hv)
    assert max(row for row, _, _ in terms) == 75
    return terms


def price():
    terms = count_terms()
    hist = {key: dict(sorted(Counter(log for _, log, ev in terms if ev == is_eval).items()))
            for key, is_eval in [('pointed', True), ('all_ones', False)]}
    per_round, first_mixed_lane_product = [], 0
    for r in range(K):
        calls = 0
        for _, log, evaluate in terms:
            calls += r + 4  # row equality, scale, three monomial products
            if evaluate:
                lo, hi = min(8, log), max(0, log-8)
                calls += 2 * ((1 << lo)-1) + (1 << hi)*(hi + 2) + 2 * (1 << log)
                if r == 0:
                    first_mixed_lane_product += 2 * (1 << log)
        per_round.append(calls)
    # Clock starts before proof-source validation; a commitment, RNG, and all
    # BAT openings are outside this measured first_fold, as the clock patch shows.
    dense_outputs_by_round = [(1 << j) * (WIDTH+PAD) for j in range(K-1, -1, -1)]
    dense = sum(dense_outputs_by_round)
    # Calling source_word twice does not read the absent 52 base rows.
    validation_bytes = 76 * (WIDTH+PAD) * 8
    dense_bytes = validation_bytes + dense_outputs_by_round[0]*16 + sum(dense_outputs_by_round[1:])*48
    evaluation_span = sum(1 << log for _, log, ev in terms if ev)
    balance_span = sum(1 << log for _, log, ev in terms if not ev)
    sparse_reads = 2 * (evaluation_span + balance_span)
    # On round zero the right row is absent for low rows 12..63. Padded
    # Fp2 rows already exist for every later round. Point tables are local.
    sparse_first_physical = sum((1 << log) * (1 + ((row % 64) < 12)) for row, log, _ in terms)
    sparse_bytes = sparse_first_physical * 8 + (K-1) * sparse_reads * 16
    # Mask total (2), epsilon*target (1), Mask::round (4+2r), scale by
    # epsilon (3) and Horner advance (2) each round. pow()/inv() separately.
    scalar_fp2 = 3 + sum(9 + 2*r for r in range(K))
    inv_count = 1+K
    pow_base_mul = lambda n: n.bit_length() + n.bit_count()
    scalar_fp = inv_count + inv_count*pow_base_mul(0xffffffff00000001-2)
    scalar_fp += 2*pow_base_mul(K) + sum(pow_base_mul(i) for i in range(K))
    labels = [('shape',40),('a',32),('h',32),('mask',32),('target',16),('mask-sum',16)]
    blake_inputs = [48+len('b6b-source-fold-'+label)+n for label,n in labels]+[47]
    blake_inputs += [48+len('b6b-source-fold-round')+32, 47] * K
    assert max(blake_inputs) < 1024
    blake_blocks = sum((n+63)//64 for n in blake_inputs)

    phase = json.loads(PHASE.read_bytes())
    assert phase['source']['tag'] == 'w16b6b-dev-v2'
    sub = phase['prove']['subphases']
    assert sub['first_fold']['intervals'] == BLOCKS and sub['first_batch_round']['intervals'] == BLOCKS*K
    cf = sub['first_fold']['seconds']/BLOCKS
    cr = sub['first_batch_round']['seconds']/BLOCKS
    serial_remainder = cf-cr
    mtl_fp2 = [float(x) for x in re.findall(r'Goldilocks Fp2 \(today\): .*?, ([\d.]+) G mul/s', MTL.read_text())]
    assert mtl_fp2 == [31.9, 34.7]
    warm_dispatch_ms = [.219, .230]
    assert all(f'{ms:.3f} separate' in DISPATCH.read_text() for ms in warm_dispatch_ms)
    # Current Fp2 mul uses four variable Fp multiplies and one times the
    # nonresidue. The mixed multiply has only two when specialized, so
    # quote generic source counts and an equivalent device model separately.
    sparse_fp2 = sum(per_round)
    all_fp2 = sparse_fp2+dense+scalar_fp2
    mixed = first_mixed_lane_product+dense_outputs_by_round[0]
    generic_equiv = 5*all_fp2+scalar_fp
    mixed_equiv = generic_equiv-3*mixed
    fp2_equiv_candidate = mixed_equiv/5
    optimistic_gb_s = 730.0  # M3 Ultra staged NTT memory passes, not sparse fold.
    assert '730 GB/s' in METAL_NOTES.read_text()
    roof = [fp2_equiv_candidate/(rate*1e9) for rate in reversed(mtl_fp2)]
    bytes_model = sparse_bytes+dense_bytes+validation_bytes
    roof_mem = bytes_model/(optimistic_gb_s*1e9)
    submit = [2*K*ms/1000 for ms in warm_dispatch_ms]
    # Deliberate range, not a measurement of a new Metal kernel. Separate
    # dispatches for the dependent reduction and fold; both can be queued.
    device_range = [max(roof[0]/.35, roof_mem/.5)+submit[0], max(roof[1]/.15, roof_mem/.25)+submit[1]]
    groups = phase['prove']['groups']
    device_proxy = (phase['prove']['wide_metal']['seconds'] + groups['slots']['metal_round_ns']/1e9)
    tagged_marked_cpu = sum(group.get('process_cpu_seconds', 0) for group in groups.values())
    # This old tagged CPU loop is serial and draws a new salt for each leaf.
    # Use it only as an order-of-magnitude small CPU hash time proxy.
    cpu_salt_leaf_s = (sub['salt_A']['seconds']+sub['salt_H']['seconds'])/(BLOCKS * 2 * (1 << 21))
    return {
      'scope': 'Price only. No CPU or Metal prototype, proof, build or throughput run. Counts are for native /2 trained T128 blocks; times are models calibrated to retained M3 Ultra evidence.',
      'phase_source_commit':phase['source']['commit'], 'blocks':BLOCKS,
      'inputs_sha256':{p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in (PHASE,MTL,DISPATCH,METAL_NOTES)},
      'geometry':{'committed_A_H_rows':[36,40],'extent':128,'width':WIDTH,'pad':PAD,'rounds':K,'evaluation_sites_A_H':[111,44],
                  'H_all_ones_balance_claims':1,'split_terms_total':len(terms),'split_terms_by_log':hist},
      'count_per_block':{'sparse_round_fp2_multiplications':per_round,'sparse_fp2_total':sparse_fp2,'dense_fold_outputs_by_round':dense_outputs_by_round,
         'dense_fold_fp2_multiplications':dense,'serial_scalar_fp2_multiplications':scalar_fp2,'serial_base_fp_multiplications_source_upper':scalar_fp,
         'pointed_slice_total_words':evaluation_span,'all_ones_slice_total_words':balance_span,
         'full_fp2_multiply_calls_current_source':all_fp2,'base_field_mult_equivalents_without_mixed_optimization':generic_equiv,
         'base_field_mult_equivalents_with_mixed_optimization':mixed_equiv,'round0_mixed_multiply_opportunities':mixed,
         'small_fiat_shamir_blake3_hashes':len(blake_inputs),'blake3_input_bytes':sum(blake_inputs),'blake3_64B_compressions':blake_blocks,
         'merkle_hashes_inside_fold_clock':0,'source_validation_read_bytes':validation_bytes,'dense_traffic_bytes_no_cache_credit':dense_bytes,
         'sparse_traffic_bytes_no_cache_credit':sparse_bytes},
      'cpu':{'measured_whole_first_fold_seconds_per_block':cf,'measured_8_worker_sparse_round_seconds_per_block':cr,
         'measured_outside_round_kernel_seconds_per_block_upper_bound_for_current_serial_part':serial_remainder,
         'measured_outside_round_kernel_share':serial_remainder/cf,'effective_sparse_source_fp2_calls_per_second':sparse_fp2/cr,
         'dense_effective_fp2_calls_per_second_if_all_residual_time_is_assigned_to_dense':dense/serial_remainder,
         'serial_salt_plus_leaf_proxy_seconds_per_hash':cpu_salt_leaf_s,
         'small_transcript_hash_order_of_magnitude_seconds_per_block':blake_blocks*cpu_salt_leaf_s,
         'cpu_tiled_dense_only_seconds_per_block_at_assumed_2x_to_4x':[cr+serial_remainder/4,cr+serial_remainder/2]},
      'metal':{'measured_fp2_chain_giga_multiplies_per_second':mtl_fp2,'memory_pass_reference_gb_per_second':optimistic_gb_s,
         'mixed_normalized_arithmetic_floor_seconds_per_block':roof,'traffic_time_at_reference_rate':roof_mem,
         'warm_two_submissions_per_round_seconds_per_block':submit,'both_bulk_kernels_model_seconds_per_block':device_range,
         'both_bulk_kernels_utilization_assumptions':{'arithmetic_fraction':[.15,.35],'bandwidth_fraction':[.25,.50]},
         'price_excludes_new_residency_copy_buffer_and_stream_contention_cost':True,
         'first_fold_message_and_pad_buffer_bytes':dense_outputs_by_round[0]*16,
         'serial_hash_policy':'Keep the canonical host transcript. The M6 batched FS control is a latency proxy, not a proposed GPU hash relocation.'},
      'dependencies':{'serial_current':'The source scan, Fp2 materialization and in-place folds are outside the eight-worker kernel. The time residual is not an isolated serial microbenchmark.',
         'serial_after_tiling':'Mask evaluation and target update, ordered tile reduction, 21 short hashes, seven challenge barriers. No cross-round reordering. Source validation can also be reduced over fixed tiles.',
         'same_request_overlap':'None for the first fold with its own A/H commits or W2 encoding. They are data-dependent.',
         'cross_request_overlap':'Possible if another independent request has queued GPU work and enough CPU cores/resident memory remain. Full hiding is not implied by active worker count or by per-request wall clocks.',
         'measured_known_device_work_seconds_per_tagged_request_proxy':device_proxy,
         'one_peer_ideal_overlap_against_this_measured_subset_seconds':min(cf*BLOCKS,device_proxy),
         'five_peer_ideal_overlap_against_this_measured_subset_seconds':min(cf*BLOCKS,5*device_proxy),
         'scope_of_overlap_proxy':'Wide Metal timer plus slot device-round timer from disjoint phases. Not an exhaustive busy trace or a measured overlap amount. Overlapping peers or common bandwidth can lower useful cover.',
         'tagged_marked_process_cpu_seconds_per_request':tagged_marked_cpu,
         'illustrative_32_core_cpu_service_seconds_per_request_before_other_work':tagged_marked_cpu/32,
         'throughput_check':'Use Astra’s matched D65 stream to separate CPU saturation, accelerator busy intervals and queueing, proof verification, and startup/drain. Under D86 compute matched optimized unproved inference throughput over verified proof throughput. Neither throughput nor the overhead ratio follows from this model.'},
      'reference_native_proving_seconds':phase['prove']['native_seconds'],
      'reference_prover_command_seconds':phase['native_prover_total'],
    }


if __name__ == '__main__':
    print(json.dumps(price(), indent=2))
