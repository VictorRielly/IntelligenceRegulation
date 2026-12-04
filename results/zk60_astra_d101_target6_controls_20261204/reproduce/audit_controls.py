"""Bind the detached source counters and fixed public A/H roots to accepted proofs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

PROFILES = [('W16R2', 'legacy', 0), ('/1', 'v1', 26), ('/2', 'v2', 26), ('J', 'joint', 26)]
SALT_BYTES = 1 << 26
BLOCK = 8192
PREFIX = 'D101_T6_'


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def histogram(counter):
    return [{'fields': list(k) if isinstance(k, tuple) else k, 'count': n} for k, n in sorted(counter.items())]


def counters(lines, blocks):
    roles = Counter()
    observed = Counter()
    scoped = Counter()
    seed = Counter()
    refills = Counter()
    tails = Counter()
    geometry = Counter()
    scalar_geometry = Counter()
    block_paths = Counter()
    for line in lines:
        if PREFIX not in line:
            continue
        marker, data = line.split(PREFIX, 1)[1].split(' ', 1)
        fields = dict(part.split('=', 1) for part in data.strip().split())
        def numbers(*names):
            return tuple(int(fields[name]) for name in names)
        if marker == 'ORACLE':
            role = fields['role']
            rows, width, log, active, salts, nbytes = numbers('rows','width','log','active','salts','bytes')
            assert active in (0, 1) and nbytes == 32 * salts and salts == 1 << log
            observed[role, active] += 1
            geometry[role, rows, width, log, active] += 1
            if active:
                assert (role, rows) in (('A',36), ('H',40)) and (width, log, nbytes) == (1<<20, 21, SALT_BYTES)
                roles[role] += 1
        elif marker == 'SCALAR':
            role = fields['role']
            rows,width,log,salts,nbytes = numbers('rows','width','log','salts','bytes')
            assert salts == 1 << log and nbytes == 32*salts
            scalar_geometry[role,rows,width,log] += 1
        elif marker == 'BLOCK':
            compact, = numbers('compact')
            assert compact in (0,1)
            block_paths[compact] += 1
        elif marker == 'SCOPE':
            role = fields['role']
            owned, active, pads, checks, cap, size = numbers('owned','active','pads','checks','capacity','len')
            assert owned in (0,1) and active in (0,1) and cap >= size
            if owned or active:
                assert owned == active == 1 and role in ('A','H') and (pads,checks,cap,size)==(275,275,1<<21,1<<21)
            scoped[role, active] += 1
        elif marker == 'ENTROPY':
            assert numbers('acquisitions','bytes') == (1,32)
            seed[fields['role']] += 1
        elif marker == 'BULK':
            salts, nbytes, buf, got, expected = numbers('salts','bytes','from_buffer','refills','expected_refills')
            assert (salts, nbytes) == (1<<21, SALT_BYTES) and 0 <= buf <= BLOCK and buf % 8 == 0
            assert got == expected == (nbytes - buf + BLOCK - 1) // BLOCK
            refills[buf, got] += 1
        elif marker == 'TAIL':
            buf, got, nbytes, pos, unread = numbers('buffered','refills','bytes','final_pos','unread')
            assert nbytes == SALT_BYTES and 0 < pos <= BLOCK and pos % 8 == 0
            assert unread == BLOCK - pos == buf + got * BLOCK - nbytes
            tails[buf, got, pos, unread] += 1
        else:
            raise ValueError(marker)
    expected_roles = Counter({'A':blocks, 'H':blocks}) if blocks else Counter()
    assert block_paths == (Counter({1:blocks}) if blocks else Counter({0:26}))
    assert roles == seed == expected_roles and observed == scoped
    assert sum(refills.values()) == sum(roles.values())
    by_refills = Counter()
    for (buf, got, _, _), count in tails.items():
        by_refills[buf, got] += count
    assert refills == by_refills
    return dict(active_roles=dict(roles), successful_32_byte_seed_reads=dict(seed), observed_geometry=histogram(geometry),
                external_oracle_calls=sum(observed.values()), scalar_geometry=histogram(scalar_geometry),
                scalar_oracle_calls=sum(scalar_geometry.values()), legacy_core_blocks=block_paths[0],compact_core_blocks=block_paths[1],
                active=sum(roles.values()), salt_payload_bytes=SALT_BYTES * sum(roles.values()),
                stock_refills=sum(key[1]*count for key,count in refills.items()),
                buffered_refills_final_pos_unread=histogram(tails))


def fixed_roots(arm, tag, n):
    base = arm / 'positive-controls'
    record = read(base / (tag + '-accepted.json'))
    assert record['honest_verified'] and len(record['frames']) == n + 2 and len(record['refusals']) == 3
    log, = [log for log in base.glob(tag + '-*/native.log') if digest(log) == record['native_log_sha256']]
    pattern = r'D101_T6_FIXED_ROOTS block=(\d+) A=([0-9a-f]{64}) H=([0-9a-f]{64})'
    rows = re.findall(pattern, log.read_text())
    roots = {}
    for k, a, h in rows:
        pair = dict(A=a, H=h)
        # Serialization and verified readback may encode the same public frame again.
        assert int(k) not in roots or roots[int(k)] == pair
        roots[int(k)] = pair
    assert sorted(roots) == list(range(n)), (tag, len(roots), n)
    return [roots[k] for k in range(n)], len(rows)


def profiles(work):
    native = read(work / 'observed-cross/CROSS_CPU.json')
    ordinary = read(work / 'cross/CROSS_CPU.json')
    parity = read(work / 'PARITY.json')
    out = {'fresh_observer_guard': native['guard'], 'fresh_ordinary_guard': ordinary['guard'], 'observed': {}, 'fixed_roots': {}}
    if (work / 'REBASED-SOURCES.json').is_file():
        history = read(work / 'REBASED-SOURCES.json')
        moved = read(work / 'TEST-RELOCATION.json')
        assert all(not info['differences'] and info['native_sha256'] == info['old_inventory'] for info in history.values())
        assert ordinary['first_parent'] == parity['revisions'][0] and ordinary['candidate'] == parity['revisions'][1] == moved['qualified_pin']
        assert history['parent']['native_sha256'] == read(work / 'parent/source-manifest.json')['native_sha256']
        assert history['candidate']['native_sha256'] == moved['native_inventory_after']
        assert read(work / 'candidate/source-manifest.json')['native_sha256'] == moved['native_inventory_before']
        assert native['first_parent'] == history['parent']['revision'] and native['candidate'] == history['candidate']['revision']
        out['fixed_and_ordinary_revisions'] = parity['revisions']
        out['fresh_observed_revisions'] = [native['first_parent'], native['candidate']]
    else:
        assert all(v['first_parent'] == parity['revisions'][0] and v['candidate'] == parity['revisions'][1] for v in (native, ordinary))
    requests = work / 'observed-cross/requests'
    for label, tag, blocks in PROFILES:
        record = native['profiles'][tag]
        assert record['frozen_cpu_event']['event'] == 'content-checked' and record['receipt']['status'] == ['proved','checked']
        assert record['receipt']['verified']['whole_run_floor_bits'] >= 97
        case = requests / (tag + '-0')
        logs = sorted(case.glob('prove*.log*'))
        lines = [s for p in logs for s in p.read_text().splitlines()]
        counts = counters(lines, blocks)
        if label == 'J':
            assert any(row['fields'][0] == 'Joint' for row in counts['scalar_geometry'])
        assert not any(PREFIX in p.read_text() for p in case.glob('verify*.log*'))
        out['observed'][label] = dict(**counts, proof_inventory=record['receipt']['frame_inventory_sha256'],
                                      log_sha256={p.name:digest(p) for p in logs})
    case = requests / 'j31'
    synthetic = native['profiles']['J31']
    receipts = {r['request']: r for r in synthetic['receipts']}
    assert len(receipts) == len(synthetic['parent_cpu']) == 4
    active = None
    segments = {}
    for line in (case / 'native.log').read_text().splitlines():
        if 'D100 {' in line:
            ev = json.loads(line.split('D100 ', 1)[1])
            if ev['event'] == 'prove_begin':
                assert active is None and ev['request'] not in segments
                active = ev['request']
                segments[active] = []
            elif ev['event'] == 'prove_end':
                assert active == ev['request']
                active = None
        if PREFIX in line:
            assert active is not None, 'source marker outside native proving call'
            segments[active].append(line)
    assert active is None and set(segments) == set(receipts)
    out['observed']['J31'] = []
    for key, lines in sorted(segments.items()):
        rec = receipts[key]
        assert rec['accepted'] and rec['floor_bits'] >= 97 and rec['frames'] == 34
        counts = counters(lines, 32)
        assert any(row['fields'][0] == 'Joint' for row in counts['scalar_geometry'])
        out['observed']['J31'].append(dict(request=key, receipt_id=rec['receipt_id'], **counts))
    out['j31_native_log_sha256'] = digest(case / 'native.log')
    for label, tag, n in [(lab,tag,26) for lab,tag,_ in PROFILES] + [('J31','j31',32)]:
        left, nl = fixed_roots(work/'ordinary-parent',tag,n)
        right, nr = fixed_roots(work/'ordinary-candidate',tag,n)
        assert left == right
        out['fixed_roots'][label] = dict(blocks=n, matched_roots=2*n, observations=[nl,nr], pairs=left)
    return out


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work', type=Path)
    p.add_argument('out', type=Path)
    a=p.parse_args()
    a.out.write_text(json.dumps(profiles(a.work.resolve()),indent=2)+'\n')
