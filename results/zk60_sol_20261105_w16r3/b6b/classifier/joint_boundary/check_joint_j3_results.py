"""Check retained J3 logs and terminal guard records without running a proof.

Give the three exact-test logs and corresponding --result-json files in a
directory as {acceptance,joint,sequential}.{log,guard.json}. The compact guard
command retains the clean environment, binary, and exact filter in seven
entries and execs the native test with identical flags. No jobs are launched.
"""

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / 'JOINT_J3_ACCEPTANCE_INPUTS.json'
ROLES = ('acceptance', 'joint', 'sequential')
GIB = 1 << 30
SEQ_SHAPE = {'ntt_log':21, 'seq_log':12, 'seq_rate':8, 'seq_checks':280}
NATIVE_FLAGS = ('--exact', '--ignored', '--nocapture')
EXEC_TEST = ('import json, os, sys; exe, test = sys.argv[2:]; '
             f'os.execve(exe, [exe, test, *{NATIVE_FLAGS!r}], json.loads(sys.argv[1]))')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(raw):
    return sha256(raw).hexdigest()


def events(log, marker):
    rows = []
    for line in log.splitlines():
        if line.startswith('test ') and ' ... ' in line:
            line = line.split(' ... ',1)[1]
        if not line.startswith(marker+'|'):
            continue
        row = {}
        for item in line.split('|')[1:]:
            key, sep, val = item.partition('=')
            require(sep and key and val and key not in row, f'malformed {marker} record')
            row[key] = val
        rows.append(row)
    return rows


def natural(row, key):
    value = row.get(key, '')
    require(re.fullmatch(r'[0-9]+', value), f'invalid integer in native {key} record')
    return int(value)


def exactly_one(log, marker):
    result = events(log, marker)
    require(len(result)==1, f'expected one {marker} event')
    return result[0]


def check_shape(row, fixture):
    names = ('planes', 'width', 'sites')
    expected = [fixture[k] for k in ('planes', 'width', 'full_width_site_claims')]
    actual = [natural(row, k) for k in names]
    require(actual == expected, 'native logs disagree with manifest fixture shape')
    return dict(zip(names, actual))


def native_command(python, binary, role_class, test):
    require(role_class in ('cpu','gpu'), 'known J3 guard class')
    gpu = role_class=='gpu'
    env = {'PATH':'/usr/bin:/bin:/usr/sbin:/sbin','LC_ALL':'C','RAYON_NUM_THREADS':'8',
           'HL_CLASSIFY_HOST_FAST':'1','HL_HOST_FAST':'1','HL_METAL_QUEUES':'thread','HL_METAL_FUSED_RS':'1',
           'HL_METAL_SPARSE_FOLD':'1','HL_METAL_SPIN_US':'200','HL_GPU':str(int(gpu)),
           'HL_GPU_REQUIRED':str(int(gpu)),'HL_B6B_WIDE_NTT':'metal' if gpu else 'cpu'}
    return [str(python),'-IB','-c',EXEC_TEST,json.dumps(env,sort_keys=True,separators=(',',':')),str(binary),test]


def guard_and_command(raw, binary, role, test):
    guard = json.loads(raw, parse_float=Decimal)
    cmd = guard.get('cmd')
    require(isinstance(cmd,list) and len(cmd)==7 and isinstance(cmd[0],str) and Path(cmd[0]).is_absolute() and
            cmd==native_command(cmd[0],binary,guard.get('class'),test) and guard.get('label')==f'sol-j3-{role}',
            f'{role} is missing the full retained command, clean environment, exact binary or test')
    norm = cmd[:-1]+['<exact-test>']
    require(isinstance(guard.get('run_id'), str) and guard['run_id'], f'{role} missing guard run ID')
    require(isinstance(guard.get('ts_end'), str) and guard['ts_end'], f'{role} missing terminal guard time')
    require(isinstance(guard.get('exit'), int) and guard.get('child_rc') == guard['exit'], f'{role} guard did not observe a native exit')
    require(not any(guard.get(k) for k in ('guard_killed','refused','guard_error','hard_killed','gpu_telemetry_lost','gpu_drain_failed')),
            f'{role} guard failed or interrupted the run')
    require(guard.get('class') in ('cpu','gpu') and guard.get('boot_id'), f'{role} is missing the guarded host identity')
    peak = guard.get('peak_rss_gib')
    # A completed <0.5 s native test can exit before the guard's first sample.
    # Zero here is missing evidence, not a measured zero-byte footprint.
    require(peak is None or isinstance(peak, (Decimal,int)) and peak >= 0, f'{role} invalid sampled RSS')
    return guard, norm


def assess(binary: Path, work: Path):
    raw_manifest = MANIFEST.read_bytes()
    approved = json.loads(raw_manifest)
    limits, fixture = approved['limits'], approved['fixture']
    logs, guards, raw_evidence, normalized = {}, {}, {}, set()
    for role in ROLES:
        log = (work / f'{role}.log').read_bytes()
        guard = (work / f'{role}.guard.json').read_bytes()
        logs[role] = log.decode('utf-8')
        guards[role], norm = guard_and_command(guard,binary,role,approved['tests'][role])
        normalized.add(tuple(norm))
        raw_evidence[role] = {'log_sha256':digest(log),'guard_sha256':digest(guard),'guard_run_id':guards[role]['run_id'],
                              'guard_finished_utc':guards[role]['ts_end'],'guard_exit':guards[role]['exit']}
    require(len(normalized)==1, 'native executable, flags, or launch settings differed')
    require(len({g['run_id'] for g in guards.values()})==len(ROLES), 'expected three separate native processes')
    for field in ('boot_id','class','enforcement'):
        require(len({g[field] for g in guards.values()})==1, f'unmatched guard {field}')

    native = exactly_one(logs['acceptance'], 'J3-HONEST')
    shape = check_shape(native,fixture)
    require(native.get('accepted')=='true','native verifier did not accept the unmodified opening')
    size = natural(native,'root_plus_payload_bytes')
    payload = natural(native,'payload_bytes')
    draws = natural(native,'draws')
    require(payload>0 and size==payload+32 and draws>0, 'no measured root, opening, or transcript draws')
    controls = events(logs['acceptance'],'J3-CONTROL')
    names = [row.get('name') for row in controls]
    refusals_passed = (len(names)==len(approved['expected_refusals']) and set(names)==set(approved['expected_refusals'])
                       and all(row.get('rejected')=='true' for row in controls))

    numbers = {}
    for role in ('joint','sequential'):
        row = exactly_one(logs[role],'J3-PROVER')
        check_shape(row,fixture)
        require(row.get('kind')==role and guards[role]['exit']==0,'a timed prover did not finish')
        require('\ntest result: ok. 1 passed; 0 failed;' in logs[role], 'timing did not run one test')
        numbers[role] = {k:natural(row,k) for k in ('elapsed_ns','bytes','ntt_log','seq_log','seq_rate','seq_checks')}
        require(numbers[role]['elapsed_ns']>0 and numbers[role]['bytes']>0,'no measured prover time or bytes')
    for k in ('ntt_log','seq_log','seq_rate','seq_checks'):
        require(numbers['joint'][k]==numbers['sequential'][k]==SEQ_SHAPE[k], f'unmatched or non-/2 {k}')
    require(numbers['joint']['bytes']==size, 'native acceptance and timing reported different full-path sizes')

    elapsed_delta = numbers['joint']['elapsed_ns']-numbers['sequential']['elapsed_ns']
    # Each watchdog record is rounded to 0.01 GiB. The difference therefore
    # has a worst-case rounding interval of ±0.01 GiB around the readback.
    # This says nothing about spikes between guard samples.
    missing_rss = [r for r in ('joint','sequential') if not guards[r].get('peak_rss_gib')]
    rss_delta = None
    lo,hi = None,None
    if not missing_rss:
        rss_delta = Decimal(guards['joint']['peak_rss_gib'])-Decimal(guards['sequential']['peak_rss_gib'])
        lo = int(((rss_delta-Decimal('.01'))*GIB).to_integral_value(rounding=ROUND_FLOOR))
        hi = int(((rss_delta+Decimal('.01'))*GIB).to_integral_value(rounding=ROUND_CEILING))
    stop = []
    if size>limits['stop_root_plus_payload_bytes_above']:
        stop.append('size')
    if elapsed_delta>limits['stop_added_prover_ns_above']:
        stop.append('added-prover-time')
    if lo is not None and lo>limits['stop_added_process_rss_bytes_above']:
        stop.append('added-sampled-process-rss')
    accept_ok = guards['acceptance']['exit']==0 and '\ntest result: ok. 1 passed; 0 failed;' in logs['acceptance']
    size_review = (size>limits['pass_root_plus_payload_bytes'] and refusals_passed and guards['acceptance']['exit']==101
                   and 'J3 exceeded the 650,000-byte pass line' in logs['acceptance'])
    if stop:
        verdict = 'stop'
    elif not refusals_passed or not (accept_ok or size_review):
        verdict = 'test-failure'
    elif missing_rss or size_review or size>limits['pass_root_plus_payload_bytes'] or hi>limits['stop_added_process_rss_bytes_above']:
        verdict = 'review'
    else:
        verdict = 'pass'
    return {'verdict':verdict,'stop_reasons':stop,'limits':limits,'shape':shape,'manifest_sha256':digest(raw_manifest),
            'fixture_source_sha256':approved['fixture_source_sha256'],'test_binary_sha256':digest(binary.read_bytes()),
            'evidence':raw_evidence,'native_acceptance':{'accepted':True,'transcript_draws':draws,'payload_bytes':payload,
            'root_plus_payload_bytes':size,'all_seven_controls_refused':refusals_passed,'control_records':controls},
            'timing':numbers,'added_prover_ns':elapsed_delta,'added_sampled_rss_gib':str(rss_delta) if rss_delta is not None else None,
            'added_sampled_rss_rounding_interval_bytes':[lo,hi] if not missing_rss else None,
            'missing_sampled_rss_roles':missing_rss,
            'scope':'One synthetic guarded boundary-only pair. RSS is sampled and rounded, not a process high-water mark. This is not end-to-end latency or D65 throughput.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('test_binary',type=Path)
    parser.add_argument('work',type=Path)
    args = parser.parse_args()
    try:
        result = assess(args.test_binary.resolve(strict=True),args.work.resolve(strict=True))
    except (ValueError,OSError,KeyError) as exc:
        parser.exit(2, f'J3 evidence incomplete or invalid: {exc}\n')
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result['verdict']=='pass' else 1)
