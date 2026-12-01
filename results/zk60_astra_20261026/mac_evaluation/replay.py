"""One resumable CPU leaf; identical kernel, full inputs and refusal checks."""
import argparse
import hashlib
import os
import shutil
import sys
import time

import common as C
sys.path.insert(0, str(C.EXPORT))
import numpy as np
import evaluate_verdicts_cached as original
from portable_model import layer as load_layer

original.read_exact = C.portable_read_exact  # portable I/O only; arithmetic is frozen


def inputs(mode):
    path = C.EXPORT / 'evaluation_inputs'
    C.checked(path / 'input.json', C.INPUT_SHA)
    data = C.read(path / 'input.json')
    for name, key in (('ids.npy', 'ids_sha256'), ('offsets.npy', 'offsets_sha256')):
        C.checked(path / name, data[key])
    offsets = np.load(path / 'offsets.npy', allow_pickle=False)
    ids = np.load(path / 'ids.npy', allow_pickle=False)
    count = 8 if mode == 'smoke' else 4872
    C.require(len(data['rows']) == 4872 and len(ids) == 702006 and offsets.shape == (4873,),
              'full A1 input coverage differs')
    rows = data['rows'][:count]; offsets = offsets[:count + 1].copy()
    C.require(offsets[0] == 0 and np.all(np.diff(offsets) > 0)
              and all(int(t) == row['T'] for t, row in zip(np.diff(offsets), rows)),
              'row/token offsets differ')
    return rows, offsets, ids[:int(offsets[-1])]


def root_for(mode, rows, offsets):
    root = C.HERE / ('smoke' if mode == 'smoke' else 'full')
    root.mkdir(exist_ok=True)
    plan = {'schema': 'astra-mac-numerical-replay/1', 'input_sha256': C.INPUT_SHA,
            'native_profile_sha256': C.PROFILE_SHA,
            'source_plan_sha256': C.sha(C.HERE / 'sources.json'),
            'original_smoke_plan_sha256': C.sha(C.REFERENCE / 'run.json'),
            'items': len(rows), 'tokens': int(offsets[-1]), 'selection': mode,
            'runtime': {'python': sys.version, 'numpy': np.__version__,
                        'blas_threads': {k: os.environ.get(k) for k in
                            ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS')}},
            'scope': 'Original full-item A1 numerical evaluation; no native proof or privacy acceptance'}
    if (root / 'run.json').exists():
        C.require(C.read(root / 'run.json') == plan, 'replay plan changed')
    else:
        C.record(root / 'run.json', plan)
    return root


def verify_stage(root, name, rows, offsets, segments=False):
    directory = root / name
    ready = C.read(directory / 'ready.json')
    C.require(ready['items'] == len(rows), 'stage item count differs')
    target = directory / 'residual.bin'
    C.require(target.stat().st_size == int(offsets[-1]) * 3072 * 2, 'residual extent differs')
    C.checked(target, ready['residual_sha256'])
    C.checked(directory / 'journal.jsonl', ready['journal_sha256'])
    entries = original.read_journal(directory / 'journal.jsonl')
    at = byte = 0
    with target.open('rb') as source:
        for entry in entries:
            end = entry['end_item']
            C.require(entry['first_item'] == at and at < end <= len(rows)
                      and entry['byte_start'] == byte
                      and entry['byte_end'] == int(offsets[end]) * 3072 * 2,
                      'noncontiguous journal')
            C.require([d['item'] for d in entry['diagnostics']] == list(range(at, end)),
                      'diagnostic coverage differs')
            if segments:
                C.require(original.segment_digest(source.fileno(), byte, entry['byte_end'] - byte)
                          == entry['sha256'], 'segment bytes differ')
            at, byte = end, entry['byte_end']
    C.require(at == len(rows), 'journal omits items')
    if root.name == 'smoke':
        expected = C.read(C.REFERENCE / name / 'ready.json')
        C.require(ready == expected, 'historical smoke residual/journal mismatch at ' + name)
    return ready


def stage(mode, index):
    rows, offsets, ids = inputs(mode)
    root = root_for(mode, rows, offsets)
    name = 'input' if index == -1 else f'layer_{index:02d}'
    previous = 'input' if index == 0 else f'layer_{index-1:02d}'
    source = None
    if index >= 0:
        verify_stage(root, previous, rows, offsets)
        source = root / previous / 'residual.bin'
    model = None if index == -1 else load_layer(index)
    C.check_holds()
    finished = original.execute_layer(root / name, source, rows, offsets, ids, model,
                                      C.NATIVE / 'token_io/embedding_int16.bin' if index == -1 else None,
                                      time.time() + 540)
    if finished:
        verify_stage(root, name, rows, offsets)
    C.check_sources()
    C.record(root / 'progress.json', {'stage': name, 'complete': finished, 'items': len(rows)})
    return 0 if finished else 3


def finish(mode):
    rows, offsets, _ = inputs(mode)
    root = root_for(mode, rows, offsets)
    checked = {}
    for name in ['input'] + [f'layer_{i:02d}' for i in range(26)]:
        checked[name] = verify_stage(root, name, rows, offsets, segments=True)
    verdicts = original.score_final(root, rows, offsets, C.NATIVE / 'token_io')
    if mode == 'smoke':
        C.checked(root / 'verdicts.json', C.sha(C.REFERENCE / 'verdicts.json'))
    C.check_sources()
    C.record(root / 'complete.json', {'items': len(rows), 'tokens': int(offsets[-1]),
        'verdicts_sha256': C.sha(root / 'verdicts.json'), 'run_sha256': C.sha(root / 'run.json'),
        'source_plan_sha256': C.sha(C.HERE / 'sources.json'), 'all_stage_bytes_verified': True,
        'historical_27_stage_parity': mode == 'smoke',
        'stack_refused': sum(row['stack_refused'] for row in verdicts),
        'head_refused': {name: sum(row['heads'][name]['head_refused'] for row in verdicts)
                         for name in ('refusal_free', 'calibrated')},
        'stages': checked, 'native_proof': False})
    return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=('smoke', 'full'))
    parser.add_argument('stage', choices=['input', 'finish'] + [str(i) for i in range(26)])
    args = parser.parse_args()
    C.check_sources(); C.check_holds()
    C.require(shutil.disk_usage(C.ROOT).free > 50 * 2**30, 'insufficient disk headroom')
    C.checked(C.NATIVE / 'profile.json', C.PROFILE_SHA)
    for name, digest in C.read(C.NATIVE / 'token_io/complete.json')['files'].items():
        C.checked(C.NATIVE / 'token_io' / name, digest)
    if args.mode == 'full':
        smoke = C.read(C.HERE / 'smoke/complete.json')
        C.require(smoke['historical_27_stage_parity'] and smoke['stack_refused'] == 0
                  and not any(smoke['head_refused'].values()), 'smoke parity/refusal gate failed')
    return finish(args.mode) if args.stage == 'finish' else stage(
        args.mode, -1 if args.stage == 'input' else int(args.stage))


if __name__ == '__main__':
    raise SystemExit(main())
