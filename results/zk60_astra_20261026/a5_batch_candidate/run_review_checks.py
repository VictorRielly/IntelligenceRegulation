"""Bounded reproducible app-half checks; no model weights/proofs/GPU/network.

Use the pinned app, testnet and Shieldstral Python requirements, then pass the
two real tokenizer files. Each suite has its own process and temporary state.
Native execution and guard identity are simulated only in the labelled tests.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time
import unittest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
APP = REPO/'apps/proven-media'
SUITES = ('app', 'staged-app', 'batch-lifecycle', 'publication', 'integrated-batch')
TOKENIZERS = {
    'PM_TINYLLAMA_TOKENIZER': '9e556afd44213b6bd1be2b850ebbbd98f5481437a8021afaf58ee7fb1818d347',
    'PM_SHIELDSTRAL_TOKENIZER': 'ceb11e85e44d7c91d051604d636d97b05aee59a907a0dc96a3c6e557d9634e18',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pins():
    files = list((APP/'proven_media').glob('*.py')) + list((APP/'tests').glob('*.py'))
    files += list((APP/'tools').glob('*.py')) + list(APP.glob('requirements*.txt'))
    files += list(HERE.glob('*.py'))
    for name in ('integrated_app/proven_media', 'queue_candidate', 'publication_candidate'):
        files += list((HERE/name).glob('*.py'))
    return {str(p.relative_to(REPO)):sha(p) for p in sorted(files)}


def child(name):
    sys.path[:0] = [str(HERE), str(APP), str(APP/'tests')]
    if name in ('staged-app', 'integrated-batch'):
        sys.path.insert(0, str(HERE/'integrated_app'))
        # Preload the package before tests insert the installed app path.
        import proven_media
    if name in ('app', 'staged-app'):
        suite = unittest.defaultTestLoader.discover(str(APP/'tests'))
    else:
        pattern = {'batch-lifecycle':'test_batch*.py', 'publication':'test_publication_exclusion.py',
                   'integrated-batch':'test_integrated_batch.py'}[name]
        suite = unittest.defaultTestLoader.discover(str(HERE), pattern=pattern)
    if name in ('staged-app', 'integrated-batch'):
        from proven_media import jobs, store, app
        assert Path(jobs.__file__).parent == HERE/'integrated_app/proven_media'
        assert Path(store.__file__).parent == Path(jobs.__file__).parent
        assert Path(app.__file__).parent == Path(jobs.__file__).parent
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = {'suite':name, 'tests':result.testsRun, 'errors':len(result.errors),
               'failures':len(result.failures), 'skipped':len(result.skipped)}
    print('SUITE_RESULT '+json.dumps(summary), flush=True)
    return 0 if result.wasSuccessful() and result.testsRun else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--suite', choices=SUITES, help=argparse.SUPPRESS)
    parser.add_argument('--tinyllama-tokenizer', type=Path)
    parser.add_argument('--shieldstral-tokenizer', type=Path)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.suite:
        return child(args.suite)
    if not all((args.out, args.tinyllama_tokenizer, args.shieldstral_tokenizer)):
        parser.error('--out and both tokenizer paths are required')
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
    for key, path in zip(TOKENIZERS, (args.tinyllama_tokenizer, args.shieldstral_tokenizer)):
        if sha(path) != TOKENIZERS[key]:
            parser.error('tokenizer hash differs: '+key)
        env[key] = str(path.resolve())
    args.out.mkdir(parents=True, exist_ok=False)
    before = pins()
    evidence = {'at':datetime.now(timezone.utc).isoformat(), 'platform':platform.platform(),
        'python':sys.version, 'tokenizers':TOKENIZERS, 'sources_before':before,
        'packages':{d.metadata['Name']:d.version for d in importlib.metadata.distributions()},
        'scope':'App/queue regression; real tokenizers; simulated native proof/check execution and Linux guard',
        'native_proof':False, 'gpu_run':False, 'production_batch_enabled':False, 'suites':[]}
    try:
        for name in SUITES:
            start = time.monotonic()
            command = [sys.executable, str(Path(__file__).resolve()), '--suite', name]
            log = args.out/(name+'.log')
            with log.open('x') as output:
                try:
                    proc = subprocess.run(command, env=env, stdout=output, stderr=subprocess.STDOUT,
                                          timeout=90, cwd=REPO)
                    code = proc.returncode
                except subprocess.TimeoutExpired:
                    code = 124
            row = {'suite':name, 'exit':code, 'seconds':time.monotonic()-start, 'command':command}
            summaries = [line.removeprefix('SUITE_RESULT ') for line in log.read_text().splitlines()
                         if line.startswith('SUITE_RESULT ')]
            if len(summaries) == 1:
                row.update(json.loads(summaries[0]))
            else:
                row['exit'] = row['exit'] or 1
            evidence['suites'].append(row)
            (args.out/(name+'.done')).write_text(str(row['exit'])+'\n')
            print(json.dumps(row), flush=True)
    finally:
        evidence['sources_after'] = pins()
        evidence['sources_unchanged'] = before == evidence['sources_after']
        evidence['passed'] = (len(evidence['suites']) == len(SUITES)
            and all(r['exit'] == 0 for r in evidence['suites']) and evidence['sources_unchanged'])
        (args.out/'evidence.json').write_text(json.dumps(evidence, indent=2)+'\n')
    return 0 if evidence['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
