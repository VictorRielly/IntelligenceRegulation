"""Build and hash the reference and observed classifiers and serial J31 tests for each revision."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    repo = Path(os.environ.get('D100_REPO', Path.cwd())).resolve()
    runner = repo / 'results/zk60_astra_d101_20261202/reproduce/build_series.py'
    sys.path.insert(0, str(repo / 'results/zk60_astra_d100_20261202/reproduce/runners'))
    from assemble import gdata
    for side in ('parent', 'candidate'):
        root = args.work.resolve() / side
        subprocess.run([sys.executable, '-B', runner, root], check=True)
        record = read(root / 'study/example-binaries.json')
        assert set(record) == {f'{arm}-{kind}' for arm in ('reference','instrumented') for kind in ('metal','cpu')}
        for arm in ('reference', 'instrumented'):
            for backend in ('metal', 'cpu'):
                exe = root / f'target-{arm}-{backend}/release/examples/zk60_classify'
                assert digest(exe) == record[f'{arm}-{backend}']['sha256']
            exe = Path((root / (arm + '-test-bin')).read_text().strip())
            record[f'{arm}-J31'] = dict(sha256=digest(exe), bytes=exe.stat().st_size)
        guards = [gdata(p) for p in sorted(root.glob('build-*/guard.json')) if read(p)['exit'] == 0]
        assert {g['label'] for g in guards} == {f'd100-{arm}-{job}' for arm in ('reference','instrumented') for job in ('examples','tests')}
        evidence = dict(binaries=record, guards=guards, timers=read(root/'timers.json'))
        (root/'validated-binaries.json').write_text(json.dumps(evidence, indent=2) + '\n')
        print(side, 'checked six binaries and four build classes', flush=True)


if __name__ == '__main__':
    main()
