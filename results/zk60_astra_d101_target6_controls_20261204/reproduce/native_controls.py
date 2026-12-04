"""Run fixed and fresh controls on the T6 revisions, one shared-guard admission at a time."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def read(path):
    return json.loads(path.read_bytes())


def run(*args):
    subprocess.run([sys.executable, '-B', *args], check=True)


def passed(path):
    if not path.is_file():
        return False
    guard = read(path)
    return guard['exit'] == 0 and not any(guard.get(key) for key in (
        'guard_killed', 'refused', 'guard_error', 'gpu_telemetry_lost', 'gpu_drain_failed', 'stragglers_killed', 'hard_killed'))


def symlink(path, target):
    if not path.is_symlink():
        path.symlink_to(target.resolve(), target_is_directory=True)
    assert path.resolve() == target.resolve()


def main(work, repo):
    controls = repo / 'results/zk60_astra_d101_20261202/reproduce'
    fresh = repo / 'results/zk60_astra_d101_target5_controls_20261203/reproduce'
    parent, candidate, observed = [work / path for path in ('parent', 'candidate', 'observed')]
    assert read(parent / 'source-manifest.json')['revision'] == '562f38edf5feae435aee15444c4d8f5e2327e394'
    assert all(read(arm / 'source-manifest.json')['revision'] == '740bca7b50afe58554934ba5e15d376c2fa7befe' for arm in (candidate, observed))
    for side in ('ordinary-parent', 'ordinary-candidate'):
        arm = work / side
        for action in ('build', 'compute'):
            if not passed(arm / 'positive-controls' / (action + '.guard.json')):
                run(controls / 'positive_controls.py', action, arm)
    run(controls / 'check_controls.py', work / 'ordinary-parent', work / 'ordinary-candidate', work / 'PARITY.json')
    for root, modes in ((parent, ['examples']), (candidate, ['examples', 'tests']), (observed, ['examples', 'tests'])):
        for mode in modes:
            if not any(passed(g) for g in root.glob('build-reference-' + mode + '-*/guard.json')):
                print('Building', root.name, mode, flush=True)
                run(root / 'build.py', 'reference', mode)
    guest = work / 'parent-cpu-guest'
    if not passed(guest / 'guard.json'):
        run(fresh / 'guest_build.py', parent, guest)
    fresh_views = [(work, work / 'cross'), (work / 'observed-view', work / 'observed-cross')]
    fresh_views[1][0].mkdir(exist_ok=True)
    symlink(fresh_views[1][0] / 'parent', parent)
    symlink(fresh_views[1][0] / 'candidate', observed)
    for view, out in fresh_views:
        if not passed(out / 'guard.json'):
            run(fresh / 'cross.py', view, parent, guest, out)
        assert passed(out / 'guard.json') and (out / 'CROSS_CPU.json').is_file()


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('work', type=Path)
    args = p.parse_args()
    main(args.work.resolve(), Path(os.environ['D100_REPO']).resolve())
