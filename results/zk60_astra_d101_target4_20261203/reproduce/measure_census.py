"""Stage and measure one authenticated first-fold census on an integrated revision."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

def run(script, *args):
    subprocess.run([sys.executable, '-B', script, *args], check=True)

def read(path):
    return json.loads(path.read_bytes())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('stage', 'build', 'compute'))
    parser.add_argument('revision')
    parser.add_argument('work', type=Path)
    parser.add_argument('--prior-controls',type=Path)
    args = parser.parse_args()
    assert re.fullmatch('[0-9a-f]{40}',args.revision), 'Supply the full coordinator-selected revision'
    recipes = Path(__file__).resolve().parent
    repo = Path.cwd()
    shared = repo / 'results/zk60_astra_d101_target3b_20261203/reproduce'
    controls = repo / 'results/zk60_astra_d101_20261202/reproduce'
    work = args.work.resolve()
    ordinary = work / 'ordinary'
    diagnostic = work / 'diagnostic'
    if args.action == 'stage':
        work.mkdir(mode=0o700, parents=True, exist_ok=False)
        run(shared / 'stage_native.py', args.revision, work / 'source')
        run(shared / 'stage_fixed.py', work / 'source', ordinary)
        if args.prior_controls:
            run(shared / 'reuse_parent.py', args.prior_controls.resolve(), ordinary)
        run(recipes / 'stage_census.py', ordinary, recipes / 'sol/first_fold_low_census_overlay.py', diagnostic)
        return
    for root in (ordinary, diagnostic):
        assert read(root / 'source-manifest.json')['revision'] == args.revision
        gate = root / 'positive-controls' / (args.action + '.guard.json')
        if not gate.exists():
            run(controls / 'positive_controls.py', args.action, root)
        g = read(gate)
        assert g['exit'] == 0 and not any(g[k] for k in ('guard_killed','refused','guard_error','gpu_telemetry_lost','gpu_drain_failed','stragglers_killed','hard_killed'))
        print(args.action,root.name,g['run_id'],flush=True)
    if args.action == 'compute':
        run(controls / 'check_controls.py', ordinary, diagnostic, work / 'PARITY.json')
        run(recipes / 'read_census.py', diagnostic, work / 'CENSUS.json')

if __name__ == '__main__':
    main()
