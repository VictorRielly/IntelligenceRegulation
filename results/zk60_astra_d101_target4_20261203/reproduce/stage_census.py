"""Apply the pinned first-fold observer to copies of the two ordinary fixed-coin source trees."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

from bounded_census import overlay as bounded_overlay, PLANNER

OBSERVER = '297540ddaf4b440f4c4dac3ab069c4500e4aab778add01d6d1d30c3e1ff3f842'
BEFORE = 'f878194e1323fd3955a562f0131dbbf74b032d1bb8227cb43cf6d27839068f5a'
SUPPLEMENT = '87d137e80785a6c8987ae59c256c25c2a2c1242c73a615fd439874de815e1cba'
LOW_CENSUS = 'e8cba03b1e7faf7893cc28adf929e7108e85369135617a0fb257629c2d13bb9c'
AFTER = '4c76dd69e9a865fde790383165de6d300c3f9db5126678550ad5e25e3e04853a'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ('ordinary', 'observer', 'out'):
        p.add_argument(field, type=Path)
    args = p.parse_args()
    assert sha(args.observer) == SUPPLEMENT
    assert sha(args.observer.with_name('first_fold_census_overlay.py')) == OBSERVER
    spec = importlib.util.spec_from_file_location('stage', Path.cwd()/'results/zk60_astra_d100_20261202/reproduce/stage.py')
    stage = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    args.out.mkdir(mode=0o700, parents=True, exist_ok=False)
    for name in ('source-manifest.json','fixed-coin-source-manifest.json','inputs.py','parity_reader.py'):
        shutil.copyfile(args.ordinary/name, args.out/name)
    records = json.loads((args.ordinary/'refusal-source-manifest.json').read_bytes())
    for size in (3,8):
        arm = f'parity{size}-reference'
        dest = args.out/arm
        shutil.copytree(args.ordinary/arm, dest)
        info = records[arm]
        assert stage.inventory(stage.snapshot(dest)) == info['source_sha256']
        path = dest/stage.NATIVE/'hashline/src/gpu/metal_first_fold.rs'
        assert sha(path) == BEFORE
        changed = path.with_suffix('.observed')
        subprocess.run([sys.executable,'-B',args.observer,path,changed,'--expect-sha256',BEFORE],check=True)
        assert sha(changed) == LOW_CENSUS
        planner = Path(__file__).with_name('bounded_planner.rs.txt')
        changed.write_bytes(bounded_overlay(changed.read_bytes(), planner.read_bytes()))
        assert sha(changed) == AFTER
        changed.replace(path)
        info.update(before_first_fold_inventory=info['source_sha256'], source_sha256=stage.inventory(stage.snapshot(dest)),
                    first_fold_native=BEFORE, first_fold_observed=AFTER, first_fold_observer=OBSERVER, low_census_observer=SUPPLEMENT, bounded_planner=PLANNER)
    (args.out/'refusal-source-manifest.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__ == '__main__':
    main()
