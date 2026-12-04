"""Prepare the rebased source pair, matched clocks, nine-repetition readers and stream fixtures."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

PINS={'parent':'562f38edf5feae435aee15444c4d8f5e2327e394','candidate':'740bca7b50afe58554934ba5e15d376c2fa7befe'}

def main(work,repo,recipes):
    work.mkdir(mode=0o700,parents=True,exist_ok=False)
    (work/'recipes').mkdir()
    series=work/'timing-run';series.mkdir()
    stages=work/'timing-stages';stages.mkdir()
    (series/'stage').symlink_to(stages)
    for source,target in [('salt_metrics_original.py','salt_metrics.py'),('decide_t6.py','decide_t6.py')]:
        shutil.copyfile(recipes/source,work/'recipes'/target)
    ordinary=repo/'results/zk60_astra_d101_target5_timing_20261203/reproduce/ordinary_stream.py'
    def run(path,*args):
        subprocess.run([sys.executable,'-B',path,*args],cwd=repo,env=dict(os.environ,D100_REPO=str(repo)),check=True)
    for side,pin in PINS.items():
        arm=stages/side
        run(repo/'results/zk60_astra_d101_target3b_20261203/reproduce/stage_native.py',pin,arm)
        run(recipes/'stage_timing.py',arm)
        run(repo/'results/zk60_astra_d101_20261202/reproduce/fixture_digest.py',arm)
        run(ordinary,'stage',arm,series/('plain-stream-'+side))
    run(recipes/'stage_readers.py',work)
    run(recipes/'stage_repetitions.py',work)
    for p in [*(stages/side/'build.py' for side in PINS),*(series/('plain-stream-'+side)/'build.py' for side in PINS)]:
        src=p.read_text()
        old='"--wait-secs", "300", "--max-secs", "3600"'
        assert src.count(old)==1
        p.write_text(src.replace(old,'"--wait-secs", "1800", "--max-secs", "3600"'))
    run(recipes/'check_stages.py',work,work/'STAGE-CHECK.json')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path);parser.add_argument('--repo',type=Path,default=Path.cwd())
    a=parser.parse_args();main(a.work.resolve(),a.repo.resolve(),Path(__file__).resolve().parent)
