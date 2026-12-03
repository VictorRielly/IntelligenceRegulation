"""Run one unmodified D100 window against the selected prepared revision."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('arm',type=Path)
parser.add_argument('profile',choices=('W16R2','J','J31','stream'))
args = parser.parse_args()
repo = Path(os.environ.get('D100_REPO', Path.cwd())).resolve()
sys.path.insert(0,str(repo/'results/zk60_astra_20261026/app_small_receipt_20261129'))
import boundary_run
env = dict(os.environ, D100_REPO=str(repo))
if args.profile in ('W16R2','J'):
    for role in ('prove','verify'):
        name = 'D100_'+role.upper()+'_EXPORT'
        if not env.get(name):
            env[name]=str(boundary_run.local_export(role))
    fixture=Path(env['D100_CLASSIFIER_FIXTURE']).resolve(strict=True)
    if not (fixture/'content.ids').is_file():
        raise ValueError('Expected the pinned D100 classifier fixture')
subprocess.run([sys.executable,'-B',args.arm.resolve()/'run_window.py',args.profile],env=env,check=True)
