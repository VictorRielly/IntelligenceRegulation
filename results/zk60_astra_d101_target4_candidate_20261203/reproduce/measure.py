"""Run the preregistered serial and two-lane Target 4 crossovers in both orders."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from read_timings import read,serial,stream_leases
from stage_pair import save,sha
repo=Path.cwd()
t3b=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
t2=repo/'results/zk60_astra_d101_target2_20261203/reproduce'
sys.path[:0]=[str(t3b),str(t2)]
from serial_series import run_window
from schedule_trace import schedule_trace
from stream_result import stream_result

def streaming(root,variant,order,out,env):
    label=f't4-stream-{order}-{variant}'; rejected=[]
    driver=root/'stream-driver'
    binary=Path((root/'instrumented-test-bin').read_text().strip()).resolve(strict=True)
    if not driver.exists():
        subprocess.run([sys.executable,'-B',t2/'stage_stream_driver.py',binary,driver],check=True)
    meta=read(driver/'driver.json')
    assert sha(binary)==meta['binary_sha256'] and sha(driver/'j31.py')==meta['adapted_driver_sha256']
    for idx in range(1,4):
        trial=out/(label+'-'+str(idx))
        if not trial.exists():
            subprocess.run([sys.executable,'-B',t2/'quiet_command.py','--label',label,'--out',trial,
                            '--',sys.executable,'-B',driver/'j31.py','stream',trial],env=env)
        gate=read(trial/'guard.json')
        if gate['exit']:
            if idx==3 or 'outside contention' not in (trial/'run.log').read_text(errors='replace').lower():
                raise RuntimeError(f"{label} failed guard {gate['run_id']}")
            rejected.append(dict(guard=gate['run_id'],reason='outside contention'));continue
        row=stream_result(trial,repo)
        row.update(order=order,setting=variant,driver=meta,excluded=rejected,leases=stream_leases(trial),
                   schedule=schedule_trace(read(trial/'stream.events.json'),1,8))
        assert row['peak_rss_gib']<=64 and row['peak_gpu_gib']<=32
        return row
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('stage',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--profiles',nargs='+',choices=('J','J31','W16R2','STREAM'),default=['J','J31','W16R2','STREAM']);a=p.parse_args()
    w=a.stage.resolve();out=a.out.resolve();out.mkdir(mode=0o700,parents=True,exist_ok=True)
    env=dict(os.environ,D100_REPO=str(repo),ZK60_GUARD_VRAM_CAP_MIB='32768',ASTRA_RELEASE_BEFORE_JOIN='1',ASTRA_FORK_SLOTS='8')
    for profile in a.profiles:
        rows=[]
        for i,v in enumerate(['parent','candidate','candidate','parent'],1):
            root=w/v;stem=f'{profile}-{i}-{v}'
            if profile=='STREAM':
                row=streaming(root,v,i,out,env)
            else:
                runner=repo/'results/zk60_astra_d101_20261202/reproduce/measure_window.py'
                rec=run_window(root,profile,out/(stem+'-native.json'),runner,env)
                row=serial(root/'study'/rec['run'],profile,v)
                assert row['admission']['guard']['run_id']==rec['guard']
                row.update(order=i,excluded=rec['excluded'])
            row.update(setting=v,revision=read(root/'source-manifest.json')['revision'])
            save(out/(stem+'.json'),row);rows.append(row)
            print(stem,row['admission']['guard']['run_id'],row['windows']['queue_to_last_proof']['positions_per_second']
                  if profile=='STREAM' else row['sides']['prove']['medians']['first_fold_backend_round_s'],flush=True)
        assert len({r['admission']['guard']['run_id'] for r in rows})==4
        save(out/(profile+'-results.json'),rows)
if __name__=='__main__':main()
