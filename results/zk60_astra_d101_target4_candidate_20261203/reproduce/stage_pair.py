"""Stage the exact T4 parent, uncounted candidate, actual-hit observer and allocation-only controls."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

METAL='ops/zkp-mvp/gpu-metal/hashline/src/gpu/metal_first_fold.rs'
PARENT='f878194e1323fd3955a562f0131dbbf74b032d1bb8227cb43cf6d27839068f5a'
CAND='3c73897c1769a0f1218391efb538349471a7f8d0653423bc57399d6f8339d1d0'
OVERLAYS={
 'activation':('first_fold_activation_overlay.py','b1932c72a6b047b08c11c6772e50aadf277993025993fa6fe22d3c2ac324a5e7',CAND,'23b609892071df9d06016fb93809e78bb56cc61aac458e3280adb21df079a305'),
 'size-parent':('first_fold_allocation_overlay.py','2359b1e56388812b6a0a4521ee765210090cabf3ec002626f4cf7f42d628138a',PARENT,'c36f296fbe12bfcfe0c1b84505c2b0b11f926f467d38b3f8b3a0f6c40f4d922f'),
 'size-candidate':('first_fold_allocation_overlay.py','2359b1e56388812b6a0a4521ee765210090cabf3ec002626f4cf7f42d628138a',CAND,'36e65be6e312f519033effab1cf1b7e2dc82e864b3e8fd68720967744a366025')}
def read(p):
    return json.loads(p.read_bytes())
def save(p,value):
    p.write_text(json.dumps(value,indent=2)+'\n')
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def run(program,*args):
    subprocess.run([sys.executable,'-B',program,*args],check=True)
def observe_candidate_selection(tree,record,d100):
    """Append the native selected-entry count and existing CPU clock to the allocation diagnostic."""
    path=tree/METAL
    assert sha(path)==OVERLAYS['size-candidate'][3] and d100.inventory(d100.snapshot(tree))==record['source_sha256']
    raw=path.read_text()
    fmt='weights logical={:?} allocated={:?}"'
    vals='eq_eval_tiles, metadata_lengths, metadata_allocated);'
    assert raw.count(fmt)==raw.count(vals)==1
    assert 'plan.selected.len() * 256, build_ns' in raw
    path.write_text(raw.replace(fmt,'weights logical={:?} allocated={:?} entries={} plan_flatten_ns={}"')
                       .replace(vals,'eq_eval_tiles, metadata_lengths, metadata_allocated, eq_entries, eq_build_ns);'))
    record.update(allocation_observer_file_sha256=record['observed_file_sha256'],
                  allocation_observer_source_sha256=record['source_sha256'],observed_file_sha256=sha(path),
                  source_sha256=d100.inventory(d100.snapshot(tree)))
def stage_diag(ordinary, target, recipes, d100):
    file, toolhash, before, after=OVERLAYS[target.name]
    assert sha(recipes/file)==toolhash
    target.mkdir(mode=0o700)
    for name in ('source-manifest.json','fixed-coin-source-manifest.json','inputs.py','parity_reader.py'):
        shutil.copyfile(ordinary/name,target/name)
    data=read(ordinary/'refusal-source-manifest.json')
    for size in (3,8):
        name=f'parity{size}-reference'
        tree=target/name
        shutil.copytree(ordinary/name,tree)
        record=data[name]
        assert d100.inventory(d100.snapshot(tree))==record['source_sha256']
        native=tree/METAL
        assert sha(native)==before
        observed=native.with_suffix('.observed')
        run(recipes/file,native,observed,'--expect-sha256',before)
        assert sha(observed)==after
        observed.replace(native)
        record.update(ordinary_source_sha256=record['source_sha256'],source_sha256=d100.inventory(d100.snapshot(tree)),
                      observer=file,observer_sha256=toolhash,ordinary_file_sha256=before,observed_file_sha256=after)
        if target.name=='size-candidate':
            observe_candidate_selection(tree,record,d100)
    save(target/'refusal-source-manifest.json',data)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('integration');p.add_argument('first_parent')
    p.add_argument('work',type=Path);p.add_argument('--prior-controls',type=Path);a=p.parse_args()
    repo=Path.cwd(); here=Path(__file__).resolve().parent
    tools=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
    d100path=repo/'results/zk60_astra_d100_20261202/reproduce/stage.py'
    spec=importlib.util.spec_from_file_location('d100',d100path);d100=importlib.util.module_from_spec(spec);spec.loader.exec_module(d100)
    git=lambda *args:subprocess.check_output(['git',*args])
    assert git('rev-parse','--verify',a.integration+'^{commit}').decode().strip()==a.integration
    assert git('rev-parse',a.integration+'^1').decode().strip()==a.first_parent
    assert git('diff','--name-only',a.first_parent,a.integration,'--','ops/zkp-mvp/gpu-metal').decode().splitlines()==[METAL]
    w=a.work.resolve();w.mkdir(mode=0o700,parents=True,exist_ok=False)
    for variant,pin,before in [('parent',a.first_parent,PARENT),('candidate',a.integration,CAND)]:
        assert hashlib.sha256(git('show',pin+':'+METAL)).hexdigest()==before
        root=w/variant
        run(tools/'stage_native.py',pin,root)
        run(tools/'stage_fixed.py',root,w/('ordinary-'+variant))
        if variant=='parent' and a.prior_controls:
            run(tools/'reuse_parent.py',a.prior_controls.resolve(),w/'ordinary-parent')
        stage_diag(w/('ordinary-'+variant),w/('size-'+variant),here/'sol',d100)
        if variant=='candidate':
            stage_diag(w/'ordinary-candidate',w/'activation',here/'sol',d100)
        run(tools/'apply_timers.py',root)
        run(here/'lease_observer.py',root)
    save(w/'pins.json',dict(integration=a.integration,first_parent=a.first_parent,
        native_tree=git('rev-parse',a.integration+':ops/zkp-mvp/gpu-metal').decode().strip()))
if __name__=='__main__':
    main()
