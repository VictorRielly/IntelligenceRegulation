"""Add matching phase clocks to two detached T6 diagnostic trees after pin selection."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def read(p):
    return json.loads(p.read_bytes())


def write(p, value):
    p.write_text(json.dumps(value, indent=2)+'\n')


def one(data, src, dest):
    assert data.count(src)==1, str(src)[:120]
    return data.replace(src, dest)


def edit(path, src, dest):
    path.write_text(one(path.read_text(), src, dest))


def main(repo, stage):
    core=repo/'results/zk60_astra_d100_20261202/reproduce/stage.py'
    spec=importlib.util.spec_from_file_location('inventory',core)
    inventory=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inventory)
    timers=repo/'results/zk60_astra_d101_target3b_20261203/reproduce'
    origin=(timers/'apply_timers.py').read_text()
    tree=stage/'instrumented'
    original=inventory.snapshot(tree)
    pin=read(stage/'source-manifest.json')
    assert inventory.inventory(original)==pin['instrumented']['source_sha256']
    native=inventory.NATIVE+'wide/row_fold/native.rs'
    # Relocate the existing end marker to the common post-fill point on the candidate.
    # Both the successful bulk path and the scalar fallback must close their span.
    text=original[native].decode()
    replacement=''
    if 'let used_bulk = salt_fill.uses_bulk(shape)' in text:
        old='         salts.resize_with(size, || coins.salt());\n+        drop(salt_draw);\n         let tag = shape.role.tag();'
        body=re.search(r'(?m)^        let used_bulk = salt_fill\.uses_bulk\(shape\).*?^        }\n',text,re.S|re.M)
        assert body is not None and body.group().count('salts.resize_with')==1
        new=''.join(' '+line for line in body.group().splitlines(keepends=True))+'+        drop(salt_draw);\n         let tag = shape.role.tag();'
        extra=len(body.group().splitlines())-1
        replacement=(f'    patch=replace(patch,{old.encode()!r},{new.encode()!r})\n'
                     f'    patch=replace(patch,b"@@ -739,11 +746,14 @@",b"@@ -739,{11+extra} +746,{14+extra} @@")\n')
    adapted=one(origin,'    observed=d100.overlay(files,patch)\n',replacement+'    observed=d100.overlay(files,patch)\n')
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        helper=Path(tmp)/'apply_matched_timers.py'
        helper.write_text(adapted)
        shutil.copyfile(timers/'stage_census.py',Path(tmp)/'stage_census.py')
        subprocess.run([sys.executable,'-B',helper,stage],cwd=repo,check=True)
    report=read(stage/'timers.json')
    assert inventory.inventory(inventory.snapshot(tree))==report['instrumented_source_sha256']
    host_probe=repo/'results/zk60_astra_t4_host_diagnostic_20261203/reproduce/commit_probe.rs'
    root=tree/inventory.NATIVE
    wide=root/'wide/row_fold/native.rs'
    edit(wide,'pub mod ah_trace;','pub mod ah_trace;\npub mod commit_probe;')
    shutil.copyfile(host_probe,wide.with_suffix('')/'commit_probe.rs')
    edit(root/'wide/native/Cargo.toml','[dependencies]','[dependencies]\nlibc = "0.2"')
    package='name = "zk60-b6b-opening-dev"\nversion = "0.1.0"\ndependencies = ['
    edit(root/'hashline/Cargo.lock',package,package+'\n "libc",')
    assert 'name = "libc"\nversion = "0.2.189"' in (root/'hashline/Cargo.lock').read_text()
    probe='zk60_b6b_opening_dev::row_fold::native::commit_probe'
    compact=root/'hashline/src/private_block/block_compact.rs'
    start='    pub(super) fn new(lay: &Layout, mut data: Vec<Fp>, is_h: bool, ntt: &NttTables) -> Result<Self, String> {'
    edit(compact,start,start+f'\n        {probe}::begin(is_h);')
    end='        Ok(Self { data: retained_data, data_len, masks, commitment })'
    edit(compact,end,f'        {probe}::flush();\n'+end)
    start='    fn commit_with_committer('
    end='    fn root(&self)'
    txt=wide.read_text()
    prefix, body=txt.split(start,1)
    body,suffix=body.split(end,1)
    begin_anchor='        let mut salts = Vec::new();'
    end_anchor='        drop(salt_draw);'
    body=one(body,begin_anchor,'        commit_probe::mark("salt_begin");\n'+begin_anchor)
    body=one(body,end_anchor,'        commit_probe::mark("salt_end");\n'+end_anchor)
    wide.write_text(prefix+start+body+end+suffix)
    example=root/'hashline/examples/zk60_classify.rs'
    edit(example,'fn main() {','fn main() {'+f'\n    {probe}::init();')
    three=stage/'threeb.py'
    old="        env['D101_AH_SUBPHASE']="
    edit(three,old,"        if prove: env['ASTRA_COMMIT_TRACE']=str(path/'prove.salt.tsv')\n"+old)
    j31=stage/'j31.py'
    old="    if mode=='serial':env['D101_AH_SUBPHASE']="
    edit(j31,old,"    if mode=='serial':env['ASTRA_COMMIT_TRACE']=str(work/'serial.salt.tsv')\n"+old)
    final=inventory.snapshot(tree)
    report.update(instrumented_source_sha256=inventory.inventory(final),
                  changed={k:inventory.sha(data) for k,data in final.items() if original.get(k)!=data},
                  caller_clock_source_sha256=inventory.sha(host_probe.read_bytes()),
                  upstream_timing_script_sha256=inventory.sha(origin.encode()),
                  adapted_timing_script_sha256=inventory.sha(adapted.encode()))
    for runner in (three,j31):
        report['runners'][runner.name]['after']=inventory.sha(runner.read_bytes())
    write(stage/'timers.json',report)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',type=Path)
    p.add_argument('--repo',type=Path,default=Path.cwd())
    a=p.parse_args();main(a.repo.resolve(),a.stage.resolve())
