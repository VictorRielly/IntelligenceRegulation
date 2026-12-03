"""Prepare a copy of the D100 stream driver for an explicitly selected candidate switch."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

def sha(data):
    return hashlib.sha256(data).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary",type=Path)
    p.add_argument("dest",type=Path)
    opts=p.parse_args()
    repo=Path.cwd()
    original=repo/"results/zk60_astra_d100_20261202/reproduce/runners/j31.py"
    hashes=json.loads((repo/"results/zk60_astra_d101_20261202/D101_AFTER.json").read_bytes())["runners"]
    source=original.read_bytes()
    assert sha(source)==hashes["j31.py"]
    anchor=b"    if mode=='serial':env['D100_PHASE_FILE']"
    assert source.count(anchor)==1
    line = (b"    env['HL_D101_RELEASE_BEFORE_JOIN'] = os.environ['ASTRA_RELEASE_BEFORE_JOIN']\n"
            b"    env['HL_D101_FORK_SLOTS'] = os.environ['ASTRA_FORK_SLOTS']\n")
    old = b"tests::d100_j31::d100_j31_study"
    candidate = b"tests::d101_j31_stream::d101_j31_stream_study"
    assert source.count(old)==1
    edited=source.replace(anchor,line+anchor).replace(old,candidate)
    old_lines = b"    lines=[json.loads(s[5:]) for s in (work/(mode+'.log')).read_text().splitlines() if s.startswith('D100 ')]"
    new_lines = b"""    loglines=(work/(mode+'.log')).read_text().splitlines()
    assert any('test result: ok. 1 passed; 0 failed' in s for s in loglines)
    prefixes=('D100 ', 'test '+test+' ... D100 ')
    lines=[json.loads(s[len(prefix):]) for s in loglines for prefix in prefixes if s.startswith(prefix)]"""
    assert edited.count(old_lines)==1
    edited = edited.replace(old_lines,new_lines)
    target=opts.dest.resolve()
    target.mkdir(mode=0o700,parents=True,exist_ok=False)
    binary=opts.binary.resolve(strict=True)
    (target/"j31.py").write_bytes(edited)
    (target/"instrumented-test-bin").write_text(str(binary)+"\n")
    with binary.open("rb") as f:
        binary_hash=hashlib.file_digest(f,"sha256").hexdigest()
    (target/"driver.json").write_text(json.dumps(dict(source_driver_sha256=sha(source),adapted_driver_sha256=sha(edited),
        test=candidate.decode(), selectors=["HL_D101_RELEASE_BEFORE_JOIN","HL_D101_FORK_SLOTS"],binary_sha256=binary_hash),indent=2)+"\n")
if __name__=="__main__":
    main()
