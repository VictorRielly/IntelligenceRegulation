"""Verify that the freeze-gate fix moved one test without changing any production byte."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import textwrap

OLD='a3a9169563e578d3953a99d8d4ac46c28fdb5ea4'
PATCH='7513cdffa22dd908d206e1dde423e998aa4d51e8c6c6aa4cf99fe0ca5e705ffe'
NATIVE='ops/zkp-mvp/gpu-metal/'
CRATES=('hashline','zkp-core','wide','multiproof','private-block-kernel','private-block-kernel-shaped')
RNG=NATIVE+'zkp-core/src/rng.rs'
TEST=NATIVE+'zkp-core/src/rng_t6_oracle_test.rs'
FREEZE=NATIVE+'hashline/src/private_block/hash_domain_tests.rs'
FUNCTION='t6_bulk_matches_independent_stock_xof_blocks_at_unaligned_boundary'


def sha(data):return hashlib.sha256(data).hexdigest()


def inventory(files):
    return sha(''.join(f'{sha(files[k])}  {k}\n' for k in sorted(files)).encode())


def run(repo, patch, final):
    def git(*args):return subprocess.check_output(['git','-C',repo,*args])
    def native(rev):
        raw=git('archive',rev,'--',*[NATIVE+crate for crate in CRATES])
        with tarfile.open(fileobj=io.BytesIO(raw)) as src:
            return {e.name:src.extractfile(e).read() for e in src if e.isfile()}
    assert sha(patch.read_bytes())==PATCH
    old=native(OLD)
    assert inventory(old)=='ebf46921c14c1b9d9423163aeaa986fbd960eb8066eae9b564b201045c1825ba'
    with tempfile.TemporaryDirectory() as td:
        path=Path(td,RNG);path.parent.mkdir(parents=True);path.write_bytes(old[RNG]);subprocess.run(['git','apply',str(patch.resolve())],cwd=td,check=True)
        projected=dict(old);projected[RNG]=path.read_bytes();projected[TEST]=Path(td,TEST).read_bytes()
    committed=None
    if final:
        committed=git('rev-parse',final+'^{commit}').decode().strip()
        assert sorted(git('diff','--name-only',OLD,committed).decode().splitlines())==sorted([RNG,TEST])
        new=native(committed);assert new==projected
    else:
        new=projected
        assert sorted(git('diff','--cached','--name-only',OLD).decode().splitlines())==sorted([RNG,TEST])
        for name in (RNG,TEST):assert git('show',':'+name)==new[name]
    assert set(new)-set(old)=={TEST} and set(old)-set(new)==set()
    assert [k for k in old if old[k]!=new[k]]==[RNG]
    start=old[RNG].index(('    #[test]\n    fn '+FUNCTION+'() {').encode())
    stop=old[RNG].index(b'\n    }\n\n',start)+len(b'\n    }\n\n')
    moved=old[RNG][start:stop]
    cfg=b'\n#[cfg(test)]\n#[path = "rng_t6_oracle_test.rs"]\nmod t6_oracle_test;\n'
    assert new[RNG]==old[RNG][:start]+old[RNG][stop:]+cfg
    header,body=new[TEST].split(b'#[test]\n',1)
    assert [line for line in header.splitlines() if not line.startswith(b'//!') and line.strip()]==[b'use super::{ZkRng, RNG_BLOCK};']
    assert textwrap.dedent(moved.decode()).strip()==('#[test]\n'+body.decode()).strip()
    mark=b'#[cfg(test)]\nmod tests {'
    old_code=old[RNG].split(mark)[0];new_code=new[RNG].split(mark)[0]
    assert old_code==new_code and len(old_code)>12000 and old[RNG].count(mark)==new[RNG].count(mark)==1
    assert old[RNG].count(b'finalize_xof(')==2 and new[RNG].count(b'finalize_xof(')==new[TEST].count(b'finalize_xof(')==1
    left=dict(old);left[RNG]=old_code
    right=dict(new);del right[TEST];right[RNG]=new_code
    assert left==right and old[FREEZE]==new[FREEZE]
    return dict(qualified_pin=OLD,committed_gate_fix=committed,evidence_kind='committed follow-up' if committed else 'draft and staged index',
                exact_patch_sha256=PATCH,files_before=len(old),files_after=len(new),unchanged_complete_files=len(old)-1,
                native_inventory_before=inventory(old),native_inventory_after=inventory(new),
                common_inventory_after_excluding_only_changed_test_text=inventory(left),rng_production_prefix_sha256=sha(old_code),
                rng_production_prefix_bytes=len(old_code),freeze_file_sha256=sha(old[FREEZE]),
                moved_test_sha256=sha(textwrap.dedent(moved.decode()).strip().encode()),changed=[RNG,TEST],
                test_file_sha256=sha(new[TEST]),rng_sha256=[sha(old[RNG]),sha(new[RNG])])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('repo',type=Path);p.add_argument('patch',type=Path);p.add_argument('--commit');p.add_argument('output',type=Path);a=p.parse_args();a.output.write_text(json.dumps(run(a.repo.resolve(),a.patch.resolve(),a.commit),indent=2)+'\n')
