"""Read-only Git verification and scratch reassembly of the audited J patch."""

import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare_joint_release import (ANCHOR, COMPOSED, HERE, MANIFEST_NAME, NATIVE_REL,
                                   PATCH_NAME, git, prepare, require, sha)

PREFLIGHT_NAME = 'W16B6J_SOURCE_PREFLIGHT.json'
INTEGRATION = 'refs/heads/perf/zk-batch-optimizations'
REBIND_RESULT = 'W16B6J_REBIND_READBACK.json'


def package(root):
    raw_patch = (root/PATCH_NAME).read_bytes()
    raw_manifest = (root/MANIFEST_NAME).read_bytes()
    raw_preflight = (root/PREFLIGHT_NAME).read_bytes()
    manifest, preflight = map(json.loads, (raw_manifest, raw_preflight))
    require(manifest['base_commit']==ANCHOR and manifest['base_native_sha256']==COMPOSED,
            'compare against the previously audited exact Batch 3 candidate package')
    require(preflight['manifest_sha256']==sha(raw_manifest)
            and preflight['patch_sha256']==manifest['patch_sha256']==sha(raw_patch)
            and preflight['native_sha256']==manifest['native_sha256']==preflight['metadata']['native_sha256'],
            'preflight binds reviewed patch, manifest, and exact native source')
    return raw_patch, manifest, sha(raw_manifest), sha(raw_preflight)


def target(merge):
    require(git('rev-parse','--verify',merge+'^{commit}').decode().strip()==merge,
            'explicit full integrated Batch 3 commit')
    git('merge-base','--is-ancestor',ANCHOR,merge)
    git('merge-base','--is-ancestor',merge,INTEGRATION)
    return merge


def rebind(work, reference, merge):
    original, audited, audited_manifest, audited_preflight = package(reference)
    commit = target(merge) if merge else ANCHOR
    selected_tree=git('rev-parse', f'{commit}:{NATIVE_REL}').decode().strip()
    require(selected_tree==audited['base_native_tree'], 'same complete tested Batch 3 Git tree')
    result=prepare(work,commit)
    require((work/PATCH_NAME).read_bytes()==original, 'complete J patch remains byte-identical')
    require(result=={**audited,'base_commit':commit}, 'no change beyond exact base commit identity')
    record={'scope':'Git and exact source reassembly only. No proof, build or qualification started.',
            'mode':'integrated-merge-rebind' if merge else 'exact-anchor-rehearsal-only',
            'audited_anchor':ANCHOR, 'rebind_base_commit':commit, 'base_git_tree':selected_tree,
            'base_parents':git('show','-s','--format=%P',commit).decode().split(),
            'base_native_sha256':COMPOSED, 'j_native_sha256':result['native_sha256'],
            'patch_sha256':result['patch_sha256'],'same_patch_bytes':True,
            'source_preflight_sha256':audited_preflight, 'source_manifest_sha256':audited_manifest,
            'rebound_manifest_sha256':sha((work/MANIFEST_NAME).read_bytes()),'identical_native_source':True}
    with (work/REBIND_RESULT).open('x') as f:
        json.dump(record,f,indent=2,sort_keys=True)
        f.write('\n')
    return record


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('--reference',type=Path,default=HERE/'w16b6j_release')
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--merge',help='exact Batch 3 merge on the integration branch')
    mode.add_argument('--recheck-anchor',action='store_true',help='rehearsal only, does not assert the merge exists')
    a=p.parse_args()
    print(json.dumps(rebind(a.work.resolve(),a.reference.resolve(strict=True),a.merge),indent=2,sort_keys=True))
