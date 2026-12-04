"""Replay both reviewed patches on the rewritten first parent and compare the final native tree."""
import argparse
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

import qualify_repin as relocation
import review


PARENT = '562f38edf5feae435aee15444c4d8f5e2327e394'
CANDIDATE = '740bca7b50afe58554934ba5e15d376c2fa7befe'
RECIPES = Path(__file__).resolve().parent


def verify(repo):
    def git(*args):
        return subprocess.check_output(['git', '-C', repo, *args])

    def snapshot(rev):
        archive = git('archive', rev, '--', *(relocation.NATIVE + c for c in relocation.CRATES))
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            assert tar.pax_headers['comment'] == rev
            return {entry.name: tar.extractfile(entry).read() for entry in tar if entry.isfile()}

    previous = json.loads((RECIPES.parent / 'TEST-RELOCATION.json').read_bytes())
    assert git('show', '-s', '--format=%P', CANDIDATE).decode().strip() == PARENT
    changes = sorted([*review.FILES, relocation.TEST])
    assert git('diff', '--name-only', PARENT, CANDIDATE).decode().splitlines() == changes
    base = snapshot(PARENT)
    target = snapshot(CANDIDATE)
    draft = RECIPES / 'target6.patch'
    fix = RECIPES / 'test-only.patch'
    assert review.digest(draft.read_bytes()) == review.DRAFT
    assert review.digest(fix.read_bytes()) == previous['exact_patch_sha256']
    staged = dict(base)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name in review.FILES:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(base[name])
        subprocess.run(['git', 'apply', str(draft)], cwd=root, check=True)
        staged.update({name: (root / name).read_bytes() for name in review.FILES})
        draft_inventory = relocation.inventory(staged)
        assert draft_inventory == previous['native_inventory_before']
        subprocess.run(['git', 'apply', str(fix)], cwd=root, check=True)
        staged.update({name: (root / name).read_bytes() for name in changes})
    assert staged == target
    final_inventory = relocation.inventory(target)
    assert final_inventory == previous['native_inventory_after']
    result = dict(parent=PARENT, candidate=CANDIDATE, parent_files=len(base), candidate_files=len(target),
                  parent_native_sha256=relocation.inventory(base), draft_native_sha256=draft_inventory,
                  candidate_native_sha256=final_inventory, changed_files=changes,
                  public_index_model=review.cursor_check())
    assert result['public_index_model'] == json.loads((RECIPES.parent / 'REVIEW.json').read_bytes())['public_index_model']
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path)
    print(json.dumps(verify(parser.parse_args().repo.resolve()), indent=2))
