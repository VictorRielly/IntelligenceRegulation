"""Check the exact draft and independently enumerate cursor transitions using public indices."""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

BASE = '386b017d74ad620bdcd7dfe374fa4a39adec3d66'
PIN = 'a3a9169563e578d3953a99d8d4ac46c28fdb5ea4'
DRAFT = '83f249f07f66a54b90091cbafd4c38ffb1137df5ae9a76b7a2e732e0c3ee6436'
BLOCK = 8192
SALT = 32
NATIVE = 'ops/zkp-mvp/gpu-metal/'
FILES = sorted(NATIVE + s for s in ('wide/row_fold/native/tests.rs', 'wide/row_fold/native.rs', 'zkp-core/src/rng.rs'))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_check(repo, patch):
    def git(*args):
        return subprocess.check_output(['git', '-C', repo, *args])
    assert digest(patch.read_bytes()) == DRAFT
    assert git('show', '-s', '--format=%P', PIN).decode().strip() == BASE
    assert sorted(git('diff', '--name-only', BASE, PIN).decode().splitlines()) == FILES
    files = {}
    with tempfile.TemporaryDirectory() as target:
        for name in FILES:
            path = Path(target, name)
            path.parent.mkdir(exist_ok=True, parents=True)
            data = git('show', BASE + ':' + name)
            path.write_bytes(data)
            files[name] = {'parent': digest(data)}
        subprocess.run(['git', 'apply', str(patch.resolve())], cwd=target, check=True)
        for name in FILES:
            data = Path(target, name).read_bytes()
            assert data == git('show', PIN + ':' + name)
            files[name]['candidate'] = digest(data)
    return files


def cursor_check():
    # Unique integer labels for each public byte position, including current buffer and three further blocks.
    labels = array('I', range(4 * BLOCK))
    cases = 0
    split_cases = 0
    exact_end = 0
    for start in range(0, BLOCK + 1, 8):
        near = (BLOCK - start) // SALT
        counts = {0, 1, 2, 17, 256, 257, *[max(0, near + offset) for offset in (-1, 0, 1, 2, 255, 256, 257)]}
        for count in counts:
            total = count * SALT
            remaining = total
            cursor = start
            block = 0
            suffix = array('I')
            output = array('I')
            crossed_salt = False
            while remaining:
                if cursor == BLOCK:
                    block += 1
                    cursor = 0
                take = min(remaining, BLOCK - cursor)
                first = block * BLOCK + cursor
                span = labels[first:first + take]
                if suffix:
                    needed = SALT - len(suffix)
                    assert 0 < needed <= len(span)
                    output.extend(suffix + span[:needed])
                    span = span[needed:]
                    crossed_salt = True
                complete = (len(span) // SALT) * SALT
                output.extend(span[:complete])
                suffix = span[complete:]
                cursor += take
                remaining -= take
            assert not suffix and output == labels[start:start + total]
            # Independent scalar oracle for a lazy reader. The final non-empty draw owns the buffer it ends in.
            end = start + total
            expected_block = (end - 1) // BLOCK if total else 0
            expected_cursor = end - expected_block * BLOCK
            assert (block, cursor) == (expected_block, expected_cursor)
            assert labels[block * BLOCK:(block + 1) * BLOCK] == labels[expected_block * BLOCK:(expected_block + 1) * BLOCK]
            cases += 1
            split_cases += crossed_salt
            exact_end += int(total > 0 and cursor == BLOCK)
    return dict(buffer_bytes=BLOCK, legal_cursors=BLOCK // 8 + 1, index_model_cases=cases,
                cases_with_split_salts=split_cases, positive_exact_block_ends=exact_end)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path)
    p.add_argument('draft', type=Path)
    a = p.parse_args()
    print(json.dumps(dict(parent=BASE, candidate=PIN, draft_sha256=DRAFT,
                          files=source_check(a.repo, a.draft), public_index_model=cursor_check()), indent=2))
