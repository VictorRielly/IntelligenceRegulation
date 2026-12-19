#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check release files against an already-authenticated JSON manifest.

This checks file integrity, not signatures or public-key authenticity. Use a
trusted copy of this tool after authenticating the manifest independently.
The manifest contains a nonempty `files` mapping of relative paths to SHA-256.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('Duplicate manifest key: ' + key)
        result[key] = value
    return result


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def delivered_files(root, metadata):
    """Enumerate every entry, propagating directory and stat failures."""
    actual = set()
    pending = [root]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                path = Path(entry.path)
                name = str(path.relative_to(root))
                mode = entry.stat(follow_symlinks=False).st_mode
                if stat.S_ISDIR(mode):
                    pending.append(path)
                elif stat.S_ISREG(mode):
                    if name not in metadata:
                        actual.add(name)
                else:
                    raise ValueError('Non-regular release entry: ' + name)
    return actual


def verify(manifest):
    manifest = Path(manifest)
    if manifest.is_symlink() or not manifest.is_file():
        raise ValueError('Manifest must be a regular file')
    root = manifest.parent.resolve(strict=True)
    value = json.loads(manifest.read_text(), object_pairs_hook=unique_object)
    files = value.get('files') if isinstance(value, dict) else None
    if not isinstance(files, dict) or not files:
        raise ValueError('Manifest needs a nonempty files mapping')
    metadata = {manifest.name, manifest.name + '.rsa4096.sig', manifest.name + '.mldsa65.sig'}
    for name, expected in files.items():
        if (not isinstance(name, str) or not name or '\\' in name or ':' in name
                or any(ord(c) < 32 for c in name)):
            raise ValueError('Invalid manifest path')
        relative = PurePosixPath(name)
        if relative.is_absolute() or '..' in relative.parts or str(relative) != name or name in metadata:
            raise ValueError('Noncanonical or reserved manifest path: ' + name)
        if not isinstance(expected, str) or not re.fullmatch('[0-9a-f]{64}', expected):
            raise ValueError('Invalid SHA-256 for: ' + name)
        path = root
        for part in relative.parts:
            path = path / part
            if path.is_symlink():
                raise ValueError('Symlink is not permitted: ' + name)
    actual = delivered_files(root, metadata)
    if actual != set(files):
        raise ValueError('Manifest file list differs: extra=' + json.dumps(sorted(actual - set(files)))
                         + '; missing=' + json.dumps(sorted(set(files) - actual)))
    for name, expected in files.items():
        if digest(root / name) != expected:
            raise ValueError('Changed file: ' + name)
    return len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    args = parser.parse_args()
    try:
        count = verify(args.manifest)
    except (OSError, ValueError) as error:
        print('FAIL: ' + str(error), file=sys.stderr)
        return 1
    print('OK: ' + str(count) + ' file hashes match; signatures are a separate check')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
