"""Bounded private stdin/stdout protocol; parent and child share one guard.

No listener, external connection, automatic restart or accepted app selection.
Only the process owning these anonymous pipes can submit work.
"""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import sys

MAX_FRAME = 8192
MAX_REQUESTS = 1024


def bound_path(root, value, *, output=False):
    if type(value) is not str:
        raise ValueError('invalid private path')
    path = Path(value)
    if not path.is_absolute() or '..' in path.parts or not path.is_relative_to(root) or path == root:
        raise ValueError('private path outside session')
    parent = path.parent
    if parent.resolve(strict=True) != parent:
        raise ValueError('private parent alias')
    while parent.is_relative_to(root):
        info = parent.stat()
        if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
            raise ValueError('private parent permissions')
        if parent == root:
            break
        parent = parent.parent
    if path.is_symlink() or (output and path.exists()):
        raise ValueError('private output already exists or path is an alias')
    if not output:
        info = path.stat()
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
            raise ValueError('private input permissions')
    return path


def dispatch(engine, root, request):
    if not isinstance(request, dict) or set(request) != {'id', 'op', 'input', 'output'}:
        raise ValueError('invalid request fields')
    if request['op'] not in ('write', 'tokenize'):
        raise ValueError('unknown operation')
    source = bound_path(root, request['input'])
    output = bound_path(root, request['output'], output=True)
    if request['op'] == 'write':
        from engine import authenticated_module
        old = authenticated_module()
        rows = json.loads(old.private_read(source, 65536))
        if not isinstance(rows, list) or not 1 <= len(rows) <= 24:
            raise ValueError('invalid category request count')
        for row in rows:
            if not isinstance(row, dict):
                raise ValueError('invalid category request')
            bound_path(root, row.get('content_file'))
        return engine.write(source, output)
    return engine.tokenize(source, output)


def serve(engine, root, reader, writer):
    def emit(value):
        writer.write(json.dumps(value, separators=(',', ':')) + '\n')
        writer.flush()
    emit({'event': 'ready', **engine.ready})
    seen = set()
    for _ in range(MAX_REQUESTS):
        raw = reader.readline(MAX_FRAME + 1)
        if not raw:
            return 0
        if len(raw) > MAX_FRAME or not raw.endswith(b'\n'):
            emit({'event': 'fatal', 'reason': 'invalid frame'})
            return 2
        request_id = None
        valid_id = False
        try:
            request = json.loads(raw)
            request_id = request.get('id') if isinstance(request, dict) else None
            if type(request_id) is not str or not re.fullmatch(r'[a-zA-Z0-9_-]{1,64}', request_id):
                raise ValueError('invalid id')
            valid_id = True
            if request_id in seen:
                raise ValueError('duplicate id')
            seen.add(request_id)
            result = dispatch(engine, root, request)
            emit({'event': 'served', 'id': request_id, 'ok': True, **result})
        except (ValueError, OSError, KeyError, TypeError):
            # No private paths, text, token ids, margins or exception details in replies.
            emit({'event': 'served', 'id': request_id if valid_id else None,
                  'ok': False, 'reason': 'request refused'})
        except Exception:
            emit({'event': 'fatal', 'reason': 'writer failed'})
            return 1
    emit({'event': 'fatal', 'reason': 'request limit reached'})
    return 2


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--export', type=Path, default=None,
                        help='Pinned native-format export; omitted preserves the baseline')
    args = parser.parse_args()
    os.umask(0o077)
    root = args.root.resolve(strict=True)
    info = root.stat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError('private session root required')
    from engine import ResidentWriter, ROOT
    if root.is_relative_to(ROOT):
        raise ValueError('owner-private worker state must be outside repository')
    return serve(ResidentWriter(export=args.export), root, sys.stdin.buffer, sys.stdout)


if __name__ == '__main__':
    raise SystemExit(main())
