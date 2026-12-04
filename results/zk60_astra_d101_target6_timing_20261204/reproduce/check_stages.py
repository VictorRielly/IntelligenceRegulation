"""Compare checked-out build inputs with the measured manifests before and after building."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def read(path):
    return json.loads(path.read_bytes())

def verify(repo, work):
    inv = module('stage_inventory', repo / 'results/zk60_astra_d100_20261202/reproduce/stage.py')
    rows = {}
    for arm in ('parent', 'candidate'):
        root = work / 'timing-stages' / arm
        build = module('build_' + arm, root / 'build.py')
        manifest = read(root / 'source-manifest.json')
        timers = read(root / 'timers.json')
        adapter = read(work / 'timing-run' / ('plain-stream-' + arm) / 'adapter.json')
        rev = manifest['revision']
        assert rev == timers['revision'] == adapter['revision']
        result = {}
        for mode, expected in [('reference', manifest['reference']['source_sha256']),
                               ('instrumented', timers['instrumented_source_sha256'])]:
            tree = inv.snapshot(root / mode)
            assert inv.inventory(tree) == expected
            with tempfile.TemporaryDirectory() as td:
                examples = build.example_sources(root, mode, Path(td))
            if mode == 'reference':
                assert examples['source_sha256'] == manifest['resident_sha256']
            result[mode] = dict(j31=expected, classifier=examples, files=len(tree))
        stream = work / 'timing-run' / ('plain-stream-' + arm) / 'reference'
        assert inv.inventory(inv.snapshot(stream)) == adapter['source_sha256']
        assert adapter['ordinary_reference_sha256'] == result['reference']['j31']
        bins = root / 'validated-binaries.json'
        if bins.exists():
            decoded = read(bins)['binaries']
            for mode in ('reference','instrumented'):
                for device in ('cpu','metal'):
                    row = decoded[mode+'-'+device]
                    assert row['source_sha256'] == result[mode]['classifier']['source_sha256']
                    assert row['source_files'] == result[mode]['classifier']['source_files']
        rows[arm] = dict(revision=rev, ordinary_and_diagnostic=result, stream=adapter['source_sha256'])
    assert subprocess.check_output(['git','-C',repo,'rev-parse',rows['candidate']['revision']+'^'],text=True).strip()==rows['parent']['revision']
    return rows

if __name__ == '__main__':
    root, output = (Path(s).resolve() for s in sys.argv[1:])
    output.write_text(json.dumps(verify(Path.cwd().resolve(), root), indent=2)+'\n')
