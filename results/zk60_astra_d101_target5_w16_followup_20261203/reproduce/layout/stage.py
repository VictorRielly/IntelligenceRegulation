"""Stage exact observer P examples plus the source-only inert L payload."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

work = Path(os.environ["T5_LAYOUT_WORK"]).resolve()
p = Path(os.environ["T5_TIMING_STAGE"]).resolve() / "parent"
spec = importlib.util.spec_from_file_location('t5_build_pin', p / 'build.py')
assert spec and spec.loader
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)
pins = json.loads((p / 'validated-binaries.json').read_bytes())['binaries']
forest = work / 'example-src-L'
before = helper.example_sources(p, 'instrumented', forest)
for device in ('metal','cpu'):
    expected = pins[f'instrumented-{device}']
    assert before == {k: expected[k] for k in before}, (device, before, expected)
root = forest / helper.NATIVE

def manifest():
    return {x.relative_to(forest).as_posix():hashlib.file_digest(x.open('rb'),'sha256').hexdigest()
            for x in root.rglob('*') if x.is_file()}

pfiles = manifest()
kernel = helper.NATIVE / 'wide/row_fold/native/bat_kernel.rs'
payload = Path(__file__).with_name('inert.rs').read_bytes()
with (forest / kernel).open('ab') as f:
    f.write(payload)
lfiles = manifest()
assert pfiles.keys() == lfiles.keys()
assert [x for x in pfiles if pfiles[x] != lfiles[x]] == [kernel.as_posix()]
consolidate = lambda tree: hashlib.sha256(''.join(f'{tree[name]}  {name}\n' for name in sorted(tree)).encode()).hexdigest()
assert consolidate(pfiles) == before['source_sha256']
manifest_out = dict(parent='44b706eaa627ef4f2d71204ba2c0c4729977b444', p_examples=before,
                    l_examples=dict(source_sha256=consolidate(lfiles), source_files=len(lfiles)),
                    only_changed={kernel.as_posix():dict(before=pfiles[kernel.as_posix()], after=lfiles[kernel.as_posix()])},
                    untouched_parent_examples={key:pins[key] for key in ('instrumented-metal','instrumented-cpu')},
                    payload_sha256=hashlib.sha256(payload).hexdigest(), intended_text_bytes=5280)
(work / 'source-L.json').write_text(json.dumps(manifest_out,indent=2)+'\n')
print(json.dumps(manifest_out,indent=2))
