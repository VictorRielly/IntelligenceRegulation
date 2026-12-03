"""Stage archived fixed-coin positive controls against the exact selected revision."""
import importlib.util
import json
from pathlib import Path
import sys

repo=Path.cwd()
package=repo/'results/zk60_astra_d100_20261202/reproduce'
spec=importlib.util.spec_from_file_location('d100_stage',package/'stage.py')
st=importlib.util.module_from_spec(spec)
spec.loader.exec_module(st)
root=Path(sys.argv[1])
base=st.snapshot(root/'reference')
source=json.loads((root/'source-manifest.json').read_bytes())
assert st.inventory(base)==source['reference']['source_sha256']
manifest=json.loads((package/'patches/manifest.json').read_bytes())
checks={}
for size in (3,8):
    arm=f'parity{size}-reference'
    info=manifest['arms'][arm]
    patch=(package/'patches'/(arm+'.patch')).read_bytes()
    assert st.sha(patch)==info['patch_sha256'] and info['parent']=='reference'
    files=st.overlay(base,patch)
    dest=root/arm
    dest.mkdir(mode=0o700)
    for name,data in files.items():
        path=dest/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    checks[arm]=dict(patch_sha256=st.sha(patch),source_sha256=st.inventory(files),file_count=len(files))
    assert st.inventory(st.snapshot(dest))==checks[arm]['source_sha256']
(root/'fixed-coin-source-manifest.json').write_text(json.dumps(dict(revision=source['revision'],controls=checks),indent=2)+'\n')
print(root.name,checks)
