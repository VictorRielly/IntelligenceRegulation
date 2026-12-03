"""Stage the pinned D100 fixture and Sol's clocks, giving first W2 its own label."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    repo = Path.cwd()
    stage = Path(sys.argv[2]).resolve()
    stage.mkdir(parents=True, mode=0o700, exist_ok=False)
    target = stage / "profile"
    original = repo / "results/zk60_sol_d101_ah_20261203"
    helpers = repo / "results/zk60_astra_d101_20261202/reproduce"
    subprocess.run([sys.executable, "-B", helpers/"stage_d101.py", sys.argv[1], target], check=True)
    spec = importlib.util.spec_from_file_location("stage", repo/"results/zk60_astra_d100_20261202/reproduce/stage.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    data = (original/"reproduce/subphases.patch").read_bytes()
    published = json.loads((original/"source-evidence.json").read_bytes())
    assert sha256(data).hexdigest() == published["patch_sha256"]
    substitutions = {
        b'super::ah_trace::span("bat_claim_terms")': b'super::ah_trace::span("w2_bat_claim_terms")',
        b'= ah_trace::span("bat_claim_terms")': b'= ah_trace::span("later_bat_claim_terms")',
    }
    for old, new in substitutions.items():
        assert data.count(old) == 1
        data = data.replace(old,new)
    base = module.snapshot(target/"instrumented")
    manifest = json.loads((target/"source-manifest.json").read_bytes())
    assert module.inventory(base) == manifest["instrumented"]["source_sha256"]
    # The platform's patch utility supports addition of Sol's new ah_trace.rs.
    patch = stage/"subphases-w2.patch"
    patch.write_bytes(data)
    subprocess.run(["patch", "-p1", "-F", "0", "-E", "--batch", "-d", target/"instrumented", "-i", patch], check=True)
    patched = module.snapshot(target/"instrumented")
    changed = {n:sha256(v).hexdigest() for n,v in patched.items() if base.get(n) != v}
    assert set(changed)==set(published["changed"])
    evidence = dict(revision=manifest["revision"],instrumented_base_inventory=module.inventory(base),
                    scratch_inventory=module.inventory(patched),patch_sha256=sha256(data).hexdigest(),
                    parent_patch_sha256=published["patch_sha256"],changed=changed)
    (stage/"source-evidence.json").write_text(json.dumps(evidence,indent=2)+"\n")
    for name in ("readback.py","driver.py"):
        shutil.copyfile(original/"reproduce"/name,stage/name)
    print(json.dumps(evidence))


if __name__=="__main__":
    main()
