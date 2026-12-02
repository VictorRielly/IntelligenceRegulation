"""D100 paths and public input identities. External models are provisioned separately."""
from pathlib import Path
import os
import sys

REPO = Path(os.environ["D100_REPO"]).resolve(strict=True)
ASTRA = REPO / "results/zk60_astra_20261026"
sys.path.insert(0, str(ASTRA / "app_small_receipt_20261129"))
import boundary_run
from proven_media.shieldstral_fast_runtime import NATIVE_MODELS

def export(role):
    name = "D100_VERIFY_EXPORT" if role == "verify" else "D100_PROVE_EXPORT"
    path = Path(os.environ[name]).resolve(strict=True)
    boundary_run.require(boundary_run.sha(path / "profile.json") == boundary_run.EXPORT_SHA, "installed A29 profile digest")
    return path

def fixture_root():
    return Path(os.environ.get("D100_CLASSIFIER_FIXTURE", Path(__file__).resolve().parent/"fixture")).resolve()

def fixture_identity(path):
    from phase_benchmark import fixture_files
    import hashlib, json
    ids, planes = fixture_files(path)
    hashes = {f"x_{s}_L{k:02}.bin":boundary_run.sha(planes/f"x_{s}_L{k:02}.bin")
              for k in range(26) for s in ("in","out")}
    inventory = hashlib.sha256(json.dumps(hashes,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    assert inventory == "8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c"
    assert boundary_run.sha(ids) == "cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136"
    return {"input_token_sequence_sha256":boundary_run.sha(ids),"activation_file_inventory_sha256":inventory,"planes":len(hashes)}

if __name__ == "__main__":
    import json
    os.umask(0o077)
    assert os.environ["ZK60_GUARD_RUN_ID"]
    path = fixture_root()
    if not path.exists():
        path.mkdir(mode=0o700)
        boundary_run.fixture(path, export("fixture"))
    record = fixture_identity(path)
    (Path(__file__).resolve().parent/"fixture-pin.json").write_text(json.dumps(record,indent=2)+"\n")
