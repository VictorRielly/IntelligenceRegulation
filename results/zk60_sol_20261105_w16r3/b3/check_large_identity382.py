#!/usr/bin/env python3
"""Fixed identity leaf with authenticated reused paths and durable public result checkpoint."""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import time

from d78_large_blake3_primitive357 import LargeBlake3Primitive, BINARY
from d78_admission_identity376 import RUNS, RUNG, components, reconstruct, encode_model
from d78_public_transcript186 import require
from run_large_identity_recovery383 import HERE, OUT, SPEC, sha, write_new, verify

def inputs():
    spec = json.loads(SPEC.read_text())
    verify(spec)
    return spec

def report(name, status, values, paths):
    spec = inputs()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss + resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    result = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": status, **values,
              "combined_parent_child_peak_rss_upper_bound_bytes": peak,
              "pins": {**spec["pins"], SPEC.name: sha(SPEC), **{str(p.relative_to(HERE)): sha(p) for p in paths}}}
    write_new(OUT / (name + ".qualification.json"), result)
    print(json.dumps({k: v for k, v in result.items() if k not in ("pins", "profiles")}), flush=True)

def identities():
    inputs()
    started = time.monotonic()
    prepared_path = HERE / "D78_THREE_SYNTHETIC_ADMISSION_IDENTITY_PREPARATION_355.json"
    preparation = json.loads(prepared_path.read_text())
    predictions = {r["profile"]: r for r in preparation["profiles"]}
    paths, native = [prepared_path, BINARY, BINARY.parent / "binary.json", HERE / "d78-large-identity359/primitive.qualification.json", HERE / "d78-large-identity359/primitive.guard.json"], {}
    admission = HERE / "d78-native-admission346"
    for mode in ("outer", "scaled"):
        qualification_path = admission / (mode + ".qualification.json")
        qualification = json.loads(qualification_path.read_text())
        require(qualification["status"] == "FULL_NATIVE_DEFINE_AND_PUBLIC_SYNTHETIC_ADMISSION_PASS", "actual full admission qualification required")
        for name, expected in qualification["pins"].items():
            path = Path(name) if Path(name).is_absolute() else HERE / name
            require(path.is_file() and not path.is_symlink() and sha(path) == expected, "native admission evidence changed: " + name)
        path = admission / (mode + ".sanitized.json")
        native[mode] = json.loads(path.read_text())
        require(len(native[mode]) == 6, "actual native admission case count")
        paths.extend((path, qualification_path))
    for path in paths:
        require(path.is_file() and not path.is_symlink(), "qualified reused identity input is missing: " + str(path))
    results = []
    with LargeBlake3Primitive() as primitive:
        for profile in RUNS:
            model = reconstruct(primitive, profile)
            data = components(profile)
            preimage_hash = hashlib.sha256()
            from d78_admission_identity376 import block_chunks
            for chunk in block_chunks(data):
                preimage_hash.update(chunk)
            predicted = predictions[profile]
            require(model["block_preimage_bytes"] == predicted["block_preimage_bytes"] and preimage_hash.hexdigest() == predicted["block_preimage_sha256"], "actualBLAKE3input differs from355preimage prediction")
            layer = model["record"]["layers"][0]
            require([v.hex() for v in layer["word_sha256"]] == predicted["word_sha256"] and [v.hex() for v in layer["table_sha256"]] == predicted["table_sha256"], "word/tablepreimage prediction changed")
            expected = model["model_identity"].hex()
            for mode, cases in native.items():
                found = [r for r in cases if r["profile"] == profile]
                require(len(found) == 2 and all(type(r["registry_checked"]) is bool for r in found) and {r["registry_checked"] for r in found} == {False, True}, "native ordinary/covered case coverage")
                for case in found:
                    require(case["model_identity"] == expected and case["run_profile"] == RUNS[profile] and case["base"] == data["base"] and case["gate"] == data["gate"] and case["model_test_synthetic_waiver"] is (profile != RUNG), "independent public synthetic identity differs from native301: " + mode + ":" + profile)
            results.append({"profile": profile, "model_identity": expected, "block_digest": model["block_digest"].hex(),
                            "block_preimage_bytes": model["block_preimage_bytes"], "model_preimage_bytes": len(encode_model(model["record"])),
                            "native_cases_compared": 4, "native_test_synthetic_waiver": profile != RUNG, "native_synthetic_tied_record": model["record"]["tied"] is not None})
    checkpoint = OUT / "native-identities.observed.json"
    write_new(checkpoint, {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "status": "ALL_NATIVE_IDENTITY_COMPARISONS_COMPLETED_BEFORE_REPORT_PACKAGING",
              "native_cases_compared": 12, "profiles": results,
              "spec_sha256": sha(SPEC), "worker_sha256": sha(BINARY),
              "recipe_sha256": sha(HERE / "d78_admission_identity376.py"),
              "qualification_report_packaged": False,
              "scope": "Public comparison results checkpoint, not controller/guard success. All3source-generated identities matched12native cases before this checkpoint; final qualification still required."})
    paths.append(checkpoint)
    report("identities", "ALL_THREE_EXACT_NATIVE301_IDENTITIES_PASS_WITH_SYNTHETIC_SHIELD_TIED_RECORD",
           {"profiles": results, "native_cases_compared": 12, "wall_seconds": time.monotonic() - started,
            "scope": "Exact publicsynthetic301fixtures only,threegeometries/tworegistrypaths/bothB2modes. AllblockpreimageBLAKE3andmodelrecordBLAKE3now independently generated from376recipe using unchanged354publicblockpreimages,including fixedShieldstralYaRNmetadata and exactly5native-test syntheticShieldtiedfields. NativeBLAKE3library issharedtrustedprimitive;IEEE754/libm portability/generalexternalcheckpoint/tiedmodelauth remainopen. No newnativeadmission/proof run orrawmatrix/preimagefile;not actualtrained8Bproof/wholeviewprivacy/formal/adoption/freeze."}, paths)

if __name__ == "__main__":
    identities()
