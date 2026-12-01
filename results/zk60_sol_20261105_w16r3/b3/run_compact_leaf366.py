#!/usr/bin/env python3
"""Finite compact306native test leaves and bounded public-artifact audit.

Called only inside fixed365guarded leaves. No arbitrary binary/source/target
or command arguments. Producer retains public receipts/verifier observations;
no input/owner/witness/model-matrix file is created by this wrapper.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from d78_public_transcript186 import require

HERE = Path(__file__).resolve().parent
OUT = HERE / "d78-census-validation365"
SPEC = HERE / "D78_CENSUS_VALIDATION_BATCH_365_SPEC.json"
PREFIX = "private_block::token_io::tests::"
TESTS = {"metadata": "d78_compact_profile_and_model306", "produce": "d78_compact_produces_complete306", "fresh": "d78_compact_saved_complete306_verifies_fresh"}


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def inputs():
    spec = json.loads(SPEC.read_text())
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "compact fixed input pin: " + name)
    binary = OUT / "hashline"
    require(binary.is_file() and not binary.is_symlink() and sha(binary) == json.loads((OUT / "binary.json").read_text())["sha256"], "compact fixed binary pin")
    return spec, binary


def run_test(case):
    spec, binary = inputs()
    mode, kind = ("outer", "metadata") if case == "metadata" else case.split("-")
    receipt = OUT / (mode + "-receipt")
    if kind == "produce":
        require(not receipt.exists() and not receipt.is_symlink(), "producer requires a fresh public receipt directory")
    elif kind == "fresh":
        require(receipt.is_dir() and not receipt.is_symlink(), "fresh verifier requires completed public receipt directory")
    env = {**os.environ, "HL_GPU": "0", "HL_GPU_REQUIRED": "0", "HL_B2_EQ_SCALED": "1" if mode == "scaled" else "0",
           "ZK60_D78_TOKEN_FRESH_DIR": str(receipt), "RAYON_NUM_THREADS": "1"}
    command = [str(binary), "--exact", PREFIX + TESTS[kind], "--nocapture", "--test-threads=1"]
    if kind != "metadata":
        command.append("--ignored")
    output = OUT / (case + ".native.log")
    started = time.monotonic()
    with output.open("x") as stream:
        child = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, env=env, timeout=500)
    text = output.read_text()
    require(child.returncode == 0 and "test result: ok. 1 passed; 0 failed; 0 ignored;" in text, "compact native test failed: " + case)
    marker = {"metadata": "D78-COMPACT-METADATA", "produce": "D78-COMPACT-SAVED", "fresh": "D78-COMPACT-FRESH"}[kind]
    require(marker in text, "compact native test marker: " + case)
    if kind == "fresh":
        require("all4saved segments accepted and11ordinary alterations refused" in text, "compact fresh verifier refusal coverage")
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "FIXED_COMPACT_NATIVE_TEST_PASS", "case": case,
              "test": PREFIX + TESTS[kind], "mode": mode, "wall_seconds": time.monotonic() - started,
              "scope": "Actual full native test execution. Metadata/producer/fresh remain separate leaves;fresh uses only regenerated public model and saved receipt,not witness/prover/owner inputs. Native verification is not yet independent compact replay or privacy/production acceptance.",
              "pins": {**spec["pins"], str(binary.relative_to(HERE)): sha(binary), str(output.relative_to(HERE)): sha(output)}}
    with (OUT / (case + ".qualification.json")).open("x") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "case", "wall_seconds")}))


def artifact_audit():
    spec, binary = inputs()
    from d78_blake3_primitive184 import Blake3Primitive
    from d78_compact_token_adapter313 import compact_token_fixture
    from d78_compact_profile309 import BLOCK, PROFILE
    from d78_compact_identity308 import model_preimages
    from d78_fixture_identity292 import check_fixture_identity
    from d78_token_bindings198 import load_token_capture
    from d78_schedule259 import check_schedule
    from d78_block_descriptors243 import check_block_definitions
    from d78_compact_public310 import recipe_functions, check_public_values
    from d78_block_tables249 import derive_table_order, check_table_order

    started = time.monotonic()
    source = HERE / "SOURCE-d78-363.json"
    expected_recipe = json.loads((HERE / "D78_COMPACT_PUBLIC_RECIPE_PREPARATION_311.json").read_text())
    expected_schedule = json.loads((HERE / "D78_COMPACT_SCHEDULE_PREPARATION_312.json").read_text())
    files = [SPEC, OUT / "binary.json", binary]
    modes = []
    with Blake3Primitive() as primitive, compact_token_fixture():
        model = model_preimages(primitive)
        for mode in ("outer", "scaled"):
            root = OUT / (mode + "-receipt")
            for path in sorted(root.iterdir()):
                require(not path.is_symlink(), "compact receipt symlink")
                require(path.name in {"capture", "public_statement.json", *[f"segment_{k:03}.bin" for k in range(4)]}, "unexpected retained compact producer artifact")
            require({p.name for p in root.iterdir()} == {"capture", "public_statement.json", *[f"segment_{k:03}.bin" for k in range(4)]}, "compact public artifact census")
            envelope, _, _, _ = load_token_capture(root / "capture", primitive, source_manifest=source, source_sha256=sha(source),
                profile=PROFILE, blocks=2, trusted_block_profile=BLOCK)
            binding = check_fixture_identity(envelope.run, envelope.public_statement, primitive, model)
            require(binding["model_identity"] == expected_recipe["predicted_model_identity"] and binding["block_digests"] == [expected_recipe["predicted_block_digest"]] * 2, "compact actual/predicted identity parity")
            cal = model["cal"]
            schedule = check_schedule(envelope, primitive, cal=cal, stage_cals=[cal, cal], gate=19, stage_gates=[19, 19], trusted_profile=PROFILE, trusted_block_profile=BLOCK)
            require(schedule["schedule_digest"].hex() == expected_schedule["predicted_schedule_digest"], "compact actual/predicted schedule parity")
            require(schedule["security_counter"] == expected_schedule["source_numeric_counter"], "compact actual/predicted source counter parity")
            private = public_cells = public_tables = 0
            for stage in envelope.stages[1:3]:
                _, _, _, facts = check_block_definitions(stage, BLOCK, base=model["base"], gate_shift=19, wrho_s=17)
                private += facts["private_descriptors"]
                geometry, _, draws, points, families = derive_table_order(stage, BLOCK, base=model["base"], gate_shift=19, wrho_s=17, equality_scaled=mode == "scaled")
                check_table_order(stage, families)
                functions = recipe_functions(geometry, draws, points, stage["logup_challenges"], model["activation"])
                for argument, rows in zip(stage["arguments"], families):
                    recipes = [table for row in rows for table in row["tables"]]
                    for actual, recipe in zip(argument["tables"], recipes):
                        if recipe["kind"] == "public":
                            require(recipe["label"] in functions, "compact source public table recipe coverage")
                            values = envelope.arrays.public(actual)
                            check_public_values(recipe["label"], values, functions[recipe["label"]])
                            public_tables += 1
                            public_cells += len(values)
            require(private == 434, "compact actual private descriptor census")
            segments = []
            for at in range(4):
                path = root / f"segment_{at:03}.bin"
                require(path.stat().st_size == envelope.public_statement["segment_bytes"][at] and path.stat().st_size < 256 * 1024 * 1024, "compact serialized segment bound")
                segments.append({"bytes": path.stat().st_size, "sha256": sha(path)})
                files.append(path)
            capture = root / "capture"
            require(not (capture / "arrays.bin").is_symlink() and (capture / "arrays.bin").stat().st_size <= 512 * 1024 * 1024, "compact public capture store bound")
            modes.append({"mode": mode, "model_binding": binding, "schedule_digest": schedule["schedule_digest"].hex(),
                          "source_numeric_counter": schedule["security_counter"], "private_descriptors": private,
                          "source_public_tables_checked": public_tables, "source_public_cells_checked": public_cells,
                          "segments": segments, "capture_array_bytes": (capture / "arrays.bin").stat().st_size})
            files += [root / "public_statement.json", capture / "manifest.json"]
            for path in sorted(capture.rglob("*")):
                require(not path.is_symlink(), "compact capture symlink")
                if path.is_file():
                    files.append(path)
    for key in ("model_binding", "schedule_digest", "source_numeric_counter", "private_descriptors"):
        require(modes[0][key] == modes[1][key], "compact two-mode public/source metadata parity")
    report = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "COMPLETE_NATIVE_COMPACT_TOKEN_ARTIFACT_AND_SOURCE_PREIMAGE_AUDIT_PASS",
              "modes": modes, "wall_seconds": time.monotonic() - started,
              "independent_complete_wire_CFS_M_PCS_replay_established": False,
              "scope": "Both actual native complete compact token receipts/fresh verification gates precede this audit. Strict197/198capture/header/source-manifest checks,independent308model/block preimage and259schedule/counter parity,243private descriptor fields,and every310public table are checked in both actual modes.249table order receives the explicit equality-scaled flag;310recipe functions derive the same model-dependent public values. Public segment/capture hashes/lengths/sourcepins retained;no owner/witness/raw model matrix artifact. This is native receipt+bounded source-metadata audit,not independent full serialized compact/outer FS/M/PCS acceptance or privacy/production/checkpoint authorization.",
              "pins": {**spec["pins"], **{str(path.relative_to(HERE)): sha(path) for path in files}}}
    with (OUT / "artifact.qualification.json").open("x") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    print(json.dumps({"status": report["status"], "modes": len(modes), "wall_seconds": report["wall_seconds"]}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=("metadata", "outer-produce", "outer-fresh", "scaled-produce", "scaled-fresh", "audit"), required=True)
    case = parser.parse_args().case
    artifact_audit() if case == "audit" else run_test(case)
