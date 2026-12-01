#!/usr/bin/env python3
"""Fixed363census/full-suite and same-binary compact proofs/independent replays.

No arbitrary command/source/target options. Every compile/test leaf uses the
unchanged common guard/locks/gap and328poll policy. Runs only after original347/349failure and346/297
recovery success. S33 enumerates the existing typed test ID; no rule is waived. Existing190three baseline failures remain explicit.
"""
import argparse
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from d78_public_transcript186 import require
from guard_launch_policy328 import guard_environment
from run_compact_batch329 import HERE, ROOT, GUARD_SHA, GAP_SHA, sha, write_new

OUT = HERE / "d78-census-validation365"
SPEC = HERE / "D78_CENSUS_VALIDATION_BATCH_365_SPEC.json"
SOURCE = HERE / "SOURCE-d78-363.json"
FIXTURES = ROOT / "results/zk60_1b_native_20261017/r13/loader-fixtures"
BASELINE_BINARY = HERE / "binaries-d78-190/hashline"
REFERENCE = HERE.parent / "b2/references/leanmerge_full_20261106.log"
PREFIX = "private_block::"
TESTS = {
    "s24": PREFIX + "s24_tests::every_registered_profile_is_covered_and_every_tagged_ones_keys_are_pairwise_distinct",
    "s25-kinds": PREFIX + "s25_tests::every_hash_input_kind_of_every_registered_profile_is_printed_with_its_length",
    "s25-keys": PREFIX + "s25_tests::stage_24s_twelve_key_test_still_covers_every_tagged_profile",
    "s33": PREFIX + "s33_tests::every_registered_profile_context_and_label_is_printable_ascii_with_no_nul",
}
NEW_TESTS = {PREFIX + "token_io::tests::" + name for name in ("d78_compact_profile_and_model306", "d78_compact_produces_complete306", "d78_compact_saved_complete306_verifies_fresh")}
NEW_IGNORED = NEW_TESTS - {PREFIX + "token_io::tests::d78_compact_profile_and_model306"}


def commands():
    manifest = str(HERE / "source-d78-363/hashline/Cargo.toml")
    cpu = ["cargo", "check", "--release", "--locked", "--offline", "--tests", "--no-default-features", "--message-format=json", "--manifest-path", manifest, "--target-dir", str(OUT / "target-cpu")]
    build = ["cargo", "test", "--release", "--locked", "--offline", "--features", "gpu-metal", "--lib", "--no-run", "--message-format=json", "--manifest-path", manifest, "--target-dir", str(OUT / "target-metal")]
    rows = [("nometal", "build", 2.5, 4.0, 600, cpu), ("build", "build", 5.6, 9.0, 1200, build)]
    for case, need, cap, maximum in (("s24", 5.6, 9.0, 600), ("s25-kinds", 5.6, 9.0, 900), ("s25-keys", 3.5, 6.0, 300), ("s33", 0.5, 1.5, 120), ("full", 12.0, 20.0, 2400)):
        rows.append((case, "gpu" if case == "full" else "cpu", need, cap, maximum, [sys.executable, "-B", "-O", str(Path(__file__).resolve()), "--leaf", case]))
    for case, need, cap, maximum in (("outer-produce", 2.0, 4.0, 600), ("outer-fresh", 1.5, 3.0, 600), ("scaled-produce", 2.0, 4.0, 600), ("scaled-fresh", 1.5, 3.0, 600), ("artifact", 1.0, 2.0, 240)):
        rows.append((case, "cpu", need, cap, maximum, [sys.executable, "-B", "-O", str(HERE / "run_compact_leaf366.py"), "--case", "audit" if case == "artifact" else case]))
    for mode in ("outer", "scaled"):
        rows.append(("replay-" + mode, "cpu", 1.0, 2.0, 600, [sys.executable, "-B", "-O", str(HERE / "run_compact_replay_leaf367.py"), "--mode", mode]))
    return rows


def verify(spec):
    for name, expected in spec["pins"].items():
        path = Path(name) if Path(name).is_absolute() else HERE / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected, "census fixed input changed: " + name)
    require(spec["commands"] == [list(row) for row in commands()], "census fixed commands changed")
    source = json.loads(SOURCE.read_text())
    require(len(source["files"]) == 341, "census exact source inventory")
    for name, expected in source["files"].items():
        path = HERE / source["source_root"] / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"], "census candidate source changed: " + name)
    require(sha(ROOT / "scripts/zk60_resource_guard.py") == GUARD_SHA and sha(HERE / "guard_gap_exec.py") == GAP_SHA, "census common guard/gap changed")


def prepare():
    require(not OUT.exists() and not SPEC.exists(), "new census validation paths exist")
    diagnostic = json.loads((HERE / "D78_CENSUS_FAILURE_DIAGNOSTIC_364.json").read_text())
    require(diagnostic["only_new_failure_is_S33"] is True and diagnostic["same_baseline_panic_locations"] is True, "correct every actual new failure before preparing correction")
    pins = {}

    def pin(path, expected=None):
        require(path.is_file() and not path.is_symlink(), "census regular pinned input")
        actual = sha(path)
        require(expected is None or expected == actual, "census expected input hash")
        name = str(path.relative_to(HERE) if path.is_relative_to(HERE) else path)
        require(name not in pins or pins[name] == actual, "census conflicting input hash")
        pins[name] = actual

    pin(SOURCE)
    for name in ("D78_COMPACT_S33_PREPARATION_364.json", "D78_CENSUS_FAILURE_DIAGNOSTIC_364.json", "D78_INDEPENDENT_INTEGRATION_REVIEW_361.json", "D78_COMPACT_S24_S25_PREPARATION_337.json", "D78_CENSUS_VALIDATION_PREPARATION_339.json", "D78_FULL_LIBRARY_190.json", "logs/d78-full-190.guard.json", "d78-build-190.spec.json", "d78-full-190.spec.json", "d78-nometal-190.spec.json", "D78_COMPACT_PUBLIC_RECIPE_PREPARATION_311.json", "D78_COMPACT_SCHEDULE_PREPARATION_312.json", "D78_BLAKE3_PRIMITIVE_183.json", "D78_NATIVE_ADMISSION_RECOVERY_346_SPEC.json", "D78_NATIVE_ADMISSION_IO_DIAGNOSTIC_348.json", "D78_INDEPENDENT_INTEGRATION_REVIEW_343.json"):
        path = HERE / name
        pin(path)
        for relative, expected in json.loads(path.read_text()).get("pins", {}).items():
            pin(Path(relative) if Path(relative).is_absolute() else HERE / relative, expected)
    baseline = json.loads((HERE / "D78_FULL_LIBRARY_190.json").read_text())
    pin(BASELINE_BINARY, baseline["binary_sha256"])
    pin(HERE / "d78-blake3-probe183/worker")
    pin(REFERENCE, baseline["reference_sha256"])
    pin(ROOT / "scripts/zk60_resource_guard.py", GUARD_SHA)
    pin(HERE / "guard_gap_exec.py", GAP_SHA)
    # Existing legacy loader fixtures are declared public synthetic by their
    # catalogs. Pin the current bytes in place;do not copy/emit model arrays.
    variants = set()
    for name in ("CATALOG.json", "DENSE_CATALOG.json"):
        path = FIXTURES / name
        pin(path)
        for row in json.loads(path.read_text()):
            require("synthetic" in row["scope"] and re.fullmatch(r"r13-[a-z0-9-]+", row["variant"]), "legacy fixture public scope")
            variants.add(row["variant"])
    require(variants == {"r13-low-1g", "r13-h24-4g", "r13-low-dense", "r13-h24-dense", "r13-h24-wide"}, "legacy fixture directory scope")
    fixture_files, fixture_bytes = [], 0
    for variant in sorted(variants):
        directory = FIXTURES / variant
        require(directory.is_dir() and not directory.is_symlink(), "legacy public fixture root")
        for path in sorted(directory.rglob("*")):
            require(not path.is_symlink(), "legacy fixture symlink")
            if path.is_file():
                require(len(fixture_files) < 1024 and path.stat().st_size <= 128 * 1024**2, "bounded public fixture dependency")
                pin(path)
                fixture_files.append(str(path))
                fixture_bytes += path.stat().st_size
    for path in sorted(FIXTURES.glob("DENSE_ORACLE*.json")):
        pin(path)
        fixture_files.append(str(path))
        fixture_bytes += path.stat().st_size
    require(fixture_files and fixture_bytes < 512 * 1024**2, "legacy fixture input bound")
    pending, visited = [Path(__file__).resolve(), HERE / "prepare_compact_s33_fix363.py", HERE / "run_compact_leaf366.py", HERE / "run_compact_replay_leaf367.py"], set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        pin(path)
        for node in ast.walk(ast.parse(path.read_text())):
            imports = [node.module] if isinstance(node, ast.ImportFrom) and node.module else [a.name for a in node.names] if isinstance(node, ast.Import) else []
            for name in imports:
                local = HERE / (name.split(".")[0] + ".py")
                if local.is_file():
                    pending.append(local)
    spec = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "status": "FIXED_CENSUS_FULL_REGRESSION_AND_SAME_BINARY_COMPACT_REPLAY_PREPARED_UNLAUNCHED",
            "source_manifest": SOURCE.name, "commands": [list(row) for row in commands()], "stages": [row[0] for row in commands()],
            "legacy_public_fixture_files": len(fixture_files), "legacy_public_fixture_bytes": fixture_bytes,
            "expected_added_tests": sorted(NEW_TESTS), "expected_added_ignored_tests": sorted(NEW_IGNORED),
            "scope": "Fourteen fixed guarded leaves after corrected346and297recoveryterminal success:CPU-only/no-defaultfeature tests check;Metal-enabled336full library build matching190features;exactS24H4,S25W2,S25W7,S33ASCIIpremise;fullnonignored suite;outerproducer/fresh;scaledproducer/fresh;publicartifact/model/schedule/table audit;two complete319independent replays. Every new363native test/proof uses the same copied binary. The two fresh verifiers are distinct native processes and source351does not circularly require its parent's future terminal:it requires all12completed predecessor guard records. Focused census preserves existing raw scanners/registryequalities/coincidencerules. Fullcase authenticates190binary/registry/exact3testdelta and same3baselinepanics,not a green suite. PublicsyntheticR13legacy fixtures pinned in place,never copied;not a claim about190historical fixture provenance beyond retained evidence. Build5.6/9GiB,CPUcheck2.5/4GiB,focused6-9GiB,fullgpuclass12/20GiB2400s(from190measured9.04GiB/799.4s);proof/fresh/artifact/replaycaps2-4GiB from329/332declarations. One Cargojob/Rayonthread except fullsuite8testthreads/Rayon2;common guard/locks/HOLD/10sgaps/328policy,offline/locked. Publicreceipts/captures only,no owners/witness/rawmatrix persistence. Old338/342preparations remain immutable/unlaunched;349uses corrected346prerequisite after actual303/332failure.340/341draft helpers are retained;366/367use the fresh349output paths. No native336proof/census/runtimeclaim until execution;P1privacy/externalmodel/trained8B/formal/production/freeze stay open.",
            "pins": pins}
    verify(spec)
    OUT.mkdir()
    write_new(SPEC, spec)
    print(json.dumps({"status": spec["status"], "pins": len(pins), "stages": spec["stages"], "public_fixture_files": len(fixture_files), "public_fixture_bytes": fixture_bytes, "host_requests": 0}))


def failures(text):
    if "\nfailures:\n" not in text:
        return []
    tail = text.rsplit("\nfailures:\n", 1)[1].split("\ntest result:", 1)[0]
    return sorted(line.strip() for line in tail.splitlines() if line.startswith("    "))


def panics(text):
    return dict(re.findall(r"thread '([^']+)'[^\n]* panicked at ([^\n]+):\n", text))


def test_names(text):
    return {line[:-6] for line in text.splitlines() if line.endswith(": test")}


def leaf(case):
    spec = json.loads(SPEC.read_text())
    verify(spec)
    binary = OUT / "hashline"
    require(binary.is_file() and not binary.is_symlink() and sha(binary) == json.loads((OUT / "binary.json").read_text())["sha256"], "census runtime binary pin")
    env = {**os.environ, "HL_GPU": "0", "HL_GPU_REQUIRED": "0", "HL_B2_EQ_SCALED": "1", "HL_R13_LOADER_FIXTURES": str(FIXTURES), "RAYON_NUM_THREADS": "2" if case == "full" else "1"}
    output = OUT / (case + ".native.log")
    if case != "full":
        with output.open("x") as stream:
            child = subprocess.run([str(binary), "--exact", TESTS[case], "--nocapture", "--test-threads=1"], stdout=stream, stderr=subprocess.STDOUT, env=env)
        text = output.read_text()
        require(child.returncode == 0 and "test result: ok. 1 passed; 0 failed; 0 ignored;" in text, "focused census native test failed: " + case)
        result = {"status": "ACTUAL_COMPACT_CENSUS_FOCUSED_TEST_PASS", "case": case, "test": TESTS[case], "native_exit": child.returncode}
    else:
        listed = subprocess.check_output([str(binary), "--list"], text=True, env=env)
        ignored = subprocess.check_output([str(binary), "--list", "--ignored"], text=True, env=env)
        old_listed = subprocess.check_output([str(BASELINE_BINARY), "--list"], text=True, env=env)
        old_ignored = subprocess.check_output([str(BASELINE_BINARY), "--list", "--ignored"], text=True, env=env)
        baseline = json.loads((HERE / "D78_FULL_LIBRARY_190.json").read_text())
        require(hashlib.sha256(old_listed.encode()).hexdigest() == baseline["registry_sha256"] and hashlib.sha256(old_ignored.encode()).hexdigest() == baseline["ignored_registry_sha256"], "baseline190test registry changed")
        all_tests, ignored_tests = test_names(listed), test_names(ignored)
        require(all_tests == test_names(old_listed) | NEW_TESTS and not test_names(old_listed) & NEW_TESTS, "full363registry must retain every old test and exactly306three additions")
        require(ignored_tests == test_names(old_ignored) | NEW_IGNORED and ignored_tests < all_tests, "full363ignored registry delta")
        for name in TESTS.values():
            require(name in all_tests - ignored_tests, "focused S24/S25test removed from ordinary full suite")
        for name, text in (("registry.txt", listed), ("ignored-registry.txt", ignored)):
            with (OUT / name).open("x") as stream:
                stream.write(text)
        with output.open("x") as stream:
            child = subprocess.run([str(binary), "--test-threads=8"], stdout=stream, stderr=subprocess.STDOUT, env=env)
        raw, reference = output.read_text(), REFERENCE.read_text()
        expected = failures(reference)
        actual = failures(raw)
        match = re.search(r"test result: (?:FAILED|ok)\. (\d+) passed; (\d+) failed; (\d+) ignored;", raw)
        counts = list(map(int, match.groups())) if match else None
        require(expected == baseline["expected_baseline_failures"] and len(expected) == 3, "baseline three failure identities")
        expected_counts = [len(all_tests) - len(ignored_tests) - 3, 3, len(ignored_tests)]
        locations, old_locations = panics(raw), panics(reference)
        same = all(name in locations and locations[name] == old_locations.get(name) == baseline["panic_locations"][name] for name in expected)
        require(child.returncode == 101 and actual == expected and same and counts == expected_counts, "full363library regression: " + json.dumps({"native_exit": child.returncode, "counts": counts, "expected_counts": expected_counts, "actual_failures": actual, "same_panic_locations": same}))
        result = {"status": "FULL_COMPACT_CENSUS_LIBRARY_NO_NEW_FAILURES", "native_exit": child.returncode, "suite_green": False,
                  "counts": counts, "registry_total": len(all_tests), "registry_ignored": len(ignored_tests), "expected_baseline_failures": expected,
                  "actual_failures": actual, "same_panic_locations": same, "new_failures": [], "panic_locations": {name: locations[name] for name in expected},
                  "test_threads": 8, "RAYON_NUM_THREADS": 2, "scope": "Complete Metal-enabled native nonignored library regression,including focused S24/S25. Same3baselinepanics retained;not a green suite,privacy/freeze acceptance or benchmark."}
    result.update(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), pins={**spec["pins"], str(binary.relative_to(HERE)): sha(binary), str(output.relative_to(HERE)): sha(output)})
    if case == "full":
        for name in ("registry.txt", "ignored-registry.txt"):
            result["pins"][str((OUT / name).relative_to(HERE))] = sha(OUT / name)
    write_new(OUT / (case + ".qualification.json"), result)
    print(json.dumps({key: value for key, value in result.items() if key != "pins"}), flush=True)


def run():
    for folder in ("d78-native-admission346",):
        attempts = sorted((HERE / folder).glob("attempt-*"))
        require(attempts and (attempts[-1] / "terminal.json").is_file() and json.loads((attempts[-1] / "terminal.json").read_text())["exit"] == 0, "corrected admission346must pass before census/proof follow-up")
    require(json.loads((HERE / "d78-native-private297/attempt-001/terminal.json").read_text())["exit"] == 0, "private descriptor recovery required")
    for failed in ("d78-validation-bundle347", "d78-census-validation349"):
        terminal = HERE / failed / "attempt-000/terminal.json"
        require(terminal.is_file() and json.loads(terminal.read_text())["exit"] == 1, "original failed pipeline must be terminal before correction")
    raw = SPEC.read_bytes()
    spec = json.loads(raw)
    verify(spec)
    require(shutil.disk_usage(HERE).free >= 8 * 1024**3, "census batch disk floor8GiB")
    require(not list(OUT.glob("attempt-*")), "census batch already launched;observe original handle")
    attempt = OUT / "attempt-000"
    attempt.mkdir()
    write_new(attempt / "launch.json", {"pid": os.getpid(), "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "spec_sha256": sha(SPEC)})
    env = {key: value for key, value in os.environ.items() if not key.startswith("HL_") and key not in ("CARGO_TARGET_DIR", "RUSTFLAGS", "PYTHONOPTIMIZE", "ZK60_GUARD_POLL_SECS")}
    env.update(HL_GPU="0", HL_GPU_REQUIRED="0", HL_B2_EQ_SCALED="1", HL_R13_LOADER_FIXTURES=str(FIXTURES), CARGO_BUILD_JOBS="1", RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    exit_code = 1
    try:
        for label, cls, need, cap, maximum, command in commands():
            verify(spec)
            require(SPEC.read_bytes() == raw, "census batch spec changed")
            result_path = attempt / (label + ".guard.json")
            guard = [sys.executable, str(ROOT / "scripts/zk60_resource_guard.py"), "run", "--class", cls, "--label", "sol-d78-census365-" + label,
                     "--need-gib", str(need), "--cap-gib", str(cap), "--wait-secs", "7200", "--max-secs", str(maximum), "--log", str(attempt / (label + ".log")),
                     "--done", str(attempt / (label + ".done")), "--result-json", str(result_path), "--", sys.executable, str(HERE / "guard_gap_exec.py"), *command]
            leaf_env, policy = guard_environment(env)
            write_new(attempt / (label + ".poll-policy.json"), policy)
            with (attempt / (label + ".guard.out")).open("x") as stream:
                child = subprocess.Popen(guard, cwd=HERE / "source-d78-363/hashline", env=leaf_env, stdout=stream, stderr=subprocess.STDOUT)
                write_new(attempt / (label + ".live.json"), {"guard_pid": child.pid, "stage": label})
                rc = child.wait()
            row = json.loads(result_path.read_text())
            require(rc == row["exit"] == row["child_rc"] == 0 and not row["guard_killed"] and not row.get("stragglers_killed"), "census guarded stage failed: " + label)
            if label == "build":
                artifacts = []
                for line in (attempt / "build.log").read_text().splitlines():
                    try:
                        item = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    if item.get("reason") == "compiler-artifact" and item.get("target", {}).get("name") == "hashline" and item.get("profile", {}).get("test") is True and item.get("executable"):
                        artifacts.append(Path(item["executable"]))
                require(len(artifacts) == 1 and artifacts[0].is_relative_to(OUT / "target-metal"), "census unique Metal-enabled native test artifact")
                with artifacts[0].open("rb") as src, (OUT / "hashline").open("xb") as dst:
                    shutil.copyfileobj(src, dst)
                (OUT / "hashline").chmod(0o755)
                write_new(OUT / "binary.json", {"sha256": sha(OUT / "hashline"), "source_sha256": sha(SOURCE), "guard_run_id": row["run_id"]})
            write_new(OUT / (label + ".guard.json"), row)
            print(json.dumps({"stage": label, "terminal": 0, "guard_run_id": row["run_id"]}), flush=True)
        reports = [json.loads((OUT / "replay" / (mode + ".qualification.json")).read_text()) for mode in ("outer", "scaled")]
        for report in reports:
            require(report["status"] == "EXACT_PUBLIC_COMPACT_TOKEN_SOURCE_WIRE_FS_M_PCS_REPLAY_PASS", "same-snapshot compact replay status")
        for key in ("fixture_model_binding", "source_derived_schedule_digest", "source_numeric_counter", "projected_claims", "source_block_private_descriptors", "source_token_private_descriptors"):
            require(reports[0][key] == reports[1][key], "same-snapshot compact two-mode metadata differs: " + key)
        exit_code = 0
    finally:
        write_new(attempt / "terminal.json", {"exit": exit_code, "utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"status": "CENSUS_FULL_REGRESSION_AND_SAME_BINARY_COMPACT_REPLAY_TERMINAL_PASS_BASELINE_THREE_RETAINED"}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--run", action="store_true")
    modes.add_argument("--leaf", choices=(*TESTS, "full"))
    args = parser.parse_args()
    prepare() if args.prepare else run() if args.run else leaf(args.leaf)
