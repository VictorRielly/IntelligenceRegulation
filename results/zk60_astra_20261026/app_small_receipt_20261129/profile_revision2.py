"""Profile one tagged W16B6B/2 request and replay the same receipt with a CPU-only build."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import REPO, require, sha
from candidate_spec import read_candidate
from compact_phase_results import results
from phase_benchmark import fixture_files
from qualify_trained import run_guard
from replay_revision2 import SPEC
from run_trained import full_source_hash
from trained_receipt import inspect_receipt

TAG = "w16b6b-dev-v2"
COMMIT = "e77e6cf4eeb479b6fc3f3631fab609e11239aa47"
NATIVE = Path("ops/zkp-mvp/gpu-metal")
CRATES = ("hashline", "zkp-core", "wide", "multiproof", "private-block-kernel", "private-block-kernel-shaped")
PATCH = HERE / "revision2_phase_clocks.patch"
ROLES = ("prover", "guest")


def write(path, value):
    with path.open("x") as file:
        json.dump(value, file, indent=2)
        file.write("\n")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=REPO)


def native(root, role):
    return root / (role + "-source") / NATIVE


def binary(root, role):
    return root / (role + "-target") / "release/examples/zk60_classify"


def qualified_fixture(fixture):
    ids, planes = fixture_files(fixture)
    original = json.loads(git("show", f"{COMMIT}:{HERE.relative_to(REPO)}/REVISION2_TRAINED_RESULT.json"))
    expected = original["qualification_inputs_and_crosschecks"]
    names = [f"x_{side}_L{k:02}.bin" for k in range(26) for side in ("in", "out")]
    hashes = {name: sha(planes / name) for name in names}
    inventory = hashlib.sha256(json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    selected = dict(input_token_sequence_sha256=sha(ids), activation_file_inventory_sha256=inventory,
                    activated_planes_compared_to_original=len(hashes))
    require(all(expected[key] == value for key,value in selected.items()), "same 52 token IDs and activation planes as the tagged qualification")
    return selected


def prepare(root):
    require(git("rev-parse", TAG + "^{commit}").decode().strip() == COMMIT, "exact tagged revision")
    gate = json.loads(git("show", f"{COMMIT}:{HERE.relative_to(REPO)}/REVISION2_INTEGRATION_GATE.json"))
    archive = git("archive", COMMIT, "--", *(NATIVE / crate for crate in CRATES))
    hashes = {}
    for role in ROLES:
        dest = root / (role + "-source")
        dest.mkdir(mode=0o700)
        with tarfile.open(fileobj=io.BytesIO(archive)) as bundle:
            bundle.extractall(dest, filter="data")
        src = native(root, role)
        digest = full_source_hash(src / "hashline", role == "prover")
        require(digest == gate["qualified_sources_sha256"], "matching six-crate inventory")
        paths = [p for crate in CRATES for p in (src / crate).rglob("*") if p.is_file()]
        require(len(paths) == gate["native_file_count"], "complete tagged source set")
        before = {p.relative_to(src).as_posix(): sha(p) for p in paths}
        subprocess.run(["git", "apply", "--check", PATCH], cwd=src, check=True)
        subprocess.run(["git", "apply", PATCH], cwd=src, check=True)
        subprocess.run(["git", "apply", "--reverse", "--check", PATCH], cwd=src, check=True)
        changed = {name: sha(src / name) for name, digest_before in before.items() if sha(src / name) != digest_before}
        require(changed and all(name.endswith(".rs") for name in changed), "Rust-only timer patch")
        if hashes:
            require(changed == modifications, "same instrumentation in both independent assemblies")
        modifications = changed
        hashes[role] = full_source_hash(src / "hashline", role == "prover")
    require(len(set(hashes.values())) == 1, "identical timed crate sources")
    write(root / "source.json", dict(tag=TAG, commit=COMMIT, native_files=gate["native_file_count"],
          candidate_tree_sha256=gate["qualified_sources_sha256"], instrumented_tree_sha256=hashes["prover"],
          clock_patch_sha256=sha(PATCH), changed_rust_files=modifications))


def build(root):
    source = json.loads((root / "source.json").read_bytes())
    for role in ROLES:
        crate = native(root, role) / "hashline"
        require(full_source_hash(crate, role == "prover") == source["instrumented_tree_sha256"], "timed sources")
        run_guard(root, role + "-build", ["cargo", "build", "--release", "--locked", "--offline", "-j", "3",
                  "--manifest-path", crate / "Cargo.toml", "--target-dir", root / (role + "-target"),
                  "--example", "zk60_classify", *(["--features", "gpu-metal"] if role == "prover" else [])],
                  kind="build", need=8, cap=16, timeout=600)
    links = {}
    for role in ROLES:
        exe = binary(root, role)
        linked = "Metal.framework" in subprocess.check_output(["otool", "-L", exe], text=True)
        require(linked == (role == "prover"), "independent Metal and CPU-only builds")
        links[role] = dict(binary_sha256=sha(exe), linked_metal=linked)
    write(root / "binaries.json", links)


def run_phase(root, fixture, phase):
    proving = phase == "prove"
    role = "prover" if proving else "guest"
    exe = binary(root, role)
    links = json.loads((root / "binaries.json").read_bytes())
    require(sha(exe) == links[role]["binary_sha256"], "unchanged benchmark executable")
    request = root / "b6b-request"
    if proving:
        fixture_hashes = qualified_fixture(fixture)
        request.mkdir(mode=0o700)
        write(root / "fixture-hashes.json", fixture_hashes)
    else:
        prior = json.loads((root / "prove.guard.json").read_bytes())
        require(prior["exit"] == 0 and prior["guard_killed"] is None, "completed measured proof")
    run_guard(root, phase, [sys.executable, "-IB", HERE / "phase_benchmark.py", phase, "b6b-v2", request, exe, fixture],
              kind="gpu" if proving else "cpu", need=64 if proving else 12, cap=100 if proving else 22, timeout=900)


def summarize(root):
    request = root / "b6b-request"
    census, _ = inspect_receipt(request / "public/receipt", read_candidate(SPEC))
    path = root / "profile-census.json"
    if path.exists():
        require(json.loads(path.read_bytes()) == census, "consistent measured receipt census")
    else:
        write(path, census)
    data = results(root)
    data["fixture"] = json.loads((root / "fixture-hashes.json").read_bytes())
    binaries = json.loads((root / "binaries.json").read_bytes())
    for role in ROLES:
        require(binaries[role]["binary_sha256"] == data[role + "_sha256"] and
                binaries[role]["linked_metal"] == (role == "prover"), "measured executable and linkage")
    data["builds"] = binaries
    rows = [s.split("|") for s in (request / "prove.native.log").read_text().splitlines() if s.startswith("B6B-WIDE|")]
    require([int(r[1]) for r in rows] == list(range(28)), "one cumulative wide encoder sample per stage")
    wide_names = ("calls", "chunks", "rows", "words", "seconds", "fallbacks")
    def counters(row):
        return [float(value) if key == "seconds" else int(value) for key, value in zip(wide_names, row[2:], strict=True)]
    samples = [counters(r) for r in rows]
    require(all(all(y >= x for x,y in zip(a,b)) for a,b in zip(samples,samples[1:])), "monotonic wide counters")
    require(samples[-1][0] > 0, "tagged Metal wide encoder ran")
    data["prove"]["wide_metal"] = dict(zip(wide_names, samples[-1]))
    data["prove"]["wide_metal_per_stage"] = [
        dict(zip(wide_names, (y - x for x,y in zip(a,b,strict=True)), strict=True))
        for a,b in zip([[0] * len(wide_names), *samples[:-1]], samples, strict=True)]
    for phase in ("prove", "verify"):
        part = data[phase]
        log = request / (phase + ".native.log")
        stages = [line.split("|") for line in log.read_text().splitlines() if line.startswith("ASTRA-PHASE|stage|")]
        require([int(s[2]) for s in stages] == list(range(28)), "ordered stage wall-clock samples")
        part["stage_seconds"] = [float(s[3]) for s in stages]
        for name in ("direct_tower", "direct_tower_wire", "make_claims"):
            require(part["subphases"][name]["intervals"] == 26, "one " + name + " per block")
        split = sum(part[key] for key in ("endpoint_seconds","boundary_seconds","block_core_seconds","outside_stages_seconds"))
        require(abs(split - part["native_seconds"]) < 1e-6, "native wall split")
        part["raw_log_sha256"] = sha(log)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("prepare","build","prove","verify","summarize"))
    parser.add_argument("work", type=Path)
    parser.add_argument("--fixture", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    root = args.work.resolve(strict=True)
    require(root.is_dir() and not root.stat().st_mode & 0o077, "owner-only measurement directory")
    if args.command in ("prove","verify"):
        require(args.fixture is not None, "pinned fixture required")
        run_phase(root, args.fixture.resolve(strict=True), args.command)
    else:
        {"prepare":prepare, "build":build, "summarize":summarize}[args.command](root)
