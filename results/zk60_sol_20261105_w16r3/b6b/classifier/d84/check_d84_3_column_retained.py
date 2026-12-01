#!/usr/bin/env python3
"""Check retained independent Batch 3 CPU column gate evidence without launching a native fixture."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
NATIVE = Path("ops/zkp-mvp/gpu-metal")
PCS = "zkp-core/src/pcs.rs"
REFERENCE = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129/D84_BATCH2_INTEGRATION_GATE.json"
BASE = "d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8"
CANDIDATE = "944936f35d0db17d9fc10c8076f6634642a54b82"
GOLD_SHA = "6c33ab51de86dc116ed01b2031c4eb3ba6a72846f2865b813329d2e047758a58"
PATCH_SHA = "b28998242f89d48d116e56444dfcbb5419c98f1f5cc2cfa7a43bc00065b5ede0"
FIXTURE = dict(input_token_sequence_sha256="cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136",
               activation_file_inventory_sha256="8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c",
               activated_planes_compared_to_original=52)
CASES = {"reference-1": ("reference", 1), "column-1": ("column", 1),
         "column-3": ("column", 3), "column-8": ("column", 8)}
BUILDS = {"reference-build": "reference", "column-build": "column"}
STOP = b"D84 fixture completed the first block without writing a receipt"
FRAME = re.compile(rb"^D84-FIXTURE-FRAME\|(\d+)\|([0-9a-f]{64})$", re.M)
STATE = re.compile(rb"^D84-FIXTURE-TRANSCRIPT\|([0-9a-f]{64})\|(\d+)$", re.M)


def digest(path):
    assert path.is_file() and not path.is_symlink(), path
    with path.open("rb") as f:
        return sha256(f.read()).hexdigest()


def read(path):
    assert path.is_file() and not path.is_symlink(), path
    return json.loads(path.read_bytes())


def inventory(root):
    files = list(root.rglob("*"))
    assert not any(p.is_symlink() for p in files)
    return {x.relative_to(root).as_posix(): digest(x) for x in files if x.is_file()}


def revision_pcs(revision):
    return sha256(subprocess.check_output(["git", "show", f"{revision}:{NATIVE / PCS}"], cwd=ROOT)).hexdigest()


def verify(work, require_terminal):
    pin_path = work / "D84_3_COLUMN_GATE_INPUTS.json"
    pin = read(pin_path)
    assert pin["actual_batch2_merge"] == BASE and pin["workers"] == {"reference": [1], "column": [1, 3, 8]}
    assert digest(REFERENCE) == pin["batch2_gate_sha256"] == GOLD_SHA
    assert digest(HERE / "D84_4_COLUMN_WORKSPACE.patch") == pin["column_patch_sha256"] == PATCH_SHA
    gold = dict(read(REFERENCE)["all_26_trained_blocks"][0])
    assert gold.pop("index") == 1 and gold == pin["expected_first_block"]
    command = read(work / "commands.json")
    assert command["inputs_sha256"] == digest(pin_path) and command["fixture"] == FIXTURE
    schedule = {x[x.index("--label") + 1].removeprefix("d84-3-column-"): x[x.index("--") + 1:]
                for x in command["sequential_commands"]}
    assert len(command["sequential_commands"]) == 6 and set(schedule) == (set(CASES) | set(BUILDS))
    for name, (role, workers) in CASES.items():
        assert schedule[name][3:10] == ["case", str(work), "--role", role, "--workers", str(workers), "--fixture"]
    assert len({schedule[name][10] for name in CASES}) == 1
    trees = {role: inventory(work / role / NATIVE) for role in BUILDS.values()}
    old, new = trees["reference"], trees["column"]
    assert set(old) == set(new) and {x for x in old if old[x] != new[x]} == {PCS}
    assert old[PCS] == revision_pcs(BASE) and new[PCS] == revision_pcs(CANDIDATE)
    for role, tree in trees.items():
        hashed = sha256(json.dumps(tree, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        assert hashed == pin["seeded_source_sha256"][role]
    seen_guards = set()

    def guard(name, gid, cls):
        p = work / "guards" / (name + ".json")
        g = read(p)
        # Guard completion records retain the first eight argv words only.
        assert g["cmd"] == schedule[name][:8] and g["label"] == "d84-3-column-" + name
        assert g["run_id"] == gid and gid not in seen_guards and g["class"] == cls
        assert g["exit"] == g["child_rc"] == 0
        assert not any(g.get(k) for k in ("guard_killed", "refused", "guard_error", "hard_killed", "stragglers_killed"))
        seen_guards.add(gid)
        return dict(run_id=gid, guard_sha256=digest(p), wall_s=g["child_wall_seconds"], peak_rss_gib=g["peak_rss_gib"])

    builds = {}
    for name, role in BUILDS.items():
        p = work / (name + ".json")
        b = read(p)
        exe = work / f"{role}-target" / "release/examples/d84_first_block_fixture"
        assert b["role"] == role and b["native_source_sha256"] == pin["seeded_source_sha256"][role]
        assert digest(exe) == b["binary_sha256"] and b["metal_linked"] is False
        assert b"Metal.framework" not in subprocess.check_output(["otool", "-L", str(exe)])
        builds[role] = dict(binary_sha256=b["binary_sha256"], build_sha256=digest(p),
                            **guard(name, b["guard_id"], "build"))
    assert len({b["binary_sha256"] for b in builds.values()}) == 2

    cases = {}
    for name, (role, workers) in CASES.items():
        if not (work / "guards" / (name + ".json")).exists():
            continue
        folder = work / name
        stamp = folder / "case.json"
        item = read(stamp)
        assert read(work / "guards" / (name + ".log")) == item
        assert (item["role"], item["workers"]) == (role, workers) and item["fixture"] == FIXTURE
        for key in ("binary_sha256", "build_sha256"):
            assert item[key] == builds[role][key]
        p = folder / "fixture.log"
        raw = p.read_bytes()
        (size, frame), = FRAME.findall(raw)
        (state, draws), = STATE.findall(raw)
        decoded = dict(frame_bytes=int(size), frame_sha256=frame.decode(),
                       transcript_state=state.decode(), transcript_draws=int(draws))
        assert decoded == item["comparison"] == gold and digest(p) == item["log_sha256"]
        diag = folder / "diagnostics/refusals.log"
        assert STOP in raw or (diag.is_file() and not diag.is_symlink() and STOP in diag.read_bytes())
        assert not any(x.is_symlink() or x.is_file() for d in ("public", "owner") for x in (folder / d).rglob("*"))
        assert not any(x.suffix in {".bin", ".dec"} for x in folder.rglob("*"))
        cases[name] = dict(workers=workers, case_sha256=digest(stamp), log_sha256=item["log_sha256"],
                           **guard(name, item["guard_id"], "cpu"))
    assert not require_terminal or set(cases) == set(CASES)
    return dict(scope="Independent fixed-coin first-block CPU column parity only, not proof release or throughput.",
                batch2_merge=BASE, batch3_candidate=CANDIDATE, column_patch_sha256=PATCH_SHA,
                reference_report_sha256=GOLD_SHA, inputs_sha256=digest(pin_path),
                expected_first_block=gold, only_changed_fixture_source=PCS,
                reference_pcs_sha256=old[PCS], candidate_pcs_sha256=new[PCS],
                matching_without_publication=len(cases), builds=builds, cases=cases,
                awaiting=[x for x in CASES if x not in cases])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--require-terminal", action="store_true")
    args = p.parse_args()
    print(json.dumps(verify(args.work.resolve(strict=True), args.require_terminal), sort_keys=True, indent=2))
