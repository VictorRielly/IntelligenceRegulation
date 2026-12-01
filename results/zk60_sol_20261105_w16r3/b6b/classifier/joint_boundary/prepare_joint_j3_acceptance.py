"""Assemble the exact test-only J3 overlay without linking or running it."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from prepare_joint_tower import HERE, NATIVE_REL, generate_patch, inventory, record_hash, require

OWNER = "hashline/src/private_block/joint_boundary.rs"
TEST = "hashline/src/private_block/joint_boundary_acceptance.rs"
MODULE = "private_block::joint_boundary::acceptance::"
TESTS = {"acceptance": "joint_j3_honest_and_tampered", "joint": "joint_j3_measure_joint_prover",
         "sequential": "joint_j3_measure_sequential_prover"}
CONTROLS = ["changed-cell", "row-permutation", "wrong-site", "altered-mask", "altered-fold-message",
            "truncated-path", "bad-final-mask"]
LIMITS = {"pass_root_plus_payload_bytes": 650_000, "stop_root_plus_payload_bytes_above": 2_000_000,
          "stop_added_prover_ns_above": 1_000_000_000, "stop_added_process_rss_bytes_above": 2_000_000_000}


def prepare(work: Path, parent: Path) -> dict:
    before = inventory(parent)
    pin = json.loads((HERE / "JOINT_PROVER_APPROVED_INPUTS.json").read_bytes())
    require(record_hash(before) == pin["candidate_source_sha256"], "exact approved J parent")
    work.mkdir(mode=0o700)
    source = work / "native"
    shutil.copytree(parent, source)
    with (source / OWNER).open("ab") as target:
        target.write(b'\n#[cfg(test)]\n#[path = "joint_boundary_acceptance.rs"]\nmod acceptance;\n')
    shutil.copyfile(HERE / "joint_j3_acceptance.rs", source / TEST)
    after = inventory(source)
    changed = {f for f in before.keys() | after.keys() if before.get(f) != after.get(f)}
    require(changed == {OWNER, TEST}, "test-only overlay")
    patch = generate_patch(parent, source, changed)
    control = work / "apply-check"
    shutil.copytree(parent, control / NATIVE_REL)
    for args in (["--check"], [], ["--reverse"]):
        subprocess.run(["git", "apply", *args, "-"], input=patch, cwd=control, check=True)
        if not args:
            require(inventory(control / NATIVE_REL) == after, "forward apply gives exact fixture")
    require(inventory(control / NATIVE_REL) == before, "exact parent fully restored")
    note = {
        "scope": "Source preparation only. Three opt-in native tests. No runtime code changes or native proof invocation.",
        "parent_approved_source_sha256": record_hash(before),
        "fixture_source_sha256": record_hash(after),
        "incremental_fixture_patch_sha256": sha256(patch).hexdigest(),
        "changed_sources": {name: after[name] for name in sorted(changed)},
        "tests": {key: MODULE + test for key, test in TESTS.items()},
        "expected_refusals": CONTROLS,
        "limits": LIMITS,
        "fixture": {"planes": 27, "width": 524_288, "full_width_site_claims": 54},
        "comparator": "Same synthetic planes, full-width evaluation points and /2 shape. 27 real sequential commitments and openings with the exact /2 retained-column encoder, compared with one full-path J opening. Separate guarded processes. Synthetic plane generation, common data evaluations and NTT tables outside prover timing. Peak process RSS includes this common setup in both measurements.",
    }
    (work / "JOINT_J3_ACCEPTANCE.patch").write_bytes(patch)
    (work / "JOINT_J3_ACCEPTANCE_INPUTS.json").write_text(json.dumps(note, indent=2) + "\n")
    return note


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("approved_parent", type=Path)
    args = parser.parse_args()
    print(json.dumps(prepare(args.work.resolve(), args.approved_parent.resolve(strict=True)), indent=2))
