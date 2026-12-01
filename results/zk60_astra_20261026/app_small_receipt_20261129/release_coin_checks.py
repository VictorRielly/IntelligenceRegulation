"""Record the separation between fixed-randomness test fixtures and release classifiers."""

import subprocess
import sys

from boundary_run import REPO, require
from check_integration import NATIVE, git
from check_speed_batch2 import manifests

JOINT = REPO / "results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary"
sys.path.insert(0, str(JOINT))
from run_joint_fixed_caller import check_release_binary
from stage_joint_fixed_caller import SEED_FIXTURE_MARKERS, require_no_seed_fixture
from prepare_joint_release import CRATES, inventory, record_hash


def patched_source_evidence(native, expected):
    # J stages the whole native subtree, including the tracked results beside the crates.
    files = inventory(native)
    crates = {name: digest for name, digest in files.items() if name.split("/", 1)[0] in CRATES}
    require(record_hash(crates) == expected, "exact six-crate J release source before build")
    for name in files:
        require_no_seed_fixture(name, (native / name).read_bytes())
    return dict(native_sha256=expected, crate_files=len(crates), all_native_files_scanned=len(files), marker_matches=0)


def release_evidence(root, commit, builds):
    require(git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit, "exact release base")
    paths = git("ls-tree", "-r", "--name-only", "-z", commit, "--", NATIVE).split(b"\0")[:-1]
    require(paths and all(p.startswith(str(NATIVE).encode() + b"/") for p in paths), "tracked native sources")
    markers = [marker.decode("ascii") for marker in SEED_FIXTURE_MARKERS]
    require("test_seeded_for_parity" in markers and "d84_fixed_caller_seeded" in markers, "both test coin constructors")
    options = [word for marker in markers for word in ("-e", marker)]
    found = subprocess.run(["git", "grep", "-a", "-l", "-F", *options, commit, "--", NATIVE],
                           cwd=REPO, capture_output=True)
    require(found.returncode == 1 and not found.stdout and not found.stderr, "test markers absent from tracked native tree")
    binaries = {}
    for role, manifest in manifests(root).items():
        exe = manifest.parent / "target/release/examples/zk60_classify"
        row = check_release_binary(exe)
        require(row["sha256"] == builds[role], "test marker scan on the same release executable")
        binaries[role] = row
    require(set(builds) == set(binaries) == {"metal", "cpu"} and builds["metal"] != builds["cpu"], "two distinct release builds")
    return dict(base_commit=commit, native_git_tree=git("rev-parse", f"{commit}:{NATIVE}").decode().strip(),
                tracked_native_files_scanned=len(paths), markers=markers, tracked_source_matches=0,
                binary_scan_methods=["raw executable bytes", "nm -a"], binaries=binaries)
