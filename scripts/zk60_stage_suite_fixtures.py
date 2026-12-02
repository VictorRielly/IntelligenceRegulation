"""Stage the fixtures the hashline lib suite needs, so `cargo zk prover` can run it on a copy of the prover tree:
the recovered R13 loader inputs (128 files, inventory digest pinned) are copied into WORK, and the four pre-F12 toy
receipts (SHA-256 pinned) are copied from the repository's results/ into the matching folders of NATIVE_TREE.
Only repository paths and SHA-256 pins are used here; nothing is read from outside REPO.
Usage: python3 -I scripts/zk60_stage_suite_fixtures.py REPO NATIVE_TREE WORK
  NATIVE_TREE = <tree>/ops/zkp-mvp/gpu-metal (a copy of REPO's, so the checkout itself gains no untracked files).
Prints the loader-fixture folder to pass as HL_R13_LOADER_FIXTURES.
A problem is one line on stderr (exit 1): what is wrong and what to do."""
import hashlib
import json
import shutil
import sys
from pathlib import Path

repo, native, work = map(Path, sys.argv[1:4])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def need(path):
    if not path.exists():
        sys.exit(f"fixture missing: {path}; restore it with `git restore {path}` or use a full checkout")
    return path


def need_sha(path, want):
    got = sha(need(path))
    if got != want:
        sys.exit(f"SHA-256 mismatch for {path}: got {got}, expected {want}; restore it with `git restore {path}`")


installed = need(repo / "results/zk60_sol_20261031/r14-security-tier/loader-fixtures")
local = work / "loader-fixtures"
if local.exists():
    shutil.rmtree(local)
shutil.copytree(installed, local)
inventory = {p.relative_to(local).as_posix(): sha(p) for p in local.rglob("*") if p.is_file()}
digest = hashlib.sha256(json.dumps(inventory, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
if len(inventory) != 128 or digest != "c329d96a09d7104d3e17b5c94643e1040eb377c0dbd29f58e3364c1ffe209b5d":
    sys.exit(f"the loader fixtures in {installed} have {len(inventory)} files (expected 128) and inventory digest "
             f"{digest} (expected c329d96a...09b5d); restore the folder with `git restore {installed}`")

pins = {
    "zk60_attention_integration_20260919/block_public": "77186742500cbd6eea41d28868919fbad92b58e4ca83d2a9630dcdd2ed19fdf7",
    "zk60_private_block_evidence/owner_run1": "190064a8faa314213817f0ebae444a3067ef7a49dbd0f339fa09d83055d3f857",
    "zk60_rowfold_20260919/integration/native-block-0": "d97f1a36f749d926d5c48dea473e0fbc5ae7249bf63b3184945d38d2b2a398d5",
    "zk60_rowfold_20260919/integration/native-block-1": "d786b24b2f7270e2cc778850c65eeb7382f9a40d5f7e060103b64223fa35f2d7",
}
for name, want in pins.items():
    a, d = repo / "results" / name, native / "results" / name
    need_sha(a / "block_receipt.bin", want)
    need_sha(d / "block_expected.bin", sha(need(a / "block_expected.bin")))
    shutil.copyfile(a / "block_receipt.bin", d / "block_receipt.bin")
print(local)
