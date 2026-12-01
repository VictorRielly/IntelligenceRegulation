"""Test source composition for /2 on top of an independently pinned D84 tree.

This is a detached rehearsal, not a declaration that the input passed the
exact-commit gate. It preserves the reviewed GPU hook at the two overlapping
call sites and refuses unreviewed three-way conflicts.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from prepare_batch_round import HERE, INTEGRATED_V1_BASE
from integrated_base import CRATES, NATIVE_REL, fixed_revision, git, materialize


BLOCK = "hashline/src/private_block/block_compact.rs"
TOWER = "wide/row_fold/native/tower.rs"
HUNK = re.compile(r"^<<<<<<< speed\n(.*?)^\|\|\|\|\|\|\| tag-v1\n(.*?)^=======\n(.*?)^>>>>>>> revision2\n", re.M | re.S)
REVIEWED_SPEED_MANIFEST_SHA256 = "9b4e12e4f0071ff925b493b7af4f160127c82ae48a755d1b1c5d8e2e9da56778"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def inventory(root):
    return {p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*") if p.is_file()}


def record_hash(records):
    raw = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return sha256(raw).hexdigest()


def extract_reviewed_speed(work, revision):
    """Validate the exact committed six-crate source before composing /2."""
    revision = fixed_revision(revision)
    require(git("rev-parse", "--verify", f"{revision}^{{commit}}").decode().strip() == revision,
            "the supplied speed base must itself be a Git commit")
    raw = (HERE / "SPEED_D84_1_MANIFEST.json").read_bytes()
    require(sha256(raw).hexdigest() == REVIEWED_SPEED_MANIFEST_SHA256, "reviewed D84 patch manifest")
    spec = json.loads(raw)
    base = fixed_revision(spec["base_commit"])
    require(git("rev-parse", f"{base}:{NATIVE_REL}").decode().strip() == spec["base_native_git_tree"],
            "the reviewed patch is anchored to the tagged native tree")
    git("merge-base", "--is-ancestor", base, revision)
    changed = set(git("diff", "--name-only", "-z", base, revision, "--", NATIVE_REL.as_posix()).decode().split("\0")) - {""}
    require(changed == set(spec["changed_sources"]), "the speed commit must have exactly the reviewed native changes")
    require(set(spec["inventory_crates"]) == set(CRATES), "all detached native crates must be pinned")

    archive = work / "speed.tar"
    with archive.open("xb") as out:
        git("archive", revision, "--", *[(NATIVE_REL / crate).as_posix() for crate in CRATES], stdout=out)
    with tarfile.open(archive) as packet:
        packet.extractall(work, filter="data")
    source = work / NATIVE_REL
    inv = inventory(source)
    for path, digest in spec["changed_sources"].items():
        require(inv.get(Path(path).relative_to(NATIVE_REL).as_posix()) == digest, f"committed speed pin: {path}")
    expected = spec["post_patch_native_sha256"]
    require(len(inv) == spec["native_file_count"] and record_hash(inv) == expected, "committed six-crate speed inventory")
    return source, expected


def combine(name, raw):
    matches = list(HUNK.finditer(raw))
    require(len(matches) == {BLOCK: 3, TOWER: 1}.get(name), f"unexpected overlap: {name}")
    for m in reversed(matches):
        speed, base, revision = m.groups()
        if name == BLOCK and "Layout as WideLayout, RowUnion" in revision:
            require("WideRowEncoder as B6bWideRowEncoder" in speed and speed.count("    RowUnion,") == 1,
                    "retain the runtime GPU adapter alongside the /2 layout")
            replacement = speed.replace("    RowUnion,", "    Layout as WideLayout, RowUnion,")
        elif name == BLOCK and speed.startswith("struct WideBridge("):
            require(base.startswith("pub(super) fn enabled(") and "fn revision2(" in revision,
                    "retain both profile selectors alongside the bridge")
            replacement = speed[:speed.index("pub(super) fn enabled(")] + revision
        elif name == BLOCK and "commit_h_owned_with(data," in speed:
            require("commit_h_owned(packed," in revision and "Ok(Self { data, masks, commitment })" in revision
                    and "Ok(Self { scratch, commitment })" in speed, "preserve separately packed data and slot masks")
            replacement = speed.replace("_owned_with(data,", "_owned_with(packed,").replace(
                "Ok(Self { scratch, commitment })", "Ok(Self { data, masks, commitment })")
        elif name == TOWER:
            lines = revision.splitlines(keepends=True)
            require(len(lines) == 3 and "try_clone_state(outer).ok_or(Error::CallerState)" in lines[0]
                    and "bind_with_zero_policy(&mut trial, a.root(), h.root(), self.allow_zero)" in lines[1]
                    and "prove_inner_with(" in speed, "retain caller-state protection and profile-owned zero-draw policy")
            replacement = speed[:speed.index("        let mut trial = ")] + "".join(lines[:2])
            replacement += next(line for line in speed.splitlines(keepends=True) if "self.prove_inner_with(" in line)
        else:
            raise ValueError(f"unknown D84 + /2 overlap in {name}")
        raw = raw[:m.start()] + replacement + raw[m.end():]
    require(not any(s in raw for s in ("<<<<<<< speed", "||||||| tag-v1", ">>>>>>> revision2")),
            "no conflict markers may enter the detached rehearsal")
    return raw, len(matches)


def composed(work, speed, expected_speed, revision_prepare=None):
    if revision_prepare is None:
        from prepare_revision2 import prepare_tagged as revision_prepare
    speed_hashes = inventory(speed)
    require(record_hash(speed_hashes) == expected_speed, "the complete six-crate input must match its speed pin")
    with TemporaryDirectory(prefix="d84-v2-reference-", dir=work.parent) as tmp:
        tmp = Path(tmp)
        tag = materialize(tmp / "tag", INTEGRATED_V1_BASE).parent
        rev = revision_prepare(tmp / "revision2").parent
        before, after = inventory(tag), inventory(rev)
        require(set(before) <= set(after), "the revision may not delete tagged sources")
        touched = {k for k in after if after[k] != before.get(k)}
        shutil.copytree(speed, work)
        manual = {}
        for name in sorted(touched):
            target = work / name
            if speed_hashes.get(name) == after[name]:
                continue
            if speed_hashes.get(name) == before.get(name):
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(rev / name, target)
                continue
            require(name in before and name in speed_hashes, f"unexpected add/delete overlap: {name}")
            output = subprocess.run(["git", "merge-file", "-p", "--diff3", "-L", "speed", "-L", "tag-v1",
                                     "-L", "revision2", speed / name, tag / name, rev / name],
                                    capture_output=True, text=True)
            source = output.stdout
            if output.returncode:
                source, manual[name] = combine(name, source)
                require(output.returncode == manual[name], f"unexpected three-way merge status: {name}")
            target.write_text(source)

    new = inventory(work)
    require({k for k in new if new[k] != speed_hashes.get(k)} <= touched, "no unrelated speed source changed")
    require(set(speed_hashes) <= set(new), "preserve the full native tree and all tests")
    require(new["hashline/src/gpu/metal_wide.rs"] == speed_hashes["hashline/src/gpu/metal_wide.rs"], "Metal module unchanged")
    for name in manual:
        subprocess.run(["rustfmt", "--emit", "stdout", "--edition", "2021", work / name],
                       check=True, stdout=subprocess.DEVNULL)
    for features in ([], ["--features", "gpu-metal"]):
        raw = subprocess.check_output(["cargo", "metadata", "--format-version", "1", "--offline", "--locked",
                                       "--filter-platform", "aarch64-apple-darwin", "--manifest-path",
                                       work / "hashline/Cargo.toml", *features])
        crates = [Path(p["manifest_path"]) for p in json.loads(raw)["packages"] if p["source"] is None]
        require(len(crates) == 6 and all(p.resolve().is_relative_to(work) for p in crates), "all crate links detached")
    return {"scope": "Source-only D84 + /2 rehearsal, not native qualification",
            "pinned_speed_inventory_sha256": expected_speed, "post_composition_inventory_sha256": record_hash(new),
            "rust_conflict_hunks_resolved": manual, "revision2_files_changed": sorted(touched),
            "offline_locked_metadata": ["cpu", "gpu-metal"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("speed_source", type=Path)
    parser.add_argument("speed_inventory_sha256")
    args = parser.parse_args()
    print(json.dumps(composed(args.destination.resolve(), args.speed_source.resolve(strict=True),
                              args.speed_inventory_sha256), indent=2))
