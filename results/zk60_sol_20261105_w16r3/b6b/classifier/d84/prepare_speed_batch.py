"""Assemble the additive D84 speed patch from a pinned Git native tree.

No timing tree is an input. BAT can be packaged only with its completed
native gate. All writes and patch reapplication happen in detached scratch.
"""

import argparse
from difflib import unified_diff
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

from prepare_batch_round import HERE, INTEGRATED_V1_BASE, apply_batch_round, edit, materialize
from prepare_seeded_gate import BAT_DIFF, ROUND_DIFF
from integrated_base import CRATES


ROOT = next(p for p in HERE.parents if (p / "ops/zkp-mvp").is_dir())
NATIVE = Path("ops/zkp-mvp/gpu-metal")
AGY = ROOT / "results/zk60_agy_b6b_speed_20261129"
HOOK_SHA = "c5653d7fe060622dad979367da88131026523b48dd39d85c4bff5999efd06405"
METAL_SHA = "d079564bd1c838ab512e6659355f4c90997cfff3498d118314fa94544ae5f5a4"
HOOK_PATHS = {
    "classifier/block_compact.rs": "hashline/src/private_block/block_compact.rs",
    "row_fold/native.rs": "wide/row_fold/native.rs",
    "row_fold/native/tower.rs": "wide/row_fold/native/tower.rs",
}
OLD_HOOK_ROOT = "results/zk60_sol_20261105_w16r3/b6b/"
METAL_FILE = "hashline/src/gpu/metal_wide.rs"
MODULE_FILE = "hashline/src/gpu/mod.rs"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def digest(raw):
    return sha256(raw).hexdigest()


def inventory(root):
    return {p.relative_to(root).as_posix(): digest(p.read_bytes()) for p in root.rglob("*") if p.is_file()}


def record_hash(records):
    return digest(json.dumps(records, sort_keys=True, separators=(",", ":")).encode())


def native_git_tree(commit):
    require(re.fullmatch(r"[a-f0-9]{40}", commit), "supply a full pinned integration commit")
    return subprocess.check_output(["git", "rev-parse", f"{commit}:{NATIVE}"], cwd=ROOT, text=True).strip()


def apply_metal(source):
    raw = (AGY / "sol_forward_rows_hook.patch").read_bytes()
    encoder = AGY / "metal_wide.rs"
    require(digest(raw) == HOOK_SHA and digest(encoder.read_bytes()) == METAL_SHA, "reviewed Metal hook and encoder pins")
    selected = {}
    for chunk in re.split(r"(?=^diff --git )", raw.decode(), flags=re.M):
        if not chunk:
            continue
        m = re.match(r"diff --git a/(\S+) b/(\S+)\n", chunk)
        require(m is not None and m[1] == m[2] and m[1].startswith(OLD_HOOK_ROOT), "known author-hook path")
        src = m[1].removeprefix(OLD_HOOK_ROOT)
        if src == "classifier/overlay.py":
            continue
        require(src in HOOK_PATHS and src not in selected, "only reviewed production hook paths")
        selected[src] = chunk.replace(f"a/{m[1]}", f"a/{HOOK_PATHS[src]}").replace(f"b/{m[1]}", f"b/{HOOK_PATHS[src]}")
    require(set(selected) == set(HOOK_PATHS), "all three native hook hunks must be present")
    patch = "".join(selected.values()).encode()
    subprocess.run(["git", "apply", "--check", "-"], input=patch, cwd=source, check=True)
    subprocess.run(["git", "apply", "-"], input=patch, cwd=source, check=True)
    require(not (source / METAL_FILE).exists(), "must add the reviewed module at a fresh path")
    shutil.copyfile(encoder, source / METAL_FILE)
    # The shared GPU selector can return true on CUDA. Only a build with
    # the actual Metal backend can request this optional Metal path.
    edit(source / METAL_FILE, [
        ('        Self::resolve(std::env::var("HL_B6B_WIDE_NTT").ok().as_deref(), crate::gpu::enabled())',
         '        let metal_enabled = cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda")))\n'
         '            && crate::gpu::enabled();\n'
         '        Self::resolve(std::env::var("HL_B6B_WIDE_NTT").ok().as_deref(), metal_enabled)'),
    ])
    edit(source / MODULE_FILE, [("#[cfg(feature = \"gpu-cuda\")]\nmod cuda;",
                                 "#[cfg(feature = \"gpu-cuda\")]\nmod cuda;\npub mod metal_wide;")])


def accepted_bat(gate, guard):
    raw = gate.read_bytes()
    evidence, outcome = json.loads(raw), json.loads(guard.read_bytes())
    require(outcome["exit"] == outcome["child_rc"] == 0 and outcome["label"] == "sol-d84-bat-native1", "successful native BAT gate")
    require(any(str(gate.parent) == a for a in outcome["cmd"]), "BAT guard owns the replay result")
    pi, replay = evidence["parity"], evidence["replays"]
    pre = json.loads((HERE / "BATCH_NEXT_PREFLIGHT.json").read_bytes())
    require(pi["comparison"] == pre["seeded_stage_inputs"]["previous_round_gate"]["comparison"]
            and sorted(r["workers"] for r in pi["candidate"].values()) == [1, 3, 8], "trained parity of all worker counts")
    require(replay["source"] == pre["unseeded_source"] and replay["frozen_compact"]["accepted"]
            and replay["frozen_legacy"]["verified"], "clean installed BAT guest and frozen receipts")
    return {"run_id": outcome["run_id"], "artifact_sha256": digest(raw),
            "bat_sources": {k: replay["source"]["changed_sources"][k] for k in BAT_DIFF}}


def generate_patch(before, after, changed):
    lines = []
    for name in sorted(changed):
        old, new = before / name, after / name
        a, b = f"a/{NATIVE}/{name}", f"b/{NATIVE}/{name}"
        lines.append(f"diff --git {a} {b}\n")
        if not old.exists():
            lines.append("new file mode 100644\n")
        old_lines = old.read_text().splitlines(keepends=True) if old.exists() else []
        new_lines = new.read_text().splitlines(keepends=True)
        require(all(line.endswith("\n") for line in [*old_lines[-1:], *new_lines[-1:]]), "source patch needs newline-terminated files")
        lines.extend(unified_diff(old_lines, new_lines, a if old.exists() else "/dev/null", b))
    return "".join(lines).encode()


def assemble(work, base_commit, bat=None):
    native_tree = native_git_tree(base_commit)
    require(native_tree == native_git_tree(INTEGRATED_V1_BASE), "current integration native tree must match the tag")
    work.mkdir(mode=0o700)
    before = materialize(work / "before", INTEGRATED_V1_BASE).parent
    source = work / "source"
    shutil.copytree(before, source)
    apply_batch_round(source / "zkp-core", source / "wide")
    apply_metal(source)
    if bat is not None:
        from prepare_batch_next import apply_batch_next
        apply_batch_next(source / "wide")
    old, new = inventory(before), inventory(source)
    require(set(old) <= set(new), "the native patch may not drop tracked files")
    changed = {k: v for k, v in new.items() if v != old.get(k)}
    allowed = ROUND_DIFF | set(HOOK_PATHS.values()) | {MODULE_FILE, METAL_FILE} | (BAT_DIFF if bat else set())
    require(set(changed) == allowed, "unexpected native patch inventory")
    if bat:
        require({k: changed[k] for k in BAT_DIFF} == bat["bat_sources"], "reproduce the native-gated BAT body")
    tests = {k: v for k, v in old.items() if k.startswith("hashline/tests/")}
    require({k: new[k] for k in tests} == tests, "retain the full tagged integration test suite")
    for name in changed.keys() - {METAL_FILE}:
        raw = (source / name).read_bytes()
        require(not any(m in raw for m in (b"B6B-TREE", b"B6B-TOWER", b"ASTRA-PHASE", b"D84-FIXTURE", b"B6B-WORKERS")),
                f"publication cannot pick up measurement or seeded fixture instrumentation: {name}")

    output = generate_patch(before, source, changed)
    apply_root = work / "reapply"
    (apply_root / NATIVE).parent.mkdir(parents=True)
    shutil.copytree(before, apply_root / NATIVE)
    subprocess.run(["git", "apply", "--check", "-"], input=output, cwd=apply_root, check=True)
    subprocess.run(["git", "apply", "-"], input=output, cwd=apply_root, check=True)
    require(inventory(apply_root / NATIVE) == new, "reapplied patch must reproduce the post-patch inventory")
    return output, {"scope": "Tagged native integration tree only, no benchmark overlays, seeded sources, or helpers",
                    "base_commit": base_commit, "base_native_git_tree": native_tree, "patch_sha256": digest(output),
                    "inventory_crates": list(CRATES), "native_file_count": len(new),
                    "changed_sources": {f"{NATIVE}/{k}": v for k, v in sorted(changed.items())},
                    "post_patch_native_sha256": record_hash(new), "base_native_sha256": record_hash(old),
                    "tagged_hashline_integration_files_retained": len(tests), "bat_gate": bat,
                    "metal_encoder_reviewed_base_sha256": METAL_SHA,
                    "metal_encoder_delta": "require the Metal build feature without CUDA before consulting the common runtime GPU switch"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("base_commit")
    parser.add_argument("--bat-gate", type=Path)
    parser.add_argument("--bat-guard", type=Path)
    args = parser.parse_args()
    require(bool(args.bat_gate) == bool(args.bat_guard), "provide both facts when packaging BAT")
    bat = accepted_bat(args.bat_gate, args.bat_guard) if args.bat_gate else None
    patch, manifest = assemble(args.work.resolve(), args.base_commit, bat)
    (args.work / "SPEED_D84_1_NATIVE.patch").write_bytes(patch)
    (args.work / "SPEED_D84_1_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest))
