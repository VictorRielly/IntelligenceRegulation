"""Rehearse four Batch 3 parts or package them on the actual Batch 2 merge commit."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

from prepare_batch3_checked_owner import BASE, BASE_SHA, NATIVE_REL, inventory, record_hash, require
from prepare_speed_batch import generate_patch
from rehearse_revision2_speed import CRATES, git

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "ops/zkp-mvp").is_dir())
AGY = ROOT / "results/zk60_agy_b6b_speed_20261129"
ASTRA = ROOT / "results/zk60_astra_20261026/app_small_receipt_20261129"
GATE = "6c33ab51de86dc116ed01b2031c4eb3ba6a72846f2865b813329d2e047758a58"
COMPOSED = "ca51c5fce79168e0d9fd4c44cf1383e3c8e87c6ed9f798cf2e64d99931fc4b9e"
DENSE_METAL_SLOT = "6340431715095ac017ef6ab4c8c23b5393f817e195148088fe434725203f6a20"
DENSE_REHEARSAL = "432512e6c9f86313b8cf63d2c43fc692b325bc21fd43635e7340224040ac8ac5"
SIX_LANE_MEMORY_REFERENCE = dict(stream_sha256="e38f6cff8103fabee65c3fcae73e19ccf53a33200702cd4231b5bf9ab468df22",
                                 profile="compact /2", prover_lanes=6, peak_guard_rss_gib=131.09,
                                 peak_guard_vram_mib=7548, measure_same_matched_stream=True)
COMPONENTS = {
    "checked_owner": (HERE / "D84_3_CHECKED_OWNER.patch", "bd3dc6f765ea229e4274167b0dc8159cbdf0395e50262503efacd7490c1a0b34"),
    "structural_zero": (HERE / "D84_3_STRUCTURAL_FOLD.patch", "3c028a888c72c29be4f130cd76d4d514c33116e0b412a67f02e7f465ec13d04a"),
    "cpu_column_workspace": (HERE / "D84_4_COLUMN_WORKSPACE.patch", "b28998242f89d48d116e56444dfcbb5419c98f1f5cc2cfa7a43bc00065b5ede0"),
    "metal_batching": (AGY / "bat_metal_hook_on_d84_2.patch", "5e876d796ec307d7698e62f8ccb39e7e50ac5bf2eff65785f5d0dcaeec39edce"),
    "metal_first_fold": (AGY / "first_fold_metal_hook_on_d84_3_cpu.patch", "dad3c0c65fe45c7eeaebfadba60856dc0745e6cb016a9c51aec41a3a58cfb69e"),
}
# Inputs used for the original structural experiment remain independently
# reproducible, but never enter the current release assembly.
PEER_COMBINED = (AGY / "speed_d84_3_combined_on_d84_2.patch", "c6e4effa4fc32c39e1511e41e1b6db5a56428a445155c202f860205baf084007")
RELEASE_COMPONENTS = {
    "metal_batching":COMPONENTS["metal_batching"],
    "checked_owner":COMPONENTS["checked_owner"],
    "dense_adapter":(HERE/"D84_3_DENSE_ADAPTER.patch","ceff2d8837ae937b5b73ea664d48c70447d01f8d591a86c316fbca199c42ec75"),
    "metal_first_fold":(HERE/"D84_3_METAL_ON_DENSE_ADAPTER.patch","d491e5ea1a1478a6d933eea0f664b2ec4a1cc90f99e8d9a82af0bbc23f772fbe"),
    "metal_slot_gate":(AGY/"first_fold_slot_gate_on_d84_3.patch","022f3bbbfd36f69adce55034e0ec8b4149b8fd0e829a1001aad0fde937ca4a5a"),
    "cpu_column_workspace":COMPONENTS["cpu_column_workspace"],
}


def h(raw):
    return sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def change(root, raw, *, reverse=False):
    flags = ["--reverse"] if reverse else []
    for args in (["--check", *flags], flags):
        subprocess.run(["git", "apply", *args, "-"], input=raw, cwd=root, check=True)


def extract(commit, directory):
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and git("rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "specify a full exact Git commit")
    archive = git("archive", commit, "--", *((NATIVE_REL / crate).as_posix() for crate in CRATES))
    with tarfile.open(fileobj=BytesIO(archive)) as tar:
        tar.extractall(directory, filter="data")
    tree = directory / NATIVE_REL
    require(record_hash(inventory(tree)) == BASE_SHA, "merged six-crate bytes must match the qualified Batch 2 release")
    return tree


def product_base(merge, gate_path):
    gate_raw = gate_path.read_bytes()
    gate = json.loads(gate_raw)
    require(h(gate_raw) == GATE and gate["commit"] == BASE and gate["status"] == "passed" and
            gate["native_source_sha256"] == BASE_SHA, "authoritative passing Batch 2 exact gate")
    if merge is None:
        return BASE, None
    require(re.fullmatch(r"[0-9a-f]{40}", merge), "full approved Batch 2 merge commit")
    row = git("rev-list", "--parents", "-n", "1", merge).decode().split()
    require(len(row) >= 3 and row[0] == merge and merge != BASE, "only package on the actual Batch 2 merge")
    def ancestor(revision):
        return subprocess.run(["git","merge-base","--is-ancestor",BASE,revision],cwd=ROOT,check=False).returncode == 0
    require(not ancestor(row[1]) and any(ancestor(p) for p in row[2:]), "this merge introduced qualified Batch 2 on its first-parent line")
    return merge, row[1:]


def patch_raw(item):
    path, expected = item
    raw = path.read_bytes()
    require(h(raw) == expected, f"exact published {path.name}")
    return raw


def completed_metal_gate(log_path, guard_path):
    raw = log_path.read_bytes()
    guard = read(guard_path)
    require(guard["class"] == "gpu" and guard["exit"] == guard["child_rc"] == 0 and not guard["guard_killed"],
            "terminal successful shared GPU guard for the Metal first fold")
    require(any(f"BATCH 3 FIRST-FOLD METAL GATE (base={k})".encode() in raw for k in (
                BASE,"d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8")) and
            b"PATCH_APPLY_AND_REVERSE_OK" in raw and b"FIRST_FOLD_SELECTOR_MATRIX_PASS=216/216" in raw and
            raw.rstrip().endswith(b"ALL_BATCH3_FIRST_FOLD_GATES_PASSED"), "finished published Metal gate on the exact source")
    source = re.findall(rb"^BATCH3_TESTED_NATIVE_SHA256=([0-9a-f]{64})\s*$",raw,re.M)
    require(len(source)==1 and source[0].decode() in (DENSE_METAL_SLOT,COMPOSED),
            "Metal gate independently binds the dense-adapter source with its slot gate")
    native = raw.split(b"[3/5] ",1)[-1].split(b"[4/5] ",1)[0]
    require(b"[3/5] " in raw and b"[4/5] " in raw and
            re.search(rb"\bINSTALLED_V2_FIRST_FOLD [^\n]*parity=EXACT\s*$", native, re.M), "installed native exact timing control")
    for name in (b"first_fold_installed_v2_geometry_parity_and_timing", b"first_fold_edge_shapes_workers_and_refusals",
                 b"tower_combined_batch3_metal_equals_cpu_and_verifies_on_cpu"):
        require(re.search(rb"^test " + name + rb" \.\.\.", native, re.M), "native Metal tests actually ran")
    return dict(guard_id=guard["run_id"], finish_utc=guard["ts_end"], raw_log_sha256=h(raw),
                terminal_guard_sha256=h(guard_path.read_bytes()), tested_native_sha256=source[0].decode(),
                reviewed_metal_input_sha256=RELEASE_COMPONENTS["metal_first_fold"][1])


def prepare(work, merge, gate_path, *, release=False, metal=None):
    commit, parents = product_base(merge,gate_path)
    require(not release or bool(merge and metal), "release packaging waits for the successful Metal hardware record")
    os.umask(0o077)
    work.mkdir(mode=0o700)
    clean = extract(commit,work / "parent")
    base = inventory(clean)
    rehearsal_file=HERE/"D84_3_DENSE_COMPOSITION_REHEARSAL.json"
    require(h(rehearsal_file.read_bytes())==DENSE_REHEARSAL,"approved-order dense split and slot rehearsal")
    rehearsal=read(rehearsal_file)
    parts = {name:patch_raw(item) for name,item in RELEASE_COMPONENTS.items()}
    staged = work / "source"
    candidate = staged / NATIVE_REL
    shutil.copytree(clean,candidate)
    for name in ("metal_batching","checked_owner"):
        change(staged,parts[name])
    require(record_hash(inventory(candidate)) == rehearsal["adapter_parent_sha256"], "exact BAT and checked-owner parent")
    change(staged,parts["dense_adapter"])
    require(record_hash(inventory(candidate)) == rehearsal["adapter_source_sha256"], "original dense CPU arithmetic behind its adapter")
    change(staged,parts["metal_first_fold"])
    metal_inventory = inventory(candidate)
    require(record_hash(metal_inventory)==rehearsal["metal_source_sha256"],"exact Metal first fold on the dense CPU adapter")
    change(staged,parts["metal_slot_gate"])
    require(record_hash(inventory(candidate))==DENSE_METAL_SLOT==rehearsal["slot_source_before_column_sha256"],"exact reviewed Metal slot candidate")
    change(staged,parts["cpu_column_workspace"])
    after = inventory(candidate)
    require(record_hash(after) == COMPOSED==rehearsal["four_part_source_sha256"], "all four components exact")
    change(staged,parts["metal_slot_gate"],reverse=True)
    change(staged,parts["cpu_column_workspace"],reverse=True)
    require(inventory(candidate)==metal_inventory,"slot and column independently reversible")
    change(staged,parts["cpu_column_workspace"])
    change(staged,parts["metal_slot_gate"])
    require(inventory(candidate)==after,"slot gate and CPU stripe commute")
    changed = {k:after[k] for k in sorted(after) if after[k] != base.get(k)}
    require(changed==rehearsal["four_part_changed_sources"] and len(changed) == 11 and set(base) <= set(after) and
            base["wide/row_fold/round_kernel.rs"]==after["wide/row_fold/round_kernel.rs"], "additive eleven-path native delta, original CPU sparse kernel")
    protected = {k:v for k,v in base.items() if k.startswith("hashline/tests/")}
    require(len(protected) == 27 and all(after[k] == v for k,v in protected.items()) and
            before_digest_of_verifier_hash(clean) == before_digest_of_verifier_hash(candidate),
            "retain all 27 integration inputs and the shared PCS verifier hash")
    row = dict(scope="Source-only Batch 3 handoff for Claude" if release else "Source-only rehearsal, not a release package",
               base_commit=commit, base_git_tree=git("rev-parse",f"{commit}:{NATIVE_REL}").decode().strip(),
               qualified_batch2_commit=BASE, batch2_integration_sha256=GATE, actual_batch2_merge_parents=parents,
               base_native_sha256=BASE_SHA, post_patch_native_sha256=record_hash(after),
               four_components=["checked_owner","dense_round_fold_finish_adapter","cpu_column_workspace","metal_first_fold_batching_and_slot_gate"],
               exact_delta_inputs={n:{"file":RELEASE_COMPONENTS[n][0].name,"sha256":h(p)} for n,p in parts.items()},
               changed_sources={(NATIVE_REL/k).as_posix():v for k,v in changed.items()},
               preserved_integration_inputs=len(protected), component_and_peer_compositions_match=True,
               qualification_pending={"isolated_gates":["checked owner fixed seed","dense adapter fixed seed", "CPU stripe fixed seed",
                             "Metal first fold, batching and slot gate fixed seed with device policies"],
                             "exact_commit_frozen_no_metal_guest":["installed W16R2","small /1","small /2"],
                             "matched_six_lane_peak_memory":SIX_LANE_MEMORY_REFERENCE,
                             "slot_benchmark":rehearsal["slot_gate_benchmark"]},
               native_jobs_started=False)
    if release:
        patch = generate_patch(clean,candidate,changed)
        check = work / "strict-patch-check"
        shutil.copytree(clean,check / NATIVE_REL)
        change(check,patch)
        require(inventory(check / NATIVE_REL) == after, "release patch round-trip writes the exact result")
        change(check,patch,reverse=True)
        require(inventory(check / NATIVE_REL) == base, "release patch reverse restores actual Batch 2 merge")
        row["patch_sha256"] = h(patch)
        row["pre_packaging_metal_hardware_gate"] = metal
        (work / "SPEED_D84_3_NATIVE.patch").write_bytes(patch)
    name = "SPEED_D84_3_MANIFEST.json" if release else "SPEED_D84_3_ASSEMBLY_REHEARSAL.json"
    (work / name).write_text(json.dumps(row,indent=2)+"\n")
    return row


def before_digest_of_verifier_hash(tree):
    text = (tree / "zkp-core/src/pcs.rs").read_bytes()
    a = text.index(b"fn hash_column_keyed(")
    b = text.index(b"\n}",a) + 2
    return h(text[a:b])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path)
    selection = p.add_mutually_exclusive_group(required=True)
    selection.add_argument("--rehearse",action="store_true")
    selection.add_argument("--merge")
    p.add_argument("--rehearsal-on", help="optional actual merge for source-only preparation")
    p.add_argument("--batch2-gate",type=Path,default=ASTRA/"D84_BATCH2_INTEGRATION_GATE.json")
    p.add_argument("--metal-log",type=Path)
    p.add_argument("--metal-guard",type=Path)
    a = p.parse_args()
    if a.merge:
        require(not a.rehearsal_on and a.metal_log and a.metal_guard, "release packaging needs the completed Metal evidence")
    else:
        require(not (a.metal_log or a.metal_guard), "rehearsal does not claim the Metal hardware gate")
    metal = completed_metal_gate(a.metal_log,a.metal_guard) if a.merge else None
    print(json.dumps(prepare(a.work.resolve(),a.merge or a.rehearsal_on,a.batch2_gate.resolve(strict=True),
                             release=bool(a.merge),metal=metal),indent=2))
