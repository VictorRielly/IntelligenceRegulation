"""Stage the unregistered single-oracle J draft on the exact composed /2 base."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "d84"))
from prepare_speed_batch import generate_patch
from rehearse_revision2_speed import NATIVE_REL, composed, extract_reviewed_speed, inventory, record_hash, require

V2_SOURCE = "a06a78b80890cb0f90a0fe665216bbd58df6f1bf8ee15d20ff860b89d49830a4"
ROW = "wide/row_fold.rs"
NATIVE = "wide/row_fold/native.rs"
TOWER = "wide/row_fold/native/tower.rs"
BAT = "wide/row_fold/native/bat.rs"
JOINT = "wide/row_fold/native/tower/joint.rs"
MOD = "hashline/src/private_block.rs"
SITES = "hashline/src/private_block/joint_boundary.rs"


def once(raw, anchor, new):
    require(raw.count(anchor) == 1, "unique exact edit anchor: " + anchor[:90])
    return raw.replace(anchor, new)


def edit(path, edits):
    raw = path.read_text()
    for anchor, new in edits:
        raw = once(raw, anchor, new)
    path.write_text(raw)


def row_fold(path):
    raw = path.read_text()
    raw = once(raw, "pub struct Batch<'a> {\n    union: RowUnion,", "pub struct Batch<'a> {\n    union: Option<RowUnion>,")
    raw = once(raw, '''        audit_claims(union.h, h, true)?;
        let extent = union
            .rows
            .checked_next_power_of_two()''', '''        audit_claims(union.h, h, true)?;
        Self::from_weighted(Some(union), union.rows, union.a.width_log,
                            &[(union.a, 0, a), (union.h, union.a.rows, h)], allow_zero)
    }

    #[cfg(feature = "native")]
    fn single(shape: Layout, sites: &[Published<'a>], allow_zero: bool) -> Result<Self, FoldError> {
        if sites.is_empty() { return Err(FoldError::ClaimSchedule); }
        audit_claims(shape, sites, false)?;
        Self::from_weighted(None, shape.rows, shape.width_log, &[(shape, 0, sites)], allow_zero)
    }

    fn from_weighted(union: Option<RowUnion>, rows: usize, width_log: u32,
                     groups: &[(Layout, usize, &[Published<'a>])], allow_zero: bool) -> Result<Self, FoldError> {
        let extent = rows
            .checked_next_power_of_two()''')
    raw = once(raw, "        let width = 1usize << union.a.width_log;", "        let width = 1usize << width_log;")
    raw = once(raw, "        for (shape, base, claims) in [(union.a, 0, a), (union.h, union.a.rows, h)] {",
               "        for &(shape, base, claims) in groups {")
    raw = once(raw, "        if (a.len(), h.len(), pending.point.len()) != (self.union.a.rows, self.union.h.rows, self.k)",
               "        let union = self.union.ok_or(FoldError::Geometry)?;\n        if (a.len(), h.len(), pending.point.len()) != (union.a.rows, union.h.rows, self.k)")
    raw = once(raw, '''    let mut shape = [0u8; 40];
    for (slot, count) in shape.chunks_exact_mut(8).zip([
        batch.union.a.rows,
        batch.union.h.rows,''', '''    let union = batch.union.ok_or(FoldError::Geometry)?;
    let mut shape = [0u8; 40];
    for (slot, count) in shape.chunks_exact_mut(8).zip([
        union.a.rows,
        union.h.rows,''')
    raw = once(raw, "    let (a, h) = (batch.union.a, batch.union.h);", "    let union = batch.union.ok_or(FoldError::Geometry)?;\n    let (a, h) = (union.a, union.h);")
    raw = once(raw, '''    let (epsilon, mut target) = start(batch, policy, roots, sum, tr)?;
    let mut proof = FoldProof {
        mask_sum: sum,
        rounds: Vec::with_capacity(batch.k),
    };
    let mut point = Vec::with_capacity(batch.k);
    let source_m = |r, c| source_word(source.a_message, source.h_message, a, r, c, batch.width);
    let source_p = |r, c| source_word(source.a_pads, source.h_pads, a, r, c, pad);
''', '''    let (epsilon, target) = start(batch, policy, roots, sum, tr)?;
    let source_m = |r, c| source_word(source.a_message, source.h_message, a, r, c, batch.width);
    let source_p = |r, c| source_word(source.a_pads, source.h_pads, a, r, c, pad);
    prove_prebound(batch, pad, &u, sum, epsilon, target, tr, source_m, source_p)
}

fn prove_prebound(
    batch: &Batch<'_>, pad: usize, u: &Mask<'_>, sum: Fp2, epsilon: Fp2,
    mut target: Fp2, tr: &mut impl Channel, source_m: impl Fn(usize, usize) -> Fp2 + Sync + Copy,
    source_p: impl Fn(usize, usize) -> Fp2 + Copy,
) -> Result<(FoldProof, Pending, FoldedSource), FoldError> {
    let mut proof = FoldProof {
        mask_sum: sum,
        rounds: Vec::with_capacity(batch.k),
    };
    let mut point = Vec::with_capacity(batch.k);
''')
    raw = once(raw, '''    let (epsilon, mut target) = start(batch, policy, roots, proof.mask_sum, tr)?;
    let mut point = Vec::with_capacity(batch.k);''', '''    let (epsilon, target) = start(batch, policy, roots, proof.mask_sum, tr)?;
    replay_prebound(batch, proof, epsilon, target, tr)
}

fn replay_prebound(batch: &Batch<'_>, proof: &FoldProof, epsilon: Fp2, mut target: Fp2,
                   tr: &mut impl Channel) -> Result<Pending, FoldError> {
    if proof.rounds.len() != batch.k { return Err(FoldError::Geometry); }
    let mut point = Vec::with_capacity(batch.k);''')
    path.write_text(raw)


def bat_switch(path):
    raw = path.read_text()
    anchor = "    pub fn batch_next(&self, ntt: &NttTables) -> Result<SwitchBatch, Error> {\n"
    require(raw.count(anchor) == 1, "one shared first-switch BAT")
    prefix, tail = raw.split(anchor)
    end = "    }\n}\n"
    require(tail.endswith(end), "first BAT wrapper ends the file")
    body = tail.removeprefix("        let g = self.geometry;\n        let mut tr = self.transcript();\n").removesuffix(end).splitlines()
    body = "\n".join(line[4:] for line in body) + "\n"
    for orig, new in (("b\"b6b-w2-bat-weights\"", "label"), ("self.scalar_target()", "scalar.target"),
                      ("&self.generators", "generators"), ("self.batch", "batch"),
                      ("self.scalar", "scalar"), ("g.mask_words", "mask_words"),
                      ("g.a", "source"), ("g.w2", "next")):
        require(orig in body, "pinned paired BAT body: " + orig)
        body = body.replace(orig, new)
    raw = prefix + anchor + '''        let g = self.geometry;
        batch_from_source(g.a, g.mask_words, g.w2, self.batch, &self.scalar, &self.generators,
                          self.transcript(), b"b6b-w2-bat-weights", ntt)
    }
}

pub(super) fn batch_from_source(
    source: Shape, mask_words: usize, next: Shape, batch: &super::Batch<'_>,
    scalar: &super::Pending, generators: &[GeneratorTarget], mut tr: Transcript,
    label: &[u8], ntt: &NttTables,
) -> Result<SwitchBatch, Error> {
''' + body + "}\n"
    path.write_text(raw)


def prepare(work, commit):
    os.umask(0o077)
    work.mkdir(mode=0o700)
    source = work / "source"
    with TemporaryDirectory(prefix="joint-tower-base-", dir=work) as scratch:
        tmp = Path(scratch)
        speed, pin = extract_reviewed_speed(tmp, commit)
        before = work / "baseline-v2"
        composed(before, speed, pin)
    old = inventory(before)
    require(record_hash(old) == V2_SOURCE, "pinned, uninstrumented detached /2 tree")
    shutil.copytree(before, source)
    row_fold(source / ROW)
    bat_switch(source / BAT)
    edit(source / NATIVE, [
        ("pub use tower::{\n", "pub use tower::joint::{JointProof, JointSource, JointTower, JointWireShapes};\npub use tower::{\n"),
        ("    H,\n    W2,", "    H,\n    Joint,\n    W2,"),
        ('            Self::H => "source-h",', '            Self::H => "source-h",\n            Self::Joint => "source-joint-classifier-boundary",'),
        ("            Role::H => self.rows.checked_add(2),", "            Role::H | Role::Joint => self.rows.checked_add(2),"),
        ("        Self::from_layouts(batch.union, source, source_log, next_width, next, next_log)",
         "        Self::from_layouts(batch.union.ok_or(Error::Geometry)?, source, source_log, next_width, next, next_log)"),
        ("        if self.a.rows != batch.union.a.rows\n            || self.h.rows != batch.union.h.rows",
         "        let union = batch.union.ok_or(Error::Geometry)?;\n        if self.a.rows != union.a.rows\n            || self.h.rows != union.h.rows"),
        ("    let mask: Vec<_> = (0..if shape.role == Role::H {",
         "    let mask: Vec<_> = (0..if matches!(shape.role, Role::H | Role::Joint) {"),
    ])
    raw = (source / TOWER).read_text()
    (source / TOWER).write_text(once(raw, "#[derive(Clone, Copy)]\npub struct Code {", "pub(super) mod joint;\n\n#[derive(Clone, Copy)]\npub struct Code {"))
    (source / JOINT).parent.mkdir()
    shutil.copyfile(HERE / "joint_tower.rs", source / JOINT)
    edit(source / MOD, [("mod boundary;\n", "mod boundary;\n#[allow(dead_code)] // Source draft; deliberately no profile dispatch.\nmod joint_boundary;\n")])
    shutil.copyfile(HERE / "joint_sites.rs", source / SITES)
    new = inventory(source)
    changed = {p for p in old.keys() | new.keys() if new.get(p) != old.get(p)}
    require(changed == {ROW, NATIVE, TOWER, BAT, JOINT, MOD, SITES}, "only the reviewed draft's source paths")
    patch = generate_patch(before, source, changed)
    replica = work / "patch-check"
    dest = replica / NATIVE_REL
    dest.parent.mkdir(parents=True)
    shutil.copytree(before, dest)
    subprocess.run(["git", "apply", "--check", "-"], cwd=replica, input=patch, check=True)
    subprocess.run(["git", "apply", "-"], cwd=replica, input=patch, check=True)
    require(inventory(dest) == new, "reapplication reproduces the entire staged draft")
    for name in sorted(changed):
        subprocess.run(["rustfmt", "--emit", "stdout", "--edition", "2021", "--config", "skip_children=true", source / name],
                       check=True, stdout=subprocess.DEVNULL)
    record = {"scope": "Source-only unregistered draft. No native proof, wire or classifier integration.",
              "integrated_speed_commit": commit, "base_v2_inventory_sha256": record_hash(old),
              "draft_inventory_sha256": record_hash(new), "draft_patch_sha256": sha256(patch).hexdigest(),
              "changed_sources": {p: new[p] for p in sorted(changed)}}
    (work / "JOINT_TOWER_DRAFT.patch").write_bytes(patch)
    (work / "JOINT_TOWER_DRAFT_INPUTS.json").write_text(json.dumps(record, indent=2) + "\n")
    return record


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("integrated_speed_commit")
    ns = p.parse_args()
    print(json.dumps(prepare(ns.work.resolve(), ns.integrated_speed_commit), indent=2))
