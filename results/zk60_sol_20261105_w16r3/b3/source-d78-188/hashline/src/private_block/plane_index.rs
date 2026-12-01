//! **STAGE 15: THE PLANE INDEX TABLE — the one public layout fact a run
//! capture lacked.**
//!
//! The privacy gate of ruling M-8 read the two run bundles of stage 14 and
//! reported ONE missing field: for each committed plane of `A` and of `H`, its
//! id, its name, its domain and its row range, and, per slot, the ordered list
//! of planes whose evaluations that slot's terminal vector carries. Without it
//! the per-slot terminal identity stays OPEN at the rung, because
//! `zk60_native_terminal_polys.py` is a hand-port of the TOY's plane numbering
//! and does not generalise from `run.json["shape"]` alone.
//!
//! **EVERYTHING HERE IS PUBLIC.** A plane's NAME, DOMAIN, ROW RANGE and the
//! ORDER in which a slot pushes its private tables are functions of the
//! `Shape` — of the same public words the run statement already absorbs — and
//! of nothing else. **No plane CONTENT is here**: not a witness word, not a
//! pad, not a salt, not a mask coefficient. The table says where a plane lives
//! and what it is called; it says nothing whatever about what is in it.
//!
//! **IT IS AN INDEPENDENT STATEMENT, AND IT IS CHECKED.** The plane list, the
//! name table and the per-slot push order are written here from `layout.rs`'s
//! declarations and `argument.rs`'s slot definitions, and they are compared
//! against three things that are derived separately:
//!
//! * the domain of every plane, against `Ids::dom` / `HIds::dom` (which
//!   `Ids::new` has already matched against `Shape::a_plane_doms`);
//! * the per-slot A and H counts, against `Shape::claim_sites`;
//! * the ACTUAL sequence of private tables of every slot of every stage of a
//!   captured run, in `run_capture::slot` — a capture is refused if one
//!   differs.
//!
//! The row-range statement is a refusal too: the `A` planes must tile
//! `[0, a_data_rows)` with no gap and no overlap, and each `H` plane's `re`
//! and `im` halves must tile `[0, h_data_rows)` in that order.
//!
//! **It is a RECORDER's module.** Nothing here is reachable from the prover or
//! the verifier: it is `cfg(test)` like `run_capture.rs`, it takes a `&Layout`
//! and returns data, and no branch of the protocol can observe it.

use super::layout::*;
use super::shape::Shape;
use std::io::Write;

/// One entry of a slot's terminal push order: WHICH committed plane the
/// terminal at this position is an evaluation of.
///
/// `A` and `H` carry the plane's id AT THIS SHAPE (the index into
/// `a_planes` / `h_planes` of the table, which is `Ids`' / `HIds`' own
/// numbering). `In` and `Out` are the stage's two IO commitments — the
/// external endpoints in a single block, and at a stage of a run the external
/// endpoint or the internal boundary named by the opening's
/// `commitment_kind` — which are not `A` or `H` planes and have no id.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Ref {
    A(usize),
    H(usize),
    In,
    Out,
}

impl Ref {
    /// the role name the capture already uses for this commitment
    fn role(self) -> &'static str {
        match self {
            Ref::A(_) => "A",
            Ref::H(_) => "H",
            Ref::In => "Input",
            Ref::Out => "Output",
        }
    }
}

/// One committed `A` plane: `Fp`-valued, one contiguous run of rows.
pub(super) struct APlane {
    pub id: usize,
    pub name: String,
    pub dom: Dom,
    pub first_row: usize,
    pub rows: usize,
    /// the element offset `first_row * cols`, which is what a slot's
    /// `slices[].offset` is measured in
    pub offset: usize,
    /// the log of the plane's OWN domain (a slot may read it on a coarser
    /// cube, and the slot's own `log_size` says so)
    pub log_size: usize,
}

/// One committed `H` plane: `Fp2`-valued, hence TWO equal runs of rows, the
/// `re` half then the `im` half.
pub(super) struct HPlane {
    pub id: usize,
    pub name: String,
    pub dom: Dom,
    pub rows: usize,
    pub re_first_row: usize,
    pub im_first_row: usize,
    pub re_offset: usize,
    pub im_offset: usize,
    pub log_size: usize,
}

/// The whole table: the two plane lists and the 23 push orders.
pub(super) struct PlaneIndex {
    pub a: Vec<APlane>,
    pub h: Vec<HPlane>,
    pub slots: Vec<Vec<Ref>>,
    pub a_data_rows: usize,
    pub h_data_rows: usize,
    pub cols: usize,
}

// ---------------------------------------------------------------- the names

/// A run of consecutive planes with one base name: `(name, indexed, length,
/// domain)`. An INDEXED group is written `name0, name1, …` (its length moves
/// with the shape and the toy has no constant for the members past the
/// first); a singleton keeps its own constant's name.
type Seg = (&'static str, bool, usize, Dom);

/// **THE `A` PLANE NAMES, IN PLANE ORDER.** The constants of `layout.rs`
/// §"the A planes", grouped exactly as `Ids`' segment table groups them, with
/// the three shape-driven lengths (`limbs_norm`, `limbs_p`, `limbs_sigma_s`)
/// read from the shape. `build` refuses unless this list has the length and
/// the domain sequence `Ids` computed independently.
fn a_segments(sh: &Shape) -> Vec<Seg> {
    let (ln, ls, lp) = (sh.limbs_norm(), sh.limbs_sigma_s(), sh.limbs_p());
    let one = |name: &'static str, dom: Dom| -> Seg { (name, false, 1, dom) };
    vec![
        one("A_D", Dom::T),
        one("A_DSQ", Dom::T),
        one("A_DM", Dom::T),
        one("A_DSQM", Dom::T),
        one("A_MX", Dom::Ht),
        one("A_SUM", Dom::Ht),
        one("A_LIMB", Dom::L),
        one("A_LIMBM", Dom::L),
        one("A_X", Dom::D),
        one("A_XL0", Dom::D),
        one("A_XL1", Dom::D),
        one("A_Y", Dom::D),
        ("A_NR", true, ln, Dom::D),
        ("A_NS", true, ln, Dom::D),
        one("A_AO", Dom::D),
        one("A_AL0", Dom::D),
        one("A_AL1", Dom::D),
        one("A_RAL", Dom::D),
        one("A_X1", Dom::D),
        one("A_X1L0", Dom::D),
        one("A_X1L1", Dom::D),
        one("A_YM", Dom::D),
        ("A_MR", true, ln, Dom::D),
        ("A_MS", true, ln, Dom::D),
        one("A_Z16", Dom::D),
        one("A_X2", Dom::D),
        one("A_X2L0", Dom::D),
        one("A_X2L1", Dom::D),
        one("A_ZL0", Dom::D),
        one("A_ZL1", Dom::D),
        one("A_RDL", Dom::D),
        one("A_Q8", Dom::Q),
        one("A_RQL", Dom::Q),
        one("A_QR8", Dom::Q),
        one("A_RQRL", Dom::Q),
        one("A_O8", Dom::Q),
        one("A_RO0", Dom::Q),
        one("A_RO1", Dom::Q),
        one("A_K8", Dom::Kv),
        one("A_RKL", Dom::Kv),
        one("A_V8", Dom::Kv),
        one("A_RVL", Dom::Kv),
        one("A_KR8", Dom::Kv),
        one("A_RKRL", Dom::Kv),
        one("A_S8", Dom::S),
        one("A_RSL", Dom::S),
        one("A_ZSEL", Dom::S),
        one("A_E", Dom::S),
        one("A_P", Dom::S),
        ("A_PL", true, lp, Dom::S),
        ("A_SR", true, ls, Dom::S),
        ("A_SG", true, ls, Dom::S),
        one("A_G8", Dom::F),
        one("A_RGL", Dom::F),
        one("A_A16", Dom::F),
        one("A_U16", Dom::F),
        one("A_UL0", Dom::F),
        one("A_UL1", Dom::F),
        one("A_H16", Dom::F),
        one("A_HL0", Dom::F),
        one("A_HL1", Dom::F),
        one("A_RH0", Dom::F),
        one("A_RH1", Dom::F),
        one("A_MU8", Dom::Tab),
        one("A_MEXP", Dom::Tab),
        one("A_MACT", Dom::Tab),
    ]
}

/// **THE `H` PLANE NAMES, IN PLANE ORDER**, the constants of `layout.rs`
/// §"the H planes" in `HIds::new`'s own segment order. Every LogUp helper
/// block is an indexed group whose length is `Shape::helpers(dom)`; the six
/// singletons keep their constants' names.
fn h_segments(sh: &Shape) -> Vec<Seg> {
    vec![
        ("H_L", true, sh.helpers(Dom::L), Dom::L),
        ("H_D", true, sh.helpers(Dom::D), Dom::D),
        ("H_Q", true, sh.helpers(Dom::Q), Dom::Q),
        ("H_KV", true, sh.helpers(Dom::Kv), Dom::Kv),
        ("H_S", true, sh.helpers(Dom::S), Dom::S),
        ("H_SEXP", false, 1, Dom::S),
        ("H_F", true, sh.helpers(Dom::F), Dom::F),
        ("H_FACT", false, 1, Dom::F),
        ("H_GU8", false, 1, Dom::Tab),
        ("H_GEXP", false, 1, Dom::Tab),
        ("H_GACT", false, 1, Dom::Tab),
        ("H_U", false, 1, Dom::Tab),
    ]
}

/// NATIVE LANE: every `A` plane's name at a shape, in plane order (the D16
/// item-5 range audit names the planes it lists with these)
pub(super) fn a_plane_names(sh: &Shape) -> Vec<String> {
    expand(&a_segments(sh)).into_iter().map(|(n, _)| n).collect()
}

fn expand(segs: &[Seg]) -> Vec<(String, Dom)> {
    let mut out = Vec::new();
    for (name, indexed, len, dom) in segs {
        for k in 0..*len {
            out.push((if *indexed { format!("{name}{k}") } else { (*name).to_string() }, *dom));
        }
    }
    out
}

// ---------------------------------------------------------------- the table

pub(super) fn build(lay: &Layout) -> Result<PlaneIndex, String> {
    build_with(lay, true)
}

/// **W16 (D54), the privacy gate's W16 re-check (2026-11-01).** [`build`]
/// with the W16 additions switched on or off. `w16 = false` is the table as
/// it stood before the re-check, which named no range table helper and gave
/// `SC_TAB` three (histogram, helper) pairs; at a W16 layout it REFUSES
/// (`w16_privacy_gate_tests`' control), and at every R13 and legacy layout
/// the two settings build the same table byte for byte, because the
/// additions apply only where `AccuracyIds::w16` is set.
pub(super) fn build_with(lay: &Layout, w16: bool) -> Result<PlaneIndex, String> {
    let sh = lay.shape();
    let (ids, hids) = (lay.ids(), lay.hids());
    let n = lay.n();
    // W16: the 16-bit allocation, when the additions are on (never at R13)
    let w16_low = if w16 { ids.accuracy().ok().filter(|low| low.w16) } else { None };
    // ---- the A planes
    // PRIVACY GATE ROUND 19 (test-only patch H19-3, the gate's capture tree
    // only): at an R13 accuracy shape the A planes are `AccuracyIds`' own list
    // (accuracy_layout.rs), whose domains `Ids::new` has already matched against
    // the independently counted `Shape::a_plane_doms`; the names are its names
    // with the `A_` prefix of the legacy table. Legacy shapes are unchanged.
    let a_names = match ids.accuracy() {
        Ok(low) => low.names.iter().zip(low.doms.iter()).map(|(nm, d)| (format!("A_{nm}"), *d)).collect::<Vec<_>>(),
        Err(_) => expand(&a_segments(sh)),
    };
    if a_names.len() != ids.n_a() {
        return Err(format!("private block: the A plane name table has {} names for {} planes", a_names.len(), ids.n_a()));
    }
    let mut a: Vec<APlane> = Vec::with_capacity(a_names.len());
    for (p, (name, dom)) in a_names.into_iter().enumerate() {
        if dom != ids.dom(p) {
            return Err(format!("private block: the plane index puts {name} on {dom:?}, the layout on {:?}", ids.dom(p)));
        }
        let offset = lay.a_off[p];
        if offset % n != 0 {
            return Err(format!("private block: A plane {name} is not row aligned"));
        }
        a.push(APlane { id: p, name, dom, first_row: offset / n, rows: sh.rows_of(dom), offset, log_size: sh.log(dom) });
    }
    // ---- the H planes, each an `re` run then an `im` run of the same length
    let mut h_names = expand(&h_segments(sh));
    // W16 (D54): one TABLE helper per range sub-plane, right after the three
    // (`HIds::new`: `gu8 .. gu8 + 3 + n_range`), named after its histogram's
    // family and sub-plane (`A_R16_0` is counted by `H_GR16_0`)
    if let Some(low) = w16_low {
        let at = h_names.iter().position(|(nm, _)| nm == "H_GACT").ok_or("private block: the H plane name table has no H_GACT")? + 1;
        let range: Vec<(String, Dom)> = low.range_planes().iter().map(|(f, s, _)| (format!("H_G{}_{s}", f.label()), Dom::Tab)).collect();
        h_names.splice(at..at, range);
    }
    if h_names.len() != hids.n_h() {
        return Err(format!("private block: the H plane name table has {} names for {} planes", h_names.len(), hids.n_h()));
    }
    let mut h: Vec<HPlane> = Vec::with_capacity(h_names.len());
    for (p, (name, dom)) in h_names.into_iter().enumerate() {
        if dom != hids.dom(p) {
            return Err(format!("private block: the plane index puts {name} on {dom:?}, the layout on {:?}", hids.dom(p)));
        }
        let (re, im) = lay.h_off[p];
        if re % n != 0 || im % n != 0 {
            return Err(format!("private block: H plane {name} is not row aligned"));
        }
        h.push(HPlane { id: p, name, dom, rows: sh.rows_of(dom), re_first_row: re / n, im_first_row: im / n, re_offset: re, im_offset: im, log_size: sh.log(dom) });
    }
    // ---- THE TILING REFUSAL: no gap, no overlap, and the totals are the
    // layout's own counted data rows.
    let mut row = 0usize;
    for p in &a {
        if p.first_row != row {
            return Err(format!("private block: A plane {} starts at row {} and not at {row}", p.name, p.first_row));
        }
        row += p.rows;
    }
    if row != lay.a_data_rows {
        return Err(format!("private block: the A planes tile {row} rows, the layout counts {}", lay.a_data_rows));
    }
    let mut row = 0usize;
    for p in &h {
        if p.re_first_row != row || p.im_first_row != row + p.rows {
            return Err(format!("private block: H plane {}'s halves are at rows {} and {} and not at {row} and {}", p.name, p.re_first_row, p.im_first_row, row + p.rows));
        }
        row += 2 * p.rows;
    }
    if row != lay.h_data_rows {
        return Err(format!("private block: the H planes tile {row} rows, the layout counts {}", lay.h_data_rows));
    }
    // ---- W16: every range sub-plane's histogram and table helper are the
    // layout's own ids, by name and on `Dom::Tab` (a refusal, like the tiling)
    if let Some(low) = w16_low {
        let (rp, rh): (Vec<_>, Vec<usize>) = (low.range_planes(), hids.range_helpers().collect());
        if rp.len() != rh.len() {
            return Err(format!("private block: W16 has {} range sub-planes and {} range table helpers", rp.len(), rh.len()));
        }
        for (j, ((f, s, plane), hp)) in rp.iter().zip(&rh).enumerate() {
            let (an, hn) = (format!("A_{}_{s}", f.label()), format!("H_G{}_{s}", f.label()));
            if a[*plane].name != an || h[*hp].name != hn || a[*plane].dom != Dom::Tab || h[*hp].dom != Dom::Tab {
                return Err(format!("private block: W16 range sub-plane {j} is not the pair ({an}, {hn}) on Dom::Tab in the plane index"));
            }
        }
    }
    // ---- the push order, and the cross-check against `Shape::claim_sites`
    let mut slots: Vec<Vec<Ref>> = Vec::with_capacity(N_SLOTS);
    for s in 0..N_SLOTS {
        slots.push(slot_planes(lay, s, w16_low.is_some())?);
    }
    for (s, refs) in slots.iter().enumerate() {
        let na = refs.iter().filter(|r| matches!(r, Ref::A(_))).count();
        let nh = refs.iter().filter(|r| matches!(r, Ref::H(_))).count();
        let nio = refs.len() - na - nh;
        if na != lay.a_sites()[s] || nh != lay.h_sites()[s] || nio != usize::from(s >= SC_IO_IN) {
            return Err(format!(
                "private block: the plane index gives slot {s} [{}] {na} A / {nh} H / {nio} IO planes, the schedule declares {} / {} / {}",
                SLOT_NAMES[s],
                lay.a_sites()[s],
                lay.h_sites()[s],
                usize::from(s >= SC_IO_IN)
            ));
        }
        for r in refs {
            let bad = match r {
                Ref::A(p) => *p >= a.len(),
                Ref::H(p) => *p >= h.len(),
                _ => false,
            };
            if bad {
                return Err(format!("private block: slot {s} [{}] references {r:?}, which is not a plane of this shape", SLOT_NAMES[s]));
            }
        }
    }
    Ok(PlaneIndex { a, h, slots, a_data_rows: lay.a_data_rows, h_data_rows: lay.h_data_rows, cols: n })
}

/// **THE PUSH ORDER OF ONE SLOT**, written from `argument::define`'s own
/// sequence of `B::a` / `B::a_at` / `B::a_slice` / `B::a_range` / `B::h` /
/// `B::endpoint` calls — the order `run_slot` filters the terminals in and the
/// order `acc.claims` is grown in. A plane read on a SUB-SLICE (`SC_TZC`'s
/// eighteen limb sub-planes) or at a flipped coordinate (`SC_QZC` /
/// `SC_KVZC`'s RoPE partner) appears AGAIN, at its own position: the terminal
/// is another evaluation of the same committed plane.
///
/// `w16`: the W16 (D54) push orders of `argument_accuracy.rs` `szc_w16`
/// (the whole `Dom::S` range: at W16 no legacy `sigma_s` limb id is mapped,
/// so the legacy `A_S8 ..= sg(ls - 1)` range does not exist) and `tab_w16`
/// (the three pairs, then one (histogram, table helper) pair per range
/// sub-plane). Every other W16 slot pushes exactly what its R13 twin pushes.
fn slot_planes(lay: &Layout, slot: usize, w16: bool) -> Result<Vec<Ref>, String> {
    let (sh, ids, hids) = (lay.shape(), lay.ids(), lay.hids());
    let ls = sh.limbs_sigma_s();
    // H19-3: the R13 accuracy slots sweep their WHOLE domain range
    // (argument_accuracy.rs `b.a_range(range.start, range.end - 1)` with
    // `range = ids.domain_range(dom)`); every other slot keeps the legacy body
    let r13 = ids.accuracy().is_ok();
    let mut v: Vec<Ref> = Vec::new();
    // `toy` is a toy plane constant, mapped to this shape by `Ids::at`
    let a = |v: &mut Vec<Ref>, toy: usize| v.push(Ref::A(ids.at(toy)));
    // a `B::a_range` sweep, in SHAPED plane ids
    let range = |v: &mut Vec<Ref>, first: usize, last: usize| {
        for p in first..=last {
            v.push(Ref::A(p));
        }
    };
    // a domain's LogUp helper block, `h0` then `1 .. helpers(dom)`
    let helpers = |v: &mut Vec<Ref>, dom: Dom| {
        for j in 0..sh.helpers(dom) {
            v.push(Ref::H(hids.helper(dom, j)));
        }
    };
    match slot {
        SC_SS => a(&mut v, A_X),
        SC_SSM => a(&mut v, A_X1),
        SC_TZC => {
            a(&mut v, A_D);
            a(&mut v, A_DSQ);
            for _ in 0..N_LIMBS {
                v.push(Ref::A(ids.at(A_LIMB)));
            }
            a(&mut v, A_DM);
            a(&mut v, A_DSQM);
            for _ in 0..N_LIMBS {
                v.push(Ref::A(ids.at(A_LIMBM)));
            }
        }
        SC_LZC => {
            range(&mut v, ids.at(A_LIMB), ids.at(A_LIMBM));
            v.push(Ref::H(hids.first_helper(Dom::L)));
        }
        SC_RS => {
            a(&mut v, A_E);
            a(&mut v, A_ZSEL);
        }
        SC_QMM | SC_KMM | SC_VMM => a(&mut v, A_Y),
        SC_WO => a(&mut v, A_O8),
        SC_SCORE => {
            a(&mut v, A_QR8);
            a(&mut v, A_KR8);
        }
        SC_PV => {
            a(&mut v, A_P);
            a(&mut v, A_V8);
        }
        SC_GMM | SC_UMM => a(&mut v, A_YM),
        SC_DMM => a(&mut v, A_H16),
        SC_DZC if r13 => {
            let r = ids.domain_range(Dom::D)?;
            range(&mut v, r.start, r.end - 1);
            a(&mut v, A_D);
            a(&mut v, A_DM);
            helpers(&mut v, Dom::D);
        }
        SC_QZC if r13 => {
            let r = ids.domain_range(Dom::Q)?;
            range(&mut v, r.start, r.end - 1);
            a(&mut v, A_Q8);
            helpers(&mut v, Dom::Q);
        }
        SC_KVZC if r13 => {
            let r = ids.domain_range(Dom::Kv)?;
            range(&mut v, r.start, r.end - 1);
            a(&mut v, A_K8);
            helpers(&mut v, Dom::Kv);
        }
        SC_FZC if r13 => {
            let r = ids.domain_range(Dom::F)?;
            range(&mut v, r.start, r.end - 1);
            helpers(&mut v, Dom::F);
            v.push(Ref::H(hids.fact()));
        }
        SC_SZC if w16 => {
            let r = ids.domain_range(Dom::S)?;
            range(&mut v, r.start, r.end - 1);
            a(&mut v, A_MX);
            a(&mut v, A_SUM);
            helpers(&mut v, Dom::S);
            v.push(Ref::H(hids.sexp()));
        }
        SC_TAB if w16 => {
            let th = hids.table_helpers();
            a(&mut v, A_MU8);
            v.push(Ref::H(th[0]));
            a(&mut v, A_MEXP);
            v.push(Ref::H(th[1]));
            a(&mut v, A_MACT);
            v.push(Ref::H(th[2]));
            for ((_, _, plane), hp) in ids.accuracy()?.range_planes().into_iter().zip(hids.range_helpers()) {
                v.push(Ref::A(plane));
                v.push(Ref::H(hp));
            }
        }
        SC_DZC => {
            range(&mut v, ids.at(A_X), ids.at(A_RDL));
            a(&mut v, A_D);
            a(&mut v, A_DM);
            helpers(&mut v, Dom::D);
        }
        SC_QZC => {
            range(&mut v, ids.at(A_Q8), ids.at(A_RO1));
            a(&mut v, A_Q8);
            helpers(&mut v, Dom::Q);
        }
        SC_KVZC => {
            range(&mut v, ids.at(A_K8), ids.at(A_RKRL));
            a(&mut v, A_K8);
            helpers(&mut v, Dom::Kv);
        }
        SC_SZC => {
            if ls == 0 {
                return Err("private block: a shape with no sigma_s limb has no SC_SZC plane range".into());
            }
            range(&mut v, ids.at(A_S8), ids.sg(ls - 1));
            a(&mut v, A_MX);
            a(&mut v, A_SUM);
            helpers(&mut v, Dom::S);
            v.push(Ref::H(hids.sexp()));
        }
        SC_FZC => {
            range(&mut v, ids.at(A_G8), ids.at(A_RH1));
            helpers(&mut v, Dom::F);
            v.push(Ref::H(hids.fact()));
        }
        SC_TAB => {
            let th = hids.table_helpers();
            a(&mut v, A_MU8);
            v.push(Ref::H(th[0]));
            a(&mut v, A_MEXP);
            v.push(Ref::H(th[1]));
            a(&mut v, A_MACT);
            v.push(Ref::H(th[2]));
        }
        SC_ZS => v.push(Ref::H(hids.u())),
        SC_IO_IN => {
            a(&mut v, A_X);
            v.push(Ref::In);
        }
        SC_IO_OUT => {
            a(&mut v, A_X2);
            v.push(Ref::Out);
        }
        _ => return Err(format!("private block: the plane index has no push order for slot {slot}")),
    }
    Ok(v)
}

impl PlaneIndex {
    /// The plane a private table of role `cm` (`0 = A`, `1 = H`, `2 = Input`,
    /// `3 = Output`) and first slice offset `offset` is an evaluation of.
    /// A sub-slice is located by CONTAINMENT in the plane's own element range,
    /// which is what `SC_TZC`'s limb sub-planes need; an `H` table names its
    /// plane's `re` offset exactly.
    pub(super) fn locate(&self, cm: usize, offset: usize) -> Option<Ref> {
        match cm {
            0 => self.a.iter().find(|p| offset >= p.offset && offset < p.offset + p.rows * self.cols).map(|p| Ref::A(p.id)),
            1 => self.h.iter().find(|p| p.re_offset == offset).map(|p| Ref::H(p.id)),
            2 => Some(Ref::In),
            3 => Some(Ref::Out),
            _ => None,
        }
    }

    /// the name of a reference, for a message and for the table's own JSON
    fn name_of(&self, r: Ref) -> &str {
        match r {
            Ref::A(p) => &self.a[p].name,
            Ref::H(p) => &self.h[p].name,
            Ref::In => "IO_IN",
            Ref::Out => "IO_OUT",
        }
    }

    /// **THE TABLE AS DATA**, the `"plane_index"` member of `run.json`. Public
    /// layout only: an id, a name, a domain, a row range, and per slot the
    /// ordered plane list. No value of any plane is written here, or anywhere
    /// else in this module.
    pub(super) fn render(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write!(out, "\"plane_index\":{{\"a_data_rows\":{},\"h_data_rows\":{},\"a_planes\":[", self.a_data_rows, self.h_data_rows).expect("write to a Vec");
        for (i, p) in self.a.iter().enumerate() {
            if i > 0 {
                write!(out, ",").expect("write to a Vec");
            }
            write!(
                out,
                "{{\"id\":{},\"name\":{:?},\"domain\":{:?},\"first_row\":{},\"rows\":{},\"offset\":{},\"log_size\":{}}}",
                p.id,
                p.name,
                format!("{:?}", p.dom),
                p.first_row,
                p.rows,
                p.offset,
                p.log_size
            )
            .expect("write to a Vec");
        }
        write!(out, "],\"h_planes\":[").expect("write to a Vec");
        for (i, p) in self.h.iter().enumerate() {
            if i > 0 {
                write!(out, ",").expect("write to a Vec");
            }
            write!(
                out,
                "{{\"id\":{},\"name\":{:?},\"domain\":{:?},\"rows\":{},\"re_first_row\":{},\"im_first_row\":{},\"re_offset\":{},\"im_offset\":{},\"log_size\":{}}}",
                p.id,
                p.name,
                format!("{:?}", p.dom),
                p.rows,
                p.re_first_row,
                p.im_first_row,
                p.re_offset,
                p.im_offset,
                p.log_size
            )
            .expect("write to a Vec");
        }
        write!(out, "],\"slot_planes\":[").expect("write to a Vec");
        for (s, refs) in self.slots.iter().enumerate() {
            if s > 0 {
                write!(out, ",").expect("write to a Vec");
            }
            write!(out, "{{\"slot\":{s},\"name\":{:?},\"planes\":[", SLOT_NAMES[s]).expect("write to a Vec");
            for (i, r) in refs.iter().enumerate() {
                if i > 0 {
                    write!(out, ",").expect("write to a Vec");
                }
                match r {
                    Ref::A(p) | Ref::H(p) => write!(out, "{{\"role\":{:?},\"id\":{p},\"name\":{:?}}}", r.role(), self.name_of(*r)),
                    _ => write!(out, "{{\"role\":{:?},\"id\":null,\"name\":{:?}}}", r.role(), self.name_of(*r)),
                }
                .expect("write to a Vec");
            }
            write!(out, "]}}").expect("write to a Vec");
        }
        write!(out, "]}}").expect("write to a Vec");
        out
    }
}


// Additive unsealed D78 capture preparation. Legacy index paths above stay exact.
pub(super) fn build_d78(lay: &Layout) -> Result<PlaneIndex, String> {
    let sh = lay.shape();
    if !sh.d78_bundle() || !b2_enabled(sh) {
        return Err("D78 plane index requires the actual final R3 program".into());
    }
    let eligible=sh.hidden==7*(sh.f_pad/8) && sh.tokens==sh.t_pad
        && sh.tokens*(sh.f_pad/8)>=lay.n();
    if eligible && super::b3_features::pieces(sh).is_none() {
        return Err("D78 plane index refuses the disabled compact-F control".into());
    }
    let (ids, hids) = (lay.ids(), lay.hids());
    let n = lay.n();
    // W16: the 16-bit allocation, when the additions are on (never at R13)
    let low=ids.accuracy()?;
    if !low.w16 {return Err("D78 plane index requires W16 allocation".into());}
    let w16_low=Some(low);
    // ---- the A planes
    // PRIVACY GATE ROUND 19 (test-only patch H19-3, the gate's capture tree
    // only): at an R13 accuracy shape the A planes are `AccuracyIds`' own list
    // (accuracy_layout.rs), whose domains `Ids::new` has already matched against
    // the independently counted `Shape::a_plane_doms`; the names are its names
    // with the `A_` prefix of the legacy table. Legacy shapes are unchanged.
    let a_names = match ids.accuracy() {
        Ok(low) => low.names.iter().zip(low.doms.iter()).map(|(nm, d)| (format!("A_{nm}"), *d)).collect::<Vec<_>>(),
        Err(_) => expand(&a_segments(sh)),
    };
    if a_names.len() != ids.n_a() {
        return Err(format!("private block: the A plane name table has {} names for {} planes", a_names.len(), ids.n_a()));
    }
    let mut a: Vec<APlane> = Vec::with_capacity(a_names.len());
    for (p, (name, dom)) in a_names.into_iter().enumerate() {
        if dom != ids.dom(p) {
            return Err(format!("private block: the plane index puts {name} on {dom:?}, the layout on {:?}", ids.dom(p)));
        }
        let offset = lay.a_off[p];
        if offset % n != 0 {
            return Err(format!("private block: A plane {name} is not row aligned"));
        }
        a.push(APlane { id: p, name, dom, first_row: offset / n, rows: sh.rows_of(dom), offset, log_size: sh.log(dom) });
    }
    // ---- the H planes, each an `re` run then an `im` run of the same length
    let segments=h_segments(sh).into_iter().filter(|s|
        !(s.0=="H_SEXP" && sh.functional_helper_paired(Dom::S)
          || s.0=="H_FACT" && sh.functional_helper_paired(Dom::F))).collect::<Vec<_>>();
    let mut h_names = expand(&segments);
    // W16 (D54): one TABLE helper per range sub-plane, right after the three
    // (`HIds::new`: `gu8 .. gu8 + 3 + n_range`), named after its histogram's
    // family and sub-plane (`A_R16_0` is counted by `H_GR16_0`)
    if let Some(low) = w16_low {
        let at = h_names.iter().position(|(nm, _)| nm == "H_GACT").ok_or("private block: the H plane name table has no H_GACT")? + 1;
        let range: Vec<(String, Dom)> = low.range_planes().iter().map(|(f, s, _)| (format!("H_G{}_{s}", f.label()), Dom::Tab)).collect();
        h_names.splice(at..at, range);
    }
    if h_names.len() != hids.n_h() {
        return Err(format!("private block: the H plane name table has {} names for {} planes", h_names.len(), hids.n_h()));
    }
    let mut h: Vec<HPlane> = Vec::with_capacity(h_names.len());
    for (p, (name, dom)) in h_names.into_iter().enumerate() {
        if dom != hids.dom(p) {
            return Err(format!("private block: the plane index puts {name} on {dom:?}, the layout on {:?}", hids.dom(p)));
        }
        let (re, im) = lay.h_off[p];
        if re % n != 0 || im % n != 0 {
            return Err(format!("private block: H plane {name} is not row aligned"));
        }
        h.push(HPlane { id: p, name, dom, rows: sh.rows_of(dom), re_first_row: re / n, im_first_row: im / n, re_offset: re, im_offset: im, log_size: sh.log(dom) });
    }
    // ---- THE TILING REFUSAL: no gap, no overlap, and the totals are the
    // layout's own counted data rows.
    let mut row = 0usize;
    for p in &a {
        if p.first_row != row {
            return Err(format!("private block: A plane {} starts at row {} and not at {row}", p.name, p.first_row));
        }
        row += p.rows;
    }
    if row != lay.a_data_rows {
        return Err(format!("private block: the A planes tile {row} rows, the layout counts {}", lay.a_data_rows));
    }
    let mut row = 0usize;
    for p in &h {
        if p.re_first_row != row || p.im_first_row != row + p.rows {
            return Err(format!("private block: H plane {}'s halves are at rows {} and {} and not at {row} and {}", p.name, p.re_first_row, p.im_first_row, row + p.rows));
        }
        row += 2 * p.rows;
    }
    if row != lay.h_data_rows {
        return Err(format!("private block: the H planes tile {row} rows, the layout counts {}", lay.h_data_rows));
    }
    // ---- W16: every range sub-plane's histogram and table helper are the
    // layout's own ids, by name and on `Dom::Tab` (a refusal, like the tiling)
    if let Some(low) = w16_low {
        let (rp, rh): (Vec<_>, Vec<usize>) = (low.range_planes(), hids.range_helpers().collect());
        if rp.len() != rh.len() {
            return Err(format!("private block: W16 has {} range sub-planes and {} range table helpers", rp.len(), rh.len()));
        }
        for (j, ((f, s, plane), hp)) in rp.iter().zip(&rh).enumerate() {
            let (an, hn) = (format!("A_{}_{s}", f.label()), format!("H_G{}_{s}", f.label()));
            if a[*plane].name != an || h[*hp].name != hn || a[*plane].dom != Dom::Tab || h[*hp].dom != Dom::Tab {
                return Err(format!("private block: W16 range sub-plane {j} is not the pair ({an}, {hn}) on Dom::Tab in the plane index"));
            }
        }
    }
    // ---- the push order, and the cross-check against `Shape::claim_sites`
    let mut slots: Vec<Vec<Ref>> = Vec::with_capacity(N_SLOTS);
    for s in 0..sh.n_slots() {
        slots.push(d78_slot_refs(lay, s)?);
    }
    for (s, refs) in slots.iter().enumerate() {
        let na = refs.iter().filter(|r| matches!(r, Ref::A(_))).count();
        let nh = refs.iter().filter(|r| matches!(r, Ref::H(_))).count();
        let nio = refs.len() - na - nh;
        if na != lay.a_sites()[s] || nh != lay.h_sites()[s] || nio != usize::from(s >= SC_IO_IN) {
            return Err(format!(
                "private block: the plane index gives slot {s} [{}] {na} A / {nh} H / {nio} IO planes, the schedule declares {} / {} / {}",
                SLOT_NAMES[s],
                lay.a_sites()[s],
                lay.h_sites()[s],
                usize::from(s >= SC_IO_IN)
            ));
        }
        for r in refs {
            let bad = match r {
                Ref::A(p) => *p >= a.len(),
                Ref::H(p) => *p >= h.len(),
                _ => false,
            };
            if bad {
                return Err(format!("private block: slot {s} [{}] references {r:?}, which is not a plane of this shape", SLOT_NAMES[s]));
            }
        }
    }
    Ok(PlaneIndex { a, h, slots, a_data_rows: lay.a_data_rows, h_data_rows: lay.h_data_rows, cols: n })
}

fn d78_slot_refs(lay:&Layout,slot:usize)->Result<Vec<Ref>,String> {
    let sh=lay.shape();let ids=lay.ids();let hids=lay.hids();let mut refs=Vec::new();
    let copies=super::b3_features::pieces(sh).map(|p|p.len()).unwrap_or(1);
    match slot {
        SC_DMM=>refs.extend(std::iter::repeat(Ref::A(ids.at(A_H16))).take(copies)),
        SC_FZC=>for _ in 0..copies {
            refs.extend(ids.domain_range(Dom::F)?.map(Ref::A));
            refs.extend((0..sh.helpers(Dom::F)).map(|j|Ref::H(hids.helper(Dom::F,j))));
            if !sh.functional_helper_paired(Dom::F) {refs.push(Ref::H(hids.fact()));}
        },
        SC_SZC=>{
            refs.extend(ids.domain_range(Dom::S)?.map(Ref::A));
            refs.extend([Ref::A(ids.at(A_MX)),Ref::A(ids.at(A_SUM))]);
            refs.extend((0..sh.helpers(Dom::S)).map(|j|Ref::H(hids.helper(Dom::S,j))));
            if !sh.functional_helper_paired(Dom::S) {refs.push(Ref::H(hids.sexp()));}
        },
        _=>return slot_planes(lay,slot,true),
    }
    Ok(refs)
}

impl PlaneIndex {
    pub(super) fn locate_d78(&self,cm:usize,offset:usize)->Option<Ref> {
        match cm {
            0=>self.a.iter().find(|p|(p.offset..p.offset+p.rows*self.cols).contains(&offset)).map(|p|Ref::A(p.id)),
            1=>self.h.iter().find(|p|(p.re_offset..p.re_offset+p.rows*self.cols).contains(&offset)).map(|p|Ref::H(p.id)),
            2=>Some(Ref::In),3=>Some(Ref::Out),_=>None,
        }
    }
    pub(super) fn d78_physical_refs(&self,lay:&Layout)->Result<Vec<Vec<Ref>>,String> {
        if !lay.shape().d78_bundle() {return Err("not a D78 index".into());}
        lay.proof_plan().iter().map(|plan| {
            let mut out=Vec::new();
            for &logical in &plan.members {out.extend_from_slice(self.slots.get(logical).ok_or("missing logical plane order")?);}
            if out.len()!=plan.terms {return Err("D78 physical terminal count differs from independent plane order".into());}
            Ok(out)
        }).collect()
    }
/// D78 metadata uses the existing std-only JSON writer. The original
    /// renderer remains unchanged for every earlier profile.
    pub(super) fn render_d78(&self, lay: &Layout) -> Result<Vec<u8>, String> {
        if !lay.shape().d78_bundle() || self.cols == 0 {
            return Err("not a D78 index or zero row width".into());
        }
        let physical = self.d78_physical_refs(lay)?;
        let pieces = super::b3_features::pieces(lay.shape());
        if let Some(parts) = pieces.as_ref() {
            let mut next = 0;
            for p in parts {
                if p.words == 0 || p.words % self.cols != 0
                    || p.word_offset != next || p.words != 1usize << p.log {
                    return Err("D78 compact pieces do not exactly tile physical F rows".into());
                }
                next += p.words;
            }
            if next != lay.shape().storage_size(Dom::F) {
                return Err("D78 compact piece extent differs from physical F storage".into());
            }
        }
        let mut out = Vec::new();
        write!(out, "\"plane_index\":{{\"coordinate_system\":\"D78-compact-F-physical-B2/v1\",\"row_encoding\":{:?},\"a_data_rows\":{},\"h_data_rows\":{},\"a_planes\":[",
            format!("{:?}", crate::pcs::row_encoding_for_tag(&lay.shape().hash_tag())),
            self.a_data_rows, self.h_data_rows).expect("write to a Vec");
        for (i, p) in self.a.iter().enumerate() {
            if i > 0 { write!(out, ",").expect("write to a Vec"); }
            write!(out, "{{\"id\":{},\"name\":{:?},\"domain\":{:?},\"first_row\":{},\"rows\":{},\"offset\":{}",
                p.id, p.name, format!("{:?}", p.dom), p.first_row, p.rows, p.offset).expect("write to a Vec");
            self.d78_write_geometry(&mut out, p.dom, p.log_size, p.rows, p.offset, None, pieces.as_ref())?;
            write!(out, "}}").expect("write to a Vec");
        }
        write!(out, "],\"h_planes\":[").expect("write to a Vec");
        for (i, p) in self.h.iter().enumerate() {
            if i > 0 { write!(out, ",").expect("write to a Vec"); }
            write!(out, "{{\"id\":{},\"name\":{:?},\"domain\":{:?},\"rows\":{},\"re_first_row\":{},\"im_first_row\":{},\"re_offset\":{},\"im_offset\":{}",
                p.id, p.name, format!("{:?}", p.dom), p.rows, p.re_first_row, p.im_first_row,
                p.re_offset, p.im_offset).expect("write to a Vec");
            self.d78_write_geometry(&mut out, p.dom, p.log_size, p.rows, p.re_offset, Some(p.im_offset), pieces.as_ref())?;
            write!(out, "}}").expect("write to a Vec");
        }
        write!(out, "],\"logical_slot_planes\":[").expect("write to a Vec");
        for (slot, refs) in self.slots.iter().enumerate() {
            if slot > 0 { write!(out, ",").expect("write to a Vec"); }
            write!(out, "{{\"slot\":{slot},\"name\":{:?},\"planes\":", SLOT_NAMES[slot]).expect("write to a Vec");
            self.d78_write_refs(&mut out, refs);
            write!(out, "}}").expect("write to a Vec");
        }
        write!(out, "],\"slot_planes\":[").expect("write to a Vec");
        for (slot, (plan, refs)) in lay.proof_plan().iter().zip(&physical).enumerate() {
            if slot > 0 { write!(out, ",").expect("write to a Vec"); }
            let name = plan.members.iter().map(|&s| SLOT_NAMES[s]).collect::<Vec<_>>().join("+");
            write!(out, "{{\"slot\":{slot},\"members\":{:?},\"main\":{},\"extension\":{},\"degree\":{},\"name\":{name:?},\"planes\":",
                plan.members, plan.main, plan.ext, plan.degree).expect("write to a Vec");
            self.d78_write_refs(&mut out, refs);
            write!(out, "}}").expect("write to a Vec");
        }
        write!(out, "],\"mask_specs\":{:?},\"functionals\":{},\"helper_aliases\":[{{\"name\":\"H_SEXP\",\"id\":{},\"paired\":{}}},{{\"name\":\"H_FACT\",\"id\":{},\"paired\":{}}}]}}",
            lay.mask_specs().iter().map(|&(n,d)| [n,d]).collect::<Vec<_>>(), lay.shape().n_functionals(),
            lay.hids().sexp(), lay.shape().functional_helper_paired(Dom::S),
            lay.hids().fact(), lay.shape().functional_helper_paired(Dom::F)).expect("write to a Vec");
        Ok(out)
    }

    fn d78_write_refs(&self, out: &mut Vec<u8>, refs: &[Ref]) {
        write!(out, "[").expect("write to a Vec");
        for (i, r) in refs.iter().enumerate() {
            if i > 0 { write!(out, ",").expect("write to a Vec"); }
            match r {
                Ref::A(id) | Ref::H(id) => write!(out, "{{\"role\":{:?},\"id\":{id},\"name\":{:?}}}", r.role(), self.name_of(*r)),
                _ => write!(out, "{{\"role\":{:?},\"id\":null,\"name\":{:?}}}", r.role(), self.name_of(*r)),
            }.expect("write to a Vec");
        }
        write!(out, "]").expect("write to a Vec");
    }

    #[allow(clippy::too_many_arguments)]
    fn d78_write_geometry(&self, out: &mut Vec<u8>, dom: Dom, log: usize, rows: usize,
        base: usize, imaginary: Option<usize>, pieces: Option<&[super::b3_features::FeaturePiece; 3]>) -> Result<(), String> {
        if let Some(parts) = pieces.filter(|_| dom == Dom::F) {
            if parts.iter().map(|p| p.words / self.cols).sum::<usize>() != rows {
                return Err("D78 compact piece rows differ from the indexed plane".into());
            }
            write!(out, ",\"logical_log_size\":{log},\"coordinate_kind\":\"packed-three-feature-pieces\",\"pieces\":[").expect("write to a Vec");
            for (i, p) in parts.iter().enumerate() {
                if i > 0 { write!(out, ",").expect("write to a Vec"); }
                write!(out, "{{\"offset\":{},\"im_offset\":{},\"rows\":{},\"log_size\":{},\"word_offset\":{},\"first_feature\":{},\"features\":{},\"prefix\":{},\"prefix_len\":{}}}",
                    base + p.word_offset, imaginary.map(|n| (n+p.word_offset).to_string()).unwrap_or_else(|| "null".into()),
                    p.words / self.cols, p.log, p.word_offset, p.first_feature, p.features, p.prefix, p.prefix_len).expect("write to a Vec");
            }
            write!(out, "]").expect("write to a Vec");
        } else {
            write!(out, ",\"log_size\":{log}").expect("write to a Vec");
        }
        Ok(())
    }
}
