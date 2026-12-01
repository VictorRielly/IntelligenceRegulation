#![allow(dead_code,unused_imports)]
extern crate zkp_core;pub mod field{pub use zkp_core::field::*;}
mod private_block {
pub mod accuracy_precision {
//! Profile-derived R13 precision and shifts, shared by every consumer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stack { Legacy, Low, LowH24 }

impl Stack {
    pub(crate) fn from_export_name(name: &str) -> Result<Self, String> {
        match name {
            "low-v1" => Ok(Self::Low),
            "low-h24-v1" => Ok(Self::LowH24),
            _ => Err("R13 export: unknown or missing accuracy_stack".into()),
        }
    }
    pub(crate) fn export_name(self) -> Option<&'static str> {
        match self { Self::Legacy => None, Self::Low => Some("low-v1"), Self::LowH24 => Some("low-h24-v1") }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BaseShifts {
    pub norm_tn: u32,
    pub qkv: u32,
    pub score: u32,
    pub pv: u32,
    pub ao: u32,
    pub gate: u32,
    pub up: u32,
    pub product: u32,
    pub down: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Precision {
    pub stack: Stack,
    pub norm_tn: u32,
    pub q: u32,
    pub k: u32,
    pub v: u32,
    pub score: u32,
    pub pv: u32,
    pub ao: u32,
    /// Before the group input-step fold.
    pub gate: u32,
    pub up: u32,
    /// Before the group output-unit fold.
    pub product: u32,
    pub down: u32,
    pub f_p: u32,
    pub norm_bits: u32,
    pub attention_bits: u32,
    pub gate_bits: u32,
    pub product_bits: u32,
    pub multiplier_bits: [u32; 7],
}

pub(crate) fn derive(stack: Stack, base: BaseShifts) -> Result<Precision, String> {
    if !(1..=16).contains(&base.norm_tn) || !(1..=8).contains(&base.qkv)
        || !(1..=8).contains(&base.score) || !(9..=16).contains(&base.pv)
        || base.ao > 8 || !(1..=8).contains(&base.gate) || base.up != 0
        || !(9..=16).contains(&base.product) || !(1..=8).contains(&base.down) {
        return Err("precision: base calibration is outside the legacy class".into());
    }
    let mut p = Precision {
        stack, norm_tn: base.norm_tn, q: base.qkv, k: base.qkv, v: base.qkv,
        score: base.score, pv: base.pv, ao: base.ao, gate: base.gate, up: base.up,
        product: base.product, down: base.down, f_p: 9, norm_bits: 8,
        attention_bits: 8, gate_bits: 8, product_bits: 16, multiplier_bits: [0; 7],
    };
    if stack == Stack::Legacy {
        return Ok(p);
    }
    p.norm_tn = base.norm_tn.checked_sub(8).filter(|&tn| tn > 0)
        .ok_or("precision: tn-8 must remain positive")?;
    p.q += 7;
    p.k += 7;
    p.v += 8;
    p.score += 12;
    p.pv += 3;
    p.ao += 14;
    p.gate += 10;
    p.up += 12;
    let h_extra = if stack == Stack::LowH24 { 8 } else { 0 };
    p.product = base.product.checked_sub(h_extra).ok_or("precision: h shift underflow")?;
    p.down += 6 + h_extra;
    if ![p.q, p.k, p.v, p.pv, p.up].iter().all(|v| (9..=16).contains(v))
        || ![p.score, p.ao].iter().all(|v| (17..=24).contains(v))
        || !(1..=24).contains(&p.gate)
        || !(if stack == Stack::LowH24 { 5..=8 } else { 13..=16 }).contains(&p.product)
        || !(if stack == Stack::LowH24 { 17..=24 } else { 9..=16 }).contains(&p.down) {
        return Err("precision: derived shift is outside the declared remainder window".into());
    }
    p.f_p = 12;
    p.norm_bits = 16;
    p.attention_bits = 16;
    p.gate_bits = 12;
    p.product_bits = 16 + h_extra;
    p.multiplier_bits = [5, 5, 6, 8, 6, 4, 6];
    Ok(p)
}


}
pub mod layout {
impl<'a> Layout<'a>{
    pub(crate) fn a_site(&self, slot: usize, k: usize) -> Result<usize, String> {
        if k >= self.a_sites[slot] {
            return Err(format!("private block: undeclared A site {k} in slot {slot}"));
        }
        Ok(self.a_mask_base + 2 * (self.a_prefix[slot] + k))
    }
    pub(crate) fn h_site(&self, slot: usize, k: usize) -> Result<usize, String> {
        if k >= self.h_sites[slot] {
            return Err(format!("private block: undeclared H site {k} in slot {slot}"));
        }
        Ok(self.h_mask_base + 2 * (self.h_prefix[slot] + k))
    }
    pub(crate) fn io_mask_row(&self, outgoing: bool) -> usize {
        self.io_mask_row[usize::from(outgoing)]
    }
}
pub(crate) const A_D: usize = 0;
pub(crate) const A_DSQ: usize = 1;
pub(crate) const A_DM: usize = 2;
pub(crate) const A_DSQM: usize = 3;
pub(crate) const A_MX: usize = 4;
pub(crate) const A_SUM: usize = 5;
pub(crate) const A_LIMB: usize = 6;
pub(crate) const A_LIMBM: usize = 7;
pub(crate) const A_X: usize = 8;
pub(crate) const A_XL0: usize = 9;
pub(crate) const A_XL1: usize = 10;
pub(crate) const A_Y: usize = 11;
pub(crate) const A_NR0: usize = 12;
pub(crate) const A_NS0: usize = 16;
pub(crate) const A_AO: usize = 20;
pub(crate) const A_AL0: usize = 21;
pub(crate) const A_AL1: usize = 22;
pub(crate) const A_RAL: usize = 23;
pub(crate) const A_X1: usize = 24;
pub(crate) const A_X1L0: usize = 25;
pub(crate) const A_X1L1: usize = 26;
pub(crate) const A_YM: usize = 27;
pub(crate) const A_MR0: usize = 28;
pub(crate) const A_MS0: usize = 32;
pub(crate) const A_Z16: usize = 36;
pub(crate) const A_X2: usize = 37;
pub(crate) const A_X2L0: usize = 38;
pub(crate) const A_X2L1: usize = 39;
pub(crate) const A_ZL0: usize = 40;
pub(crate) const A_ZL1: usize = 41;
pub(crate) const A_RDL: usize = 42;
pub(crate) const A_Q8: usize = 43;
pub(crate) const A_RQL: usize = 44;
pub(crate) const A_QR8: usize = 45;
pub(crate) const A_RQRL: usize = 46;
pub(crate) const A_O8: usize = 47;
pub(crate) const A_RO0: usize = 48;
pub(crate) const A_RO1: usize = 49;
pub(crate) const A_K8: usize = 50;
pub(crate) const A_RKL: usize = 51;
pub(crate) const A_V8: usize = 52;
pub(crate) const A_RVL: usize = 53;
pub(crate) const A_KR8: usize = 54;
pub(crate) const A_RKRL: usize = 55;
pub(crate) const A_S8: usize = 56;
pub(crate) const A_RSL: usize = 57;
pub(crate) const A_ZSEL: usize = 58;
pub(crate) const A_E: usize = 59;
pub(crate) const A_P: usize = 60;
pub(crate) const A_PL0: usize = 61;
pub(crate) const A_PL1: usize = 62;
pub(crate) const A_SR0: usize = 63;
pub(crate) const A_SR1: usize = 64;
pub(crate) const A_SG0: usize = 65;
pub(crate) const A_SG1: usize = 66;
pub(crate) const A_G8: usize = 67;
pub(crate) const A_RGL: usize = 68;
pub(crate) const A_A16: usize = 69;
pub(crate) const A_U16: usize = 70;
pub(crate) const A_UL0: usize = 71;
pub(crate) const A_UL1: usize = 72;
pub(crate) const A_H16: usize = 73;
pub(crate) const A_HL0: usize = 74;
pub(crate) const A_HL1: usize = 75;
pub(crate) const A_RH0: usize = 76;
pub(crate) const A_RH1: usize = 77;
pub(crate) const A_MU8: usize = 78;
pub(crate) const A_MEXP: usize = 79;
pub(crate) const A_MACT: usize = 80;
pub(crate) const N_A: usize = 81;
pub(crate) const N_LIMBS: usize = 9;
pub(crate) const LN_TOY: usize = 4;
pub(crate) const LS_TOY: usize = 2;
pub(crate) const LP_TOY: usize = 2;
pub(crate) const A_SITES: [usize; N_SLOTS] = [1, 1, 22, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 37, 8, 7, 13, 11, 3, 0, 1, 1];
pub(crate) const A_GROUPS: usize = 35;
pub(crate) const A_ROWS: usize = 455;
pub(crate) const A_DATA_ROWS: usize = 213;
pub(crate) const SLOT_NAMES: [&str; MAX_SLOTS] = [
    "01 SS row sums norm_a (private)",
    "01m SS row sums norm_m (private)",
    "02 norm squares zero-check (hosts 01, 01m)",
    "08 limb zero-check",
    "07 masked row sums + selector (private)",
    "09Q matmul (private)",
    "09K matmul (private)",
    "09V matmul (private)",
    "10 score matmul (private, bilinear)",
    "11 PV matmul (private, bilinear)",
    "12 Wo matmul (private)",
    "13G gate matmul (private)",
    "13U up matmul (private)",
    "13D down matmul (private)",
    "03 D zero-check (hosts 12, 13D)",
    "04 Q zero-check (hosts 09Q, 11)",
    "05 KV zero-check (hosts 09K, 09V)",
    "06 softmax zero-check (hosts 07, 10)",
    "14 F zero-check (hosts 13G, 13U)",
    "TAB table helper zero-check",
    "ZS zero-sum row",
    "IO-in endpoint equality",
    "IO-out endpoint equality",
    "DD dictionary zero-check (division at every slot, byte helpers, table helper)",
];
#[derive(Clone,Debug)]
pub(crate) struct Lk {
    pub terms: Vec<(usize, i64)>,
    pub cst: i64,
    pub tag: LkTag,
}
impl Lk {
    /// a byte-table lookup (every legacy and R13 lookup)
    pub(crate) fn u8(terms: Vec<(usize, i64)>, cst: i64) -> Lk {
        Lk { terms, cst, tag: LkTag::U8 }
    }
    /// a lookup into the family of `tag` (W16)
    pub(crate) fn tagged(terms: Vec<(usize, i64)>, cst: i64, tag: LkTag) -> Lk {
        Lk { terms, cst, tag }
    }
}
pub(crate) struct Ids {
    /// `map[toy id]` = the same plane's id at this shape
    map: Vec<usize>,
    accuracy:Option<super::accuracy_layout::AccuracyIds>,
    /// the domain of every plane at this shape, in plane order
    doms: Vec<Dom>,
    pub ln: usize,
    pub ls: usize,
    pub lp: usize,
    /// NATIVE R9: the dictionary's quotient `P_dict` and multiplicity `M_dd`
    /// (`usize::MAX` off a DD profile)
    pdict: usize,
    mdd: usize,
}
impl Ids {
    pub(crate) fn new(sh: &super::shape::Shape) -> Result<Ids, String> {
        let (ln, ls, lp) = (sh.limbs_norm(), sh.limbs_sigma_s(), sh.limbs_p());
        if sh.accuracy_stack()!=super::accuracy_precision::Stack::Legacy {
            let low=if sh.range16() {
                // W16 (D54): the 16-bit allocation, whose range families must
                // equal the shape's independently counted set
                let low=super::accuracy_layout::AccuracyIds::new_w16_d78(sh.accuracy_stack(),sh.dd_cap>0,&sh.accuracy_precision()?,sh.accuracy_gate_shift,sh.wrho_s,sh.log_cols,sh.d78_bundle())?;
                if low.fams!=sh.range_families() {return Err("W16 range families differ from the independently counted shape list".into());}
                low
            } else {super::accuracy_layout::AccuracyIds::new(sh.accuracy_stack(),sh.dd_cap>0,ls)?};
            if low.doms!=sh.a_plane_doms() {return Err("R13 planes differ from the independently counted shape list".into());}
            return Ok(Ids{map:low.map.clone(),doms:low.doms.clone(),ln,ls,lp,pdict:low.pdict,mdd:low.mdd,accuracy:Some(low)});
        }

        if ln < LN_TOY || ls < LS_TOY || lp < LP_TOY {
            return Err("private block: this shape's A plane list is shorter than the pinned one".into());
        }
        // (first toy id, toy length, this shape's length, domain), in plane
        // order. Only the four norm limb groups, the `p` limbs and the two
        // `sigma_s` limb groups have a length that is not a literal.
        //
        // NATIVE R9 (D30): on a DD profile the `p`, `rho_s` and `sigma_s`
        // limb groups are the DICTIONARY's (one per slot, not per score
        // entry), so their toy ids map into the `Dom::Dd` block, between the
        // quotient `P_dict` and the multiplicity `M_dd` (two planes the toy
        // has no name for) — below the histograms (CHECK.md E-1).
        if sh.dd_cap > 0 {
            let segs: [(usize, usize, usize, Dom); 20] = [
                (A_D, 4, 4, Dom::T),
                (A_MX, 2, 2, Dom::Ht),
                (A_LIMB, 2, 2, Dom::L),
                (A_X, 4, 4, Dom::D),
                (A_NR0, LN_TOY, ln, Dom::D),
                (A_NS0, LN_TOY, ln, Dom::D),
                (A_AO, 8, 8, Dom::D),
                (A_MR0, LN_TOY, ln, Dom::D),
                (A_MS0, LN_TOY, ln, Dom::D),
                (A_Z16, 7, 7, Dom::D),
                (A_Q8, 7, 7, Dom::Q),
                (A_K8, 6, 6, Dom::Kv),
                (A_S8, 5, 5, Dom::S),
                (A_G8, 11, 11, Dom::F),
                (usize::MAX, 0, 1, Dom::Dd),
                (A_PL0, LP_TOY, lp, Dom::Dd),
                (A_SR0, LS_TOY, ls, Dom::Dd),
                (A_SG0, LS_TOY, ls, Dom::Dd),
                (usize::MAX, 0, 1, Dom::Dd),
                (A_MU8, 3, 3, Dom::Tab),
            ];
            let mut map = vec![usize::MAX; N_A];
            let mut doms: Vec<Dom> = Vec::new();
            let mut firsts = Vec::new();
            for (start, toy_len, len, dom) in segs {
                let base = doms.len();
                firsts.push(base);
                for k in 0..toy_len {
                    map[start + k] = base + k;
                }
                for _ in 0..len {
                    doms.push(dom);
                }
            }
            if map.iter().any(|v| *v == usize::MAX) {
                return Err("private block: the A plane segment table does not cover every plane".into());
            }
            if doms != sh.a_plane_doms() {
                return Err("private block: this shape's A plane list differs from the pinned one".into());
            }
            return Ok(Ids { map, doms, ln, ls, lp, accuracy:None, pdict: firsts[14], mdd: firsts[18] });
        }
        let segs: [(usize, usize, usize, Dom); 18] = [
            (A_D, 4, 4, Dom::T),
            (A_MX, 2, 2, Dom::Ht),
            (A_LIMB, 2, 2, Dom::L),
            (A_X, 4, 4, Dom::D),
            (A_NR0, LN_TOY, ln, Dom::D),
            (A_NS0, LN_TOY, ln, Dom::D),
            (A_AO, 8, 8, Dom::D),
            (A_MR0, LN_TOY, ln, Dom::D),
            (A_MS0, LN_TOY, ln, Dom::D),
            (A_Z16, 7, 7, Dom::D),
            (A_Q8, 7, 7, Dom::Q),
            (A_K8, 6, 6, Dom::Kv),
            (A_S8, 5, 5, Dom::S),
            (A_PL0, LP_TOY, lp, Dom::S),
            (A_SR0, LS_TOY, ls, Dom::S),
            (A_SG0, LS_TOY, ls, Dom::S),
            (A_G8, 11, 11, Dom::F),
            (A_MU8, 3, 3, Dom::Tab),
        ];
        let mut map = vec![usize::MAX; N_A];
        let mut doms: Vec<Dom> = Vec::new();
        for (start, toy_len, len, dom) in segs {
            let base = doms.len();
            for k in 0..toy_len {
                map[start + k] = base + k;
            }
            for _ in 0..len {
                doms.push(dom);
            }
        }
        if map.iter().any(|v| *v == usize::MAX) {
            return Err("private block: the A plane segment table does not cover every plane".into());
        }
        if doms != sh.a_plane_doms() {
            return Err("private block: this shape's A plane list differs from the pinned one".into());
        }
        Ok(Ids { map, doms, ln, ls, lp, accuracy:None, pdict: usize::MAX, mdd: usize::MAX })
    }
    pub(crate) fn at(&self, toy_id: usize) -> usize {
        self.map[toy_id]
    }
    pub(crate) fn sg(&self, k: usize) -> usize {
        assert!(k<self.ls,"absent limb role sg");
        self.map[A_SR0] + self.ls + k
    }
    pub(crate) fn accuracy(&self)->Result<&super::accuracy_layout::AccuracyIds,String> {
        self.accuracy.as_ref().ok_or("R13 limb roles requested at a legacy profile".into())
    }
    pub(crate) fn domain_range(&self,dom:Dom)->Result<std::ops::Range<usize>,String> {
        let start=self.doms.iter().position(|&d|d==dom).ok_or("domain has no A planes")?;
        let end=self.doms.iter().rposition(|&d|d==dom).unwrap()+1;
        if self.doms[start..end].iter().any(|&d|d!=dom) {return Err("domain A planes are not contiguous".into());}
        Ok(start..end)
    }
    pub(crate) fn n_a(&self) -> usize {
        self.doms.len()
    }
    pub(crate) fn dom(&self, plane: usize) -> Dom {
        self.doms[plane]
    }
}
pub(crate) struct HIds {
    doms: Vec<Dom>,
    first_l: usize,
    first_d: usize,
    first_q: usize,
    first_kv: usize,
    first_s: usize,
    first_f: usize,
    sexp: usize,
    fact: usize,
    gu8: usize,
    /// W16: the range families' table helpers, one per `Dom::Tab` sub-plane,
    /// right after the three (0 on every other profile)
    n_range: usize,
    u: usize,
    /// NATIVE R9 (D30): the score entry's tuple helper, the dictionary's
    /// first byte helper and its TABLE helper (`usize::MAX` off a DD profile)
    stuple: usize,
    first_dd: usize,
    gdd: usize,
}
impl HIds {
    pub(crate) fn new(sh: &super::shape::Shape) -> Result<HIds, String> {
        let mut doms: Vec<Dom> = Vec::new();
        let seg = |doms: &mut Vec<Dom>, dom: Dom, n: usize| -> usize {
            let first = doms.len();
            for _ in 0..n {
                doms.push(dom);
            }
            first
        };
        // the plane order of `Shape::h_plane_doms`: the five lookup-domain
        // helper blocks, the exponential pair's own helper inside `Dom::S`,
        // the feed-forward helpers, the activation pair's own helper, the
        // three table helpers and the zero-sum pair
        let first_l = seg(&mut doms, Dom::L, sh.helpers(Dom::L));
        let first_d = seg(&mut doms, Dom::D, sh.helpers(Dom::D));
        let first_q = seg(&mut doms, Dom::Q, sh.helpers(Dom::Q));
        let first_kv = seg(&mut doms, Dom::Kv, sh.helpers(Dom::Kv));
        let first_s = seg(&mut doms, Dom::S, sh.helpers(Dom::S));
        let sexp = if sh.functional_helper_paired(Dom::S) {first_s+sh.helpers(Dom::S)-1}else{seg(&mut doms, Dom::S, 1)};
        let dd = sh.dd_cap > 0;
        let stuple = if dd { seg(&mut doms, Dom::S, 1) } else { usize::MAX };
        let first_f = seg(&mut doms, Dom::F, sh.helpers(Dom::F));
        let fact = if sh.functional_helper_paired(Dom::F) {first_f+sh.helpers(Dom::F)-1}else{seg(&mut doms, Dom::F, 1)};
        let (first_dd, gdd) = if dd { (seg(&mut doms, Dom::Dd, sh.helpers(Dom::Dd)), seg(&mut doms, Dom::Dd, 1)) } else { (usize::MAX, usize::MAX) };
        let n_range = super::range16::sub_planes(&sh.range_families()).len();
        let gu8 = seg(&mut doms, Dom::Tab, 3 + n_range);
        let u = seg(&mut doms, Dom::Tab, 1);
        if doms != sh.h_plane_doms() {
            return Err("private block: this shape's H plane list differs from the pinned one".into());
        }
        Ok(HIds { doms, first_l, first_d, first_q, first_kv, first_s, first_f, sexp, fact, gu8, n_range, u, stuple, first_dd, gdd })
    }

    /// the `k`-th LogUp helper of a lookup domain
    pub(crate) fn helper(&self, dom: Dom, k: usize) -> usize {
        self.first_helper(dom) + k
    }
    /// the first LogUp helper plane of a lookup domain (the replacement for
    /// the literal half of [`helpers`])
    pub(crate) fn first_helper(&self, dom: Dom) -> usize {
        match dom {
            Dom::L => self.first_l,
            Dom::D => self.first_d,
            Dom::Q => self.first_q,
            Dom::Kv => self.first_kv,
            Dom::S => self.first_s,
            Dom::F => self.first_f,
            Dom::Dd => self.first_dd,
            _ => 0,
        }
    }
    /// the exponential pair's own helper (`H_SEXP` at the toy)
    pub(crate) fn sexp(&self) -> usize {
        self.sexp
    }
    /// the activation pair's own helper (`H_FACT` at the toy)
    pub(crate) fn fact(&self) -> usize {
        self.fact
    }
    /// the three table helpers, in the toy's order `(U8, exp, act)`
    pub(crate) fn table_helpers(&self) -> [usize; 3] {
        [self.gu8, self.gu8 + 1, self.gu8 + 2]
    }
    /// W16: the range sub-planes' table helpers, in the order of
    /// `AccuracyIds::range_planes` (empty on every other profile)
    pub(crate) fn range_helpers(&self) -> std::ops::Range<usize> {
        self.gu8 + 3..self.gu8 + 3 + self.n_range
    }
    /// the zero-sum masking pair `u` (`H_U` at the toy)
    pub(crate) fn u(&self) -> usize {
        self.u
    }
    pub(crate) fn n_h(&self) -> usize {
        self.doms.len()
    }
    pub(crate) fn dom(&self, plane: usize) -> Dom {
        self.doms[plane]
    }
    /// the table helpers enter the value-0 LogUp identity with a negative sign
    /// — NATIVE R9 (D30 condition 3, CHECK.md P-2 / E-2): the dictionary's
    /// table helper too, in the SINGLE value-0 sum claim
    pub(crate) fn is_table(&self, plane: usize) -> bool {
        (self.gu8..self.gu8 + 3 + self.n_range).contains(&plane) || (self.gdd != usize::MAX && plane == self.gdd)
    }
    /// NATIVE R9: the score entry's single tuple helper (a DD profile only)
    pub(crate) fn stuple(&self) -> usize {
        assert!(self.stuple != usize::MAX, "private block: the tuple helper asked of a shape without a dictionary");
        self.stuple
    }
    /// NATIVE R9: the dictionary's table helper `g` (a DD profile only)
    pub(crate) fn gdd(&self) -> usize {
        assert!(self.gdd != usize::MAX, "private block: the dictionary table helper asked of a shape without a dictionary");
        self.gdd
    }
}

pub struct Layout<'a>{sh:&'a super::shape::Shape,ids:Ids,hids:HIds,pub a_off:Vec<usize>,pub h_off:Vec<(usize,usize)>,
 pub a_data_rows:usize,pub h_data_rows:usize,physical_plan:Vec<ProofSlotPlan>,a_sites:[usize;MAX_SLOTS],h_sites:[usize;MAX_SLOTS],a_mask_base:usize,h_mask_base:usize,a_prefix:Vec<usize>,h_prefix:Vec<usize>,io_mask_row:[usize;2]}
impl<'a> Layout<'a>{
 pub fn metadata(sh:&'a super::shape::Shape)->Self{
  let ids=Ids::new(sh).unwrap();let hids=HIds::new(sh).unwrap();let n=1usize<<sh.log_cols;
  let a_doms=sh.a_plane_doms();let h_doms=sh.h_plane_doms();let(a_sites,h_sites)=sh.claim_sites();
  let physical_plan=active_proof_plan(sh);
          let mut row = 0usize;
        let mut a_off = Vec::with_capacity(a_doms.len());
        for d in &a_doms {
            a_off.push(row * n);
            row += sh.rows_of(*d);
        }
        let a_data_rows = row;
        let mut row = 0usize;
        let mut h_off = Vec::with_capacity(h_doms.len());
        for d in &h_doms {
            let r = sh.rows_of(*d);
            h_off.push((row * n, (row + r) * n));
            row += 2 * r;
        }
        let h_data_rows = row;

          let ns = sh.n_slots();
        let mut a_prefix = vec![0usize; ns + 1];
        let mut h_prefix = vec![0usize; ns + 1];
        for s in 0..ns {
            a_prefix[s + 1] = a_prefix[s] + a_sites[s];
            h_prefix[s + 1] = h_prefix[s] + h_sites[s];
        }
let a_mask_base=a_data_rows;let h_mask_base=h_data_rows;let data=(sh.t_pad*sh.d_pad)>>sh.log_cols;let io_mask_row=[data+2,data];
Self{sh,ids,hids,a_off,h_off,a_data_rows,h_data_rows,physical_plan,a_sites,h_sites,a_mask_base,h_mask_base,a_prefix,h_prefix,io_mask_row}
 }
 pub fn shape(&self)->&super::shape::Shape{self.sh}
 pub fn ids(&self)->&Ids{&self.ids}pub fn hids(&self)->&HIds{&self.hids}pub fn n(&self)->usize{1<<self.sh.log_cols}
 pub fn proof_plan(&self)->&[ProofSlotPlan]{&self.physical_plan}
 pub fn a_sites(&self)->&[usize]{&self.a_sites[..self.sh.n_slots()]}
 pub fn h_sites(&self)->&[usize]{&self.h_sites[..self.sh.n_slots()]}
 pub fn mask_specs(&self)->Vec<(usize,usize)>{self.physical_plan.iter().map(|p|(p.main+p.ext,p.degree)).collect()}
}
pub(crate) const SH_ROPE: u32 = 7;
pub(crate) const F_P: u32 = 9;
pub(crate) const N_SLOTS: usize = 23;
pub(crate) const SC_SS: usize = 0;
pub(crate) const SC_SSM: usize = 1;
pub(crate) const SC_TZC: usize = 2;
pub(crate) const SC_LZC: usize = 3;
pub(crate) const SC_RS: usize = 4;
pub(crate) const SC_QMM: usize = 5;
pub(crate) const SC_KMM: usize = 6;
pub(crate) const SC_VMM: usize = 7;
pub(crate) const SC_SCORE: usize = 8;
pub(crate) const SC_PV: usize = 9;
pub(crate) const SC_WO: usize = 10;
pub(crate) const SC_GMM: usize = 11;
pub(crate) const SC_UMM: usize = 12;
pub(crate) const SC_DMM: usize = 13;
pub(crate) const SC_DZC: usize = 14;
pub(crate) const SC_QZC: usize = 15;
pub(crate) const SC_KVZC: usize = 16;
pub(crate) const SC_SZC: usize = 17;
pub(crate) const SC_FZC: usize = 18;
pub(crate) const SC_TAB: usize = 19;
pub(crate) const SC_ZS: usize = 20;
pub(crate) const SC_IO_IN: usize = 21;
pub(crate) const SC_IO_OUT: usize = 22;
pub(crate) const SC_DD: usize = 23;
pub(crate) const MAX_SLOTS: usize = 24;
pub(crate) const N_FUNCTIONALS: usize = 34;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Dom {
    /// rows: t (5 vars)
    T,
    /// (h, t) (6 vars)
    Ht,
    /// sixteen packed 32-entry limb sub-planes (9 vars)
    L,
    /// (t, i) (9 vars)
    D,
    /// (t, h, i') (9 vars) - same flat index as `D`
    Q,
    /// (t, i') (8 vars)
    Kv,
    /// (h, t, j) (11 vars)
    S,
    /// (t, j) over the feed-forward axis (9 vars at F = 16). A variant of its
    /// own even though the size equals `Dom::D`'s: a `Dom` keys a lookup list,
    /// a helper block and a zero-check, and the feed-forward needs its own of
    /// each (T2 section B.1).
    F,
    /// one 256-entry table row (8 vars)
    Tab,
    /// **NATIVE R9 (D30): the per-row division dictionary**, `(h, t | k)` with
    /// `dd_cap` slots per attention row, its `(h, t)` variables in `A_SUM`'s
    /// own order (CHECK.md B-4). Present only on a DD profile; no other
    /// profile lays out, claims or describes it.
    Dd,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum SlotKind {
    /// publishes ONE masked scalar `s + c G`; its total appears only inside its host's Gamma
    Private,
    /// public zero claimed sum; publishes `Gamma = c G`
    Standalone,
    /// claimed sum `sum nu kappa claim_s + Gamma_host`
    Host,
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum LkTag {
    U8,
    Range(u32),
    /// D78 C5: one symmetric score query, exactly255 members.
    Score255,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub(crate) struct ZeroBatchGroup {
    pub members: Vec<usize>,
    pub main: usize,
    pub ext: usize,
    pub degree: usize,
}
#[derive(Clone,Debug,PartialEq,Eq)]
pub(crate) struct ProofSlotPlan {
    pub members: Vec<usize>,
    pub main: usize,
    pub ext: usize,
    pub degree: usize,
    pub terms: usize,
    pub kind: SlotKind,
}
pub(crate) fn domain_log_at(natural: usize, carries_h_planes: bool, log_n: usize) -> usize {
    if carries_h_planes && natural < log_n {
        log_n
    } else {
        natural
    }
}
impl Dom {    pub(crate) fn carries_h_planes(self) -> bool {
        !matches!(self, Dom::T | Dom::Ht)
    }}
pub(crate) const SLOT_KINDS: [SlotKind; MAX_SLOTS] = [
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Host,
    SlotKind::Standalone,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Private,
    SlotKind::Host,
    SlotKind::Host,
    SlotKind::Host,
    SlotKind::Host,
    SlotKind::Host,
    SlotKind::Standalone,
    SlotKind::Standalone,
    SlotKind::Standalone,
    SlotKind::Standalone,
    // NATIVE R9: the dictionary zero-check (D30; CHECK.md P-1 "+2
    // functionals (a Standalone slot)")
    SlotKind::Standalone,
];
pub(crate) fn zero_batch_groups(sh: &super::shape::Shape) -> Vec<ZeroBatchGroup> {
    if !super::shape::is_w16r3_profile(sh.profile) {
        return Vec::new();
    }
    let slots = sh.slots();
    let families=[SC_DZC,SC_QZC,SC_SZC,SC_IO_IN,SC_IO_OUT];
    let common=families.iter().all(|&s|(slots[s].0,slots[s].1)==(slots[SC_DZC].0,slots[SC_DZC].1));
    let class=|s|if s==SC_DZC {0} else if s==SC_IO_IN || s==SC_IO_OUT {2} else {1};
    // Wider T128 fusion measured slower. Keep D separate, batch Q/S,
    // and batch degree-two IO. Singleton D keeps the same public weighted
    // zero-check machinery and all of its original hosts/sites. Unequal cubes
    // (the rung) retain their already qualified compatible grouping.
    let mut out: Vec<ZeroBatchGroup> = Vec::new();
    for slot in families {
        let (main, ext, degree) = slots[slot];
        assert!(!matches!(SLOT_KINDS[slot], SlotKind::Private));
        if let Some(group) = out.iter_mut().find(|g| g.main == main && g.ext == ext && (!common || class(g.members[0])==class(slot))) {
            group.members.push(slot);
            group.degree = group.degree.max(degree);
        } else {
            out.push(ZeroBatchGroup { members: vec![slot], main, ext, degree });
        }
    }
    out
}
pub(crate) fn b2_proof_plan(sh:&super::shape::Shape)->Vec<ProofSlotPlan> {
    let slots=sh.slots();let terms=sh.slot_terms();
    let one=|s:usize|ProofSlotPlan {members:vec![s],main:slots[s].0,ext:slots[s].1,
        degree:slots[s].2,terms:terms[s],kind:SLOT_KINDS[s]};
    let groups=zero_batch_groups(sh);
    // Restore the natural positions of KV/F/TAB/ZS and the late IO check
    // for the equal T128 minimum-fusion plan. Rung grouping stays unchanged.
    let natural = groups.len()==3 && groups[0].members==[SC_DZC]
        && groups[1].members==[SC_QZC,SC_SZC] && groups[2].members==[SC_IO_IN,SC_IO_OUT];
    if groups.is_empty() {return (0..sh.n_slots()).map(one).collect();}
    let mut out:Vec<_>=(0..SC_DZC).map(one).collect();
    for group in groups {
        let kind=if group.members.iter().any(|s|SLOT_KINDS[*s]==SlotKind::Host) {SlotKind::Host} else {SlotKind::Standalone};
        let count=group.members.iter().map(|s|terms[*s]).sum();
        out.push(ProofSlotPlan {members:group.members,main:group.main,ext:group.ext,
            degree:group.degree,terms:count,kind});
    }
    out.extend([SC_KVZC,SC_FZC,SC_TAB,SC_ZS].into_iter().map(one));
    if natural {out.sort_by_key(|p|p.members.iter().copied().max().expect("nonempty physical slot"));}
    out
}
pub(crate) fn b2_batch_descriptor(group:&ZeroBatchGroup)->Vec<u8> {
    let mut words=vec![1,group.main as u64,group.ext as u64,group.degree as u64,group.members.len() as u64];
    for &member in &group.members {
        words.push(member as u64);
        words.push(group.main as u64);
        words.extend((0..group.main).map(|i|i as u64));
        let hosts:&[usize]=match member {SC_DZC=>&[SC_WO,SC_DMM],SC_QZC=>&[SC_QMM,SC_PV],SC_SZC=>&[SC_RS,SC_SCORE],_=>&[]};
        words.push(hosts.len() as u64);words.extend(hosts.iter().map(|i|*i as u64));
    }
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}
pub(crate) fn b2_enabled(sh:&super::shape::Shape)->bool {
    if !super::shape::is_w16r3_profile(sh.profile) {return false;}
    #[cfg(test)] {return !b2_test_disabled();}
    #[cfg(not(test))] {true}
}
pub(crate) fn active_proof_plan(sh:&super::shape::Shape)->Vec<ProofSlotPlan> {
    if b2_enabled(sh) {return b2_proof_plan(sh);}
    let slots=sh.slots();let terms=sh.slot_terms();
    (0..sh.n_slots()).map(|s|ProofSlotPlan {members:vec![s],main:slots[s].0,ext:slots[s].1,degree:slots[s].2,terms:terms[s],kind:SLOT_KINDS[s]}).collect()
}
}
pub mod range16 {use super::layout::Lk;
pub(crate) fn lk_tag(width: u32) -> LkTag {
    if width == 8 {
        LkTag::U8
    } else {
        LkTag::Range(width)
    }
}
pub(crate) fn d78_rem_lookups(planes:&[usize],bits:u32,direct18:bool)->Vec<Lk> {
    if direct18 && bits==18 {
        assert_eq!(planes.len(),1,"D78 direct18 remainder allocation");
        vec![Lk::tagged(vec![(planes[0],1)],0,LkTag::Range(18))]
    } else {rem_lookups(planes,bits)}
}
pub(crate) fn rem_lookups(planes: &[usize], bits: u32) -> Vec<Lk> {
    assert_eq!(planes.len(), limbs_of(bits), "W16: a remainder's limb count");
    if bits <= 16 {
        vec![Lk::tagged(vec![(planes[0], 1)], 0, lk_tag(bits))]
    } else {
        vec![Lk::tagged(vec![(planes[0], 1)], 0, LkTag::Range(16)), Lk::tagged(vec![(planes[1], 1)], 0, lk_tag(bits - 16))]
    }
}
pub(crate) fn word16(plane: usize, bias: i64) -> Lk {
    Lk::tagged(vec![(plane, 1)], bias, LkTag::Range(16))
}
pub(crate) fn word24(word: usize, top: usize, bias: i64) -> [Lk; 2] {
    [Lk::tagged(vec![(word, 1), (top, -(1i64 << 16))], bias & 0xffff, LkTag::Range(16)), Lk::tagged(vec![(top, 1)], bias >> 16, LkTag::U8)]
}
pub(crate) fn direct(plane: usize, bits: u32) -> Lk {
    assert!(bits <= 16, "W16: a direct word wider than 16 bits");
    Lk::tagged(vec![(plane, 1)], 0, lk_tag(bits))
}
use super::accuracy_precision::{Stack,Precision};use super::layout::{LkTag,SH_ROPE};const SCORE255_ENTRIES:usize=255;
pub(crate) fn limbs_of(bits: u32) -> usize {
    assert!((1..=24).contains(&bits), "W16: a remainder window outside 1..=24 bits");
    if bits <= 16 {
        1
    } else {
        2
    }
}
pub(crate) fn d78_limbs_of(bits:u32,d78:bool)->usize {
    if d78 && bits==18 {1}else{limbs_of(bits)}
}
pub(crate) fn widths_d78(stack: Stack, p: &Precision, gate_shift: u32, wrho_s: u32,d78:bool) -> Vec<u32> {
    let h24 = stack == Stack::LowH24;
    let mut w = vec![16u32];
    let mut rem = |bits: u32,direct18:bool| {
        if bits <= 16 || (direct18 && bits==18) {
            w.push(bits);
        } else {
            w.push(16);
            w.push(bits - 16);
        }
    };
    // Dom::D: the four norm remainders (24 bits), the attention output's and
    // the down projection's remainders
    rem(24,false);
    rem(p.ao,false);
    rem(p.down,false);
    // Dom::Q and Dom::Kv
    for bits in [p.q, SH_ROPE, p.pv, p.k, p.v, SH_ROPE] {
        rem(bits,false);
    }
    // Dom::F: the gate, up and product remainders
    rem(gate_shift,d78);
    rem(p.up,false);
    rem(if h24 { 16 } else { 24 },false);
    // Dom::S (or Dom::Dd): the score remainder, the quotient, the division
    rem(p.score,d78);
    rem(p.f_p + 1,false);
    rem(wrho_s,false);
    w.retain(|&x| x != 8);
    w.sort_unstable();
    w.dedup();
    w
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) struct Fam {
    /// Ceiling log2 of the entry count; this is diagnostic/storage metadata.
    /// Membership, folding and support use the explicit tag and entries.
    pub width: u32,
    pub sub: usize,
    pub tag: LkTag,
    pub entries: usize,
}
impl Fam {
    pub(crate) fn label(self) -> String {
        match self.tag {
            LkTag::Range(w) => format!("R{w}"),
            LkTag::Score255 => "Score255".to_string(),
            LkTag::U8 => unreachable!("U8 keeps its existing native table"),
        }
    }
}
pub(crate) fn families(widths: &[u32], log_cols: usize) -> Vec<Fam> {
    widths.iter().map(|&width| Fam { width, sub: ((1usize << width) >> log_cols).max(1), tag:LkTag::Range(width), entries:1usize<<width }).collect()
}
pub(crate) fn families_d78(widths:&[u32],log_cols:usize,d78:bool)->Vec<Fam> {
    let mut out=families(widths,log_cols);
    if d78 {
        assert!(log_cols>=8,"C5 score family must fit in a regular row");
        out.push(Fam {width:8,sub:1,tag:LkTag::Score255,entries:SCORE255_ENTRIES});
    }
    out
}
pub(crate) fn sub_planes(fams: &[Fam]) -> Vec<(Fam, usize)> {
    fams.iter().flat_map(|f| (0..f.sub).map(move |s| (*f, s))).collect()
}
}
pub mod shape {use super::layout::*;
pub(crate) const W16R3_RUNG_H24: &str = "hashline-zk-mr1/private-block-rung-lh-t32-w16r3-d/1";
pub(crate) const W16R3_SHIELD_T128_H24: &str = "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16r3/1";
pub(crate) const W16R3_8B_T128_H24: &str = "hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r3/1";
struct Profile{profile:&'static str}const W16R3_PROFILES:[Profile;3]=[Profile{profile:W16R3_RUNG_H24},Profile{profile:W16R3_SHIELD_T128_H24},Profile{profile:W16R3_8B_T128_H24}];
pub(crate) fn is_w16r3_profile(profile: &str) -> bool {
    #[cfg(test)]
    if profile == W16R3_B3_RAGGED.profile { return true; }
    W16R3_PROFILES.iter().any(|s| s.profile == profile)
}
const LIMBS_ISQRT:usize=3;const U8_LEN:usize=256;
const BASE_DEGREE: [usize; MAX_SLOTS] = [3, 3, 3, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 3, 2, 2, 2, 4];
const INDICATOR_SLOT_DOMAIN: [(usize, Dom); 8] =
    [(SC_SS, Dom::D), (SC_SSM, Dom::D), (SC_RS, Dom::S), (SC_DZC, Dom::D), (SC_QZC, Dom::Q), (SC_KVZC, Dom::Kv), (SC_SZC, Dom::S), (SC_FZC, Dom::F)];
fn clog2(v: usize) -> usize {
    assert!(v > 0, "clog2 of zero");
    v.next_power_of_two().trailing_zeros() as usize
}

pub struct Shape{pub profile:&'static str,pub tokens:usize,pub width:usize,pub hidden:usize,pub q_heads:usize,pub kv_heads:usize,pub head_dim:usize,
 pub t_pad:usize,pub d_pad:usize,pub h_pad:usize,pub f_pad:usize,pub log_cols:usize,pub dd_cap:usize,pub norm_wrho:u32,pub wrho_s:u32,pub accuracy_gate_shift:u32,
 pub norm_tn:u32,pub sh_qkv:u32,pub sh_s:u32,pub sh_o:u32,pub sh_ao:u32,pub sh_g:u32,pub sh_h:u32,pub sh_z:u32}
impl Shape{
 pub fn accuracy_stack(&self)->super::accuracy_precision::Stack{super::accuracy_precision::Stack::LowH24}
 pub fn range16(&self)->bool{is_w16r3_profile(self.profile)}
 pub fn carries_pad_rule(&self)->bool{true}
}

impl Shape {
pub(crate) fn q_pad(&self) -> usize {
        self.h_pad * self.head_dim
    }
pub(crate) fn accuracy_base(&self) -> super::accuracy_precision::BaseShifts {
        super::accuracy_precision::BaseShifts { norm_tn:self.norm_tn,qkv:self.sh_qkv,score:self.sh_s,
            pv:self.sh_o,ao:self.sh_ao,gate:self.sh_g,up:0,product:self.sh_h,down:self.sh_z }
    }
pub(crate) fn accuracy_precision(&self) -> Result<super::accuracy_precision::Precision,String> {
        super::accuracy_precision::derive(self.accuracy_stack(),self.accuracy_base())
    }
pub(crate) fn range_families(&self) -> Vec<super::range16::Fam> {
        if !self.range16() {
            return Vec::new();
        }
        match self.accuracy_precision() {
            Ok(p) => super::range16::families_d78(&super::range16::widths_d78(self.accuracy_stack(), &p, self.accuracy_gate_shift, self.wrho_s,self.d78_bundle()), self.log_cols,self.d78_bundle()),
            Err(_) => Vec::new(),
        }
    }
fn w16_windows(&self) -> Option<(usize, usize, usize, usize, usize)> {
        if !self.range16() || !(17..=24).contains(&self.accuracy_gate_shift) || !(9..=24).contains(&self.wrho_s) {
            return None;
        }
        let p = self.accuracy_precision().ok()?;
        let l = super::range16::limbs_of;
        Some((l(p.ao), l(p.down), super::range16::d78_limbs_of(p.score,self.d78_bundle()), super::range16::d78_limbs_of(self.accuracy_gate_shift,self.d78_bundle()), l(self.wrho_s)))
    }
pub(crate) fn f_p(&self) -> u32 {
        if self.accuracy_stack()==super::accuracy_precision::Stack::Legacy {F_P} else {12}
    }
pub(crate) fn limbs_norm(&self) -> usize {
        if self.accuracy_stack()!=super::accuracy_precision::Stack::Legacy {3} else {self.norm_wrho.div_ceil(8) as usize}
    }
pub(crate) fn norm_top_is_full_byte(&self) -> bool {
        self.accuracy_stack()!=super::accuracy_precision::Stack::Legacy || self.norm_wrho == 8 * self.limbs_norm() as u32
    }
pub(crate) fn limbs_sigma_s(&self) -> usize {
        self.wrho_s.div_ceil(8) as usize
    }
pub(crate) fn limbs_p(&self) -> usize {
        (self.f_p() + 1).div_ceil(8) as usize
    }
pub(crate) fn natural_log(&self, dom: Dom) -> usize {
        match dom {
            Dom::T => clog2(self.t_pad),
            Dom::Ht => clog2(self.h_pad * self.t_pad),
            // sixteen packed limb sub-planes of `T`
            Dom::L => clog2(16 * self.t_pad),
            Dom::D => clog2(self.t_pad * self.d_pad),
            Dom::Q => clog2(self.t_pad * self.h_pad * self.head_dim),
            Dom::Kv => clog2(self.t_pad * self.kv_heads * self.head_dim),
            Dom::S => clog2(self.h_pad * self.t_pad * self.t_pad),
            Dom::F => clog2(self.t_pad * self.f_pad),
            Dom::Tab => clog2(U8_LEN),
            // NATIVE R9 (D30, B-4): the dictionary cube (h, t | k), `dd_cap`
            // slots per (h, t) row; a shape without a dictionary has no such
            // domain (a 1-entry placeholder, never laid out)
            Dom::Dd => clog2(self.h_pad * self.t_pad * self.dd_cap.max(1)),
        }
    }
pub(crate) fn true_size(&self, dom: Dom) -> usize {
        match dom {
            Dom::T => self.tokens,
            Dom::Ht => self.q_heads * self.tokens,
            Dom::L => 3 * LIMBS_ISQRT * self.tokens,
            Dom::D => self.tokens * self.width,
            Dom::Q => self.tokens * self.q_heads * self.head_dim,
            Dom::Kv => self.tokens * self.kv_heads * self.head_dim,
            Dom::S => self.q_heads * self.tokens * self.tokens,
            Dom::F => self.tokens * self.hidden,
            Dom::Tab => U8_LEN,
            Dom::Dd => self.q_heads * self.tokens * self.dd_cap.max(1),
        }
    }
pub(crate) fn log(&self, dom: Dom) -> usize {
        domain_log_at(self.natural_log(dom), dom.carries_h_planes(), self.log_cols)
    }
pub(crate) fn size(&self, dom: Dom) -> usize {
        1usize << self.log(dom)
    }
pub(crate) fn rows_of(&self, dom: Dom) -> usize {
        std::cmp::max(1, self.storage_size(dom) >> self.log_cols)
    }
pub(crate) fn pads(&self, dom: Dom) -> bool {
        self.size(dom) != self.true_size(dom)
    }
pub(crate) fn a_plane_doms(&self) -> Vec<Dom> {
        if self.accuracy_stack()!=super::accuracy_precision::Stack::Legacy {
            let h24=self.accuracy_stack()==super::accuracy_precision::Stack::LowH24;
            if let Some((ao,down,score,gate,ws))=self.w16_windows() {
                // W16 (D54): seven 16-bit words and four two-limb norm
                // remainders in D; three words and three one-limb remainders
                // in Q and in Kv; the score's words and remainder (and the
                // division unless the dictionary carries it) in S; the four
                // feed-forward words, the gate / up / product remainders and
                // the product's top limb in F; the range sub-planes in Tab
                let rh=if h24 {1} else {2};
                let mut v=vec![Dom::T;4];v.extend([Dom::Ht;2]);v.extend([Dom::L;2]);
                v.extend(vec![Dom::D;7+8+ao+down]);v.extend([Dom::Q;6]);v.extend([Dom::Kv;6]);
                v.extend(vec![Dom::S;if self.dd_cap>0 {4+score} else {4+score+2*ws}]);
                v.extend(vec![Dom::F;4+gate+1+usize::from(h24)+rh]);
                if self.dd_cap>0 {v.extend(vec![Dom::Dd;2+2*ws]);}
                v.extend(vec![Dom::Tab;3+super::range16::sub_planes(&self.range_families()).len()]);return v;
            }
            let mut v=vec![Dom::T;4];v.extend([Dom::Ht;2]);v.extend([Dom::L;2]);
            v.extend(vec![Dom::D;if h24 {39} else {38}]);v.extend([Dom::Q;14]);v.extend([Dom::Kv;14]);
            v.extend(vec![Dom::S;if self.dd_cap>0 {7} else {9+2*self.limbs_sigma_s()}]);v.extend([Dom::F;16]);
            if self.dd_cap>0 {v.extend(vec![Dom::Dd;4+2*self.limbs_sigma_s()]);}
            v.extend([Dom::Tab;3]);return v;
        }

        let ln = self.limbs_norm();
        let mut v = vec![Dom::T; 4];
        v.extend([Dom::Ht; 2]);
        v.extend([Dom::L; 2]);
        // Dom::D: x, its two limbs, y; norm_a's rho and sigma limbs; the
        // attention output and residual 1 with their limbs; norm_m's rho and
        // sigma limbs; z16, residual 2 and the down-projection remainder
        v.extend(vec![Dom::D; 4 + 2 * ln + 8 + 2 * ln + 7]);
        v.extend([Dom::Q; 7]);
        v.extend([Dom::Kv; 6]);
        if self.dd_cap > 0 {
            // NATIVE R9 (D30): a score entry keeps S8, RSL, ZSEL, E and P and
            // drops its own quotient / remainder limbs; the dictionary carries
            // them, per slot, with the quotient itself and the multiplicity —
            // committed in `A`, before every LogUp challenge (B-2), and BELOW
            // the three histograms (CHECK.md E-1)
            v.extend([Dom::S; 5]);
            v.extend([Dom::F; 11]);
            v.extend(vec![Dom::Dd; 2 + self.limbs_p() + 2 * self.limbs_sigma_s()]);
        } else {
            v.extend(vec![Dom::S; 5 + self.limbs_p() + 2 * self.limbs_sigma_s()]);
            v.extend([Dom::F; 11]);
        }
        v.extend([Dom::Tab; 3]);
        v
    }
pub(crate) fn lookups_per_position(&self, dom: Dom) -> usize {
        if self.accuracy_stack()!=super::accuracy_precision::Stack::Legacy {
            if let Some((ao,down,score,gate,ws))=self.w16_windows() {
                // W16: one query per 16-bit word and per remainder limb, two
                // for the 24-bit product word, two for the int8 score
                let h24=self.accuracy_stack()==super::accuracy_precision::Stack::LowH24;
                let rh=if h24 {1} else {2};
                return match dom {Dom::L=>2,Dom::D=>7+8+ao+down-usize::from(self.d78_bundle()),Dom::Q|Dom::Kv=>6,
                    Dom::F=>gate+1+1+(if h24 {2} else {1})+rh,
                    Dom::S=>{let sq=if self.d78_bundle(){1}else{2};if self.dd_cap>0 {sq+score} else {sq+score+1+2*ws}},
                    Dom::Dd if self.dd_cap>0=>1+2*ws,_=>0};
            }
            return match dom {Dom::L=>2,Dom::D=>if self.accuracy_stack()==super::accuracy_precision::Stack::LowH24 {34} else {33},
                Dom::Q|Dom::Kv|Dom::F=>14,Dom::S=>if self.dd_cap>0 {6} else {11+2*self.limbs_sigma_s()},
                Dom::Dd if self.dd_cap>0=>5+2*self.limbs_sigma_s(),_=>0};
        }

        let ln = self.limbs_norm();
        let top = usize::from(!self.norm_top_is_full_byte());
        // sym(y) + rho limbs (+ the scaled top) + sigma limbs (+ the scaled top)
        let per_norm = 2 + 2 * (ln + top);
        match dom {
            Dom::L => 2,
            // the two `x` limbs; norm_a; ao/a-limbs/ral/scaled(ral)/x1 limbs;
            // norm_m; the two `x2` limbs; the down-projection's four
            Dom::D => 2 + per_norm + 6 + per_norm + 2 + 4,
            Dom::F => 9,
            Dom::Q => 13,
            Dom::Kv => 12,
            // sym(s8); rsl + scaled; p limbs + scaled top; rho_s and sigma_s
            // limbs, each with a scaled top. NATIVE R9: on a DD profile the
            // last three groups move to the dictionary (D30)
            Dom::S if self.dd_cap > 0 => 2 + 2,
            Dom::S => 2 + 2 + (self.limbs_p() + 1) + 2 * (self.limbs_sigma_s() + 1),
            // NATIVE R9 (D30, B-1): at EVERY dictionary slot, the quotient's
            // limbs + scaled top and rho_s / sigma_s limbs, each with a scaled
            // top — today's division limbs, verbatim
            Dom::Dd if self.dd_cap > 0 => (self.limbs_p() + 1) + 2 * (self.limbs_sigma_s() + 1),
            Dom::T | Dom::Ht | Dom::Tab | Dom::Dd => 0,
        }
    }
pub(crate) fn d78_bundle(&self) -> bool { is_w16r3_profile(self.profile) }
pub(crate) fn functional_helper_paired(&self,dom:Dom)->bool {
        self.d78_bundle() && self.dd_cap==0 && matches!(dom,Dom::S|Dom::F)
            && self.lookups_per_position(dom)%2==1
    }
pub(crate) fn helpers(&self, dom: Dom) -> usize {
        self.lookups_per_position(dom).div_ceil(2)
    }
pub(crate) fn h_plane_doms(&self) -> Vec<Dom> {
        let mut v = vec![Dom::L; self.helpers(Dom::L)];
        v.extend(vec![Dom::D; self.helpers(Dom::D)]);
        v.extend(vec![Dom::Q; self.helpers(Dom::Q)]);
        v.extend(vec![Dom::Kv; self.helpers(Dom::Kv)]);
        // the `Dom::S` helpers plus the exponential pair's own helper
        // (NATIVE R9: plus, on a DD profile, the score entry's single tuple
        // helper into its row's dictionary)
        v.extend(vec![Dom::S; self.helpers(Dom::S) + usize::from(!self.functional_helper_paired(Dom::S)) + usize::from(self.dd_cap > 0)]);
        // the `Dom::F` helpers plus the activation pair's own helper
        v.extend(vec![Dom::F; self.helpers(Dom::F) + usize::from(!self.functional_helper_paired(Dom::F))]);
        // NATIVE R9 (D30): the dictionary's byte-lookup helpers and its TABLE
        // helper (which enters the value-0 sum claim with sign -1)
        if self.dd_cap > 0 {
            v.extend(vec![Dom::Dd; self.helpers(Dom::Dd) + 1]);
        }
        // the three table helpers and the zero-sum pair `u` (P-3 / P-6: `u`
        // stays the last plane, on `Dom::Tab`). W16: one table helper per
        // range sub-plane, between the three and `u`
        v.extend(vec![Dom::Tab; 4 + super::range16::sub_planes(&self.range_families()).len()]);
        v
    }
pub(crate) fn a_planes_on(&self, dom: Dom) -> usize {
        self.a_plane_doms().iter().filter(|d| **d == dom).count()
    }
pub(crate) fn claim_sites(&self) -> ([usize; MAX_SLOTS], [usize; MAX_SLOTS]) {
        let mut a = [0usize; MAX_SLOTS];
        let mut h = [0usize; MAX_SLOTS];
        a[SC_SS] = 1;
        a[SC_SSM] = 1;
        // the four `Dom::T` planes, plus nine limb sub-slices per norm
        a[SC_TZC] = 4 + 2 * (3 * LIMBS_ISQRT);
        a[SC_LZC] = self.a_planes_on(Dom::L);
        h[SC_LZC] = self.helpers(Dom::L);
        a[SC_RS] = 2;
        for s in [SC_QMM, SC_KMM, SC_VMM, SC_WO, SC_GMM, SC_UMM, SC_DMM] {
            a[s] = 1;
        }
        a[SC_SCORE] = 2;
        a[SC_PV] = 2;
        // + the two `Dom::T` denominators
        a[SC_DZC] = self.a_planes_on(Dom::D) + 2;
        h[SC_DZC] = self.helpers(Dom::D);
        // + the flipped RoPE partner
        a[SC_QZC] = self.a_planes_on(Dom::Q) + 1;
        h[SC_QZC] = self.helpers(Dom::Q);
        a[SC_KVZC] = self.a_planes_on(Dom::Kv) + 1;
        h[SC_KVZC] = self.helpers(Dom::Kv);
        // + A_MX and A_SUM; + H_SEXP (NATIVE R9: + the tuple helper on a DD
        // profile, whose `Dom::S` block is five planes)
        a[SC_SZC] = self.a_planes_on(Dom::S) + 2;
        h[SC_SZC] = self.helpers(Dom::S) + usize::from(!self.functional_helper_paired(Dom::S)) + usize::from(self.dd_cap > 0);
        // + H_FACT
        a[SC_FZC] = self.a_planes_on(Dom::F);
        h[SC_FZC] = self.helpers(Dom::F) + usize::from(!self.functional_helper_paired(Dom::F));
        // W16: one more multiplicity and table helper per range sub-plane
        let n_range = super::range16::sub_planes(&self.range_families()).len();
        a[SC_TAB] = 3 + n_range;
        h[SC_TAB] = 3 + n_range;
        h[SC_ZS] = 1;
        a[SC_IO_IN] = 1;
        a[SC_IO_OUT] = 1;
        // NATIVE R9 (D30): the dictionary zero-check — every `Dom::Dd` plane
        // on its own cube, plus `A_SUM` read on the leading (h, t) variables
        // (B-4: a claim site of this slot); its byte helpers plus the table
        // helper. Each plane is opened only at its own reserved site.
        if self.dd_cap > 0 {
            a[SC_DD] = self.a_planes_on(Dom::Dd) + 1;
            h[SC_DD] = self.helpers(Dom::Dd) + 1;
        }
        if let Some(parts) = super::b3_features::pieces(self) {
            a[SC_FZC] *= parts.len();
            h[SC_FZC] *= parts.len();
            a[SC_DMM] = parts.len();
        }
        (a, h)
    }
pub(crate) fn slot_terms(&self) -> [usize; MAX_SLOTS] {
        let (a, h) = self.claim_sites();
        let mut out = [0usize; MAX_SLOTS];
        for s in 0..self.n_slots() {
            out[s] = a[s] + h[s] + usize::from(s == SC_IO_IN || s == SC_IO_OUT);
        }
        out
    }
pub(crate) fn slots(&self) -> [(usize, usize, usize); MAX_SLOTS] {
        let cube = |s: usize| -> Option<Dom> {
            Some(match s {
                SC_DD => Dom::Dd,
                SC_SS | SC_SSM | SC_DZC | SC_IO_IN | SC_IO_OUT => Dom::D,
                SC_TZC => Dom::T,
                SC_LZC => Dom::L,
                SC_RS | SC_SZC => Dom::S,
                SC_QZC => Dom::Q,
                SC_KVZC => Dom::Kv,
                SC_FZC => Dom::F,
                SC_TAB | SC_ZS => Dom::Tab,
                _ => return None,
            })
        };
        // **STAGE 20, the fix of finding S19-F1.** The two BILINEAR slots also
        // sum over the key-value GROUP bits. Those bits are a coordinate of
        // BOTH private factors, and the multilinear extension of a product
        // that shares a variable is not the product of the extensions, so they
        // cannot be fixed on both sides; they are sumcheck variables with a
        // public `eq(r_g, .)` over them. `kv_heads == 1` gives `lkv == 0` and
        // the toy's schedule is untouched, byte for byte.
        let lkv = clog2(self.kv_heads);
        let inner = |s: usize| -> usize {
            match s {
                SC_QMM | SC_KMM | SC_VMM | SC_GMM | SC_UMM => clog2(self.d_pad),
                // NATIVE R12 (F2): `Wo` folds over the QUERY axis
                SC_WO => clog2(self.q_pad()),
                SC_SCORE => lkv + clog2(self.head_dim),
                SC_PV => lkv + clog2(self.t_pad),
                SC_DMM => clog2(self.f_pad),
                _ => unreachable!(),
            }
        };
        let mut out = [(0usize, 0usize, 0usize); MAX_SLOTS];
        for s in 0..self.n_slots() {
            let main = match cube(s) {
                Some(dom) => self.log(dom),
                None => inner(s),
            };
            // the PROFILE gate of finding S9-F1: the frozen toy profile
            // carries no pad machinery, so no toy degree can move
            let indicator = self.carries_pad_rule() && INDICATOR_SLOT_DOMAIN.iter().any(|(slot, dom)| *slot == s && self.pads(*dom));
            // the two bilinear matmuls mask two private factors, in extension
            // rounds 0 and 1; every other slot has one extension round
            let ext = if s == SC_SCORE || s == SC_PV { 2 } else { 1 };
            // STAGE 20: the group `eq` is a THIRD factor of the bilinear
            // slots' monomial, so their degree is 3 — and only when there is
            // more than one key-value head, so the toy keeps its 2 and its
            // transcript.
            let group_eq = (s == SC_SCORE || s == SC_PV) && lkv > 0;
            out[s] = (main, ext, BASE_DEGREE[s] + usize::from(indicator) + usize::from(group_eq));
        }
        if self.functional_helper_paired(Dom::S) { out[SC_SZC].2=out[SC_SZC].2.max(5); }
        if let Some(parts) = super::b3_features::pieces(self) {
            out[SC_FZC] = (parts[0].log, 1, 4);
        }
        out
    }
pub(crate) fn a_groups(&self) -> usize {
        let tzc = if self.natural_log(Dom::T) >= self.log_cols {
            // unreachable after validation (ruling S-6); equal to the arm
            // below on the refused family, never a panic
            1
        } else {
            let n = 1usize << self.log_cols;
            let mut offs: Vec<usize> = (0..3 * LIMBS_ISQRT).map(|k| (k * self.t_pad) % n).collect();
            offs.push(0);
            offs.sort_unstable();
            offs.dedup();
            offs.len()
        };
        // 01 SS, 01m SS, 08 limb, 07 row sums, 09Q, 09K, 09V, 12 Wo, 13G, 13U,
        // 13D, 14 F, TAB, IO-in, IO-out: one each
        // 10 score, 11 PV: two private factors each
        // 03 D, 04 Q, 05 KV, 06 softmax: the cube plus one off-cube plane
        // ZS: none of its own
        // NATIVE R9 (D30): the dictionary zero-check adds its own cube's
        // group and the off-cube `A_SUM` group
        tzc + 15 + 2 * 2 + 4 * 2 + if self.dd_cap > 0 { 2 } else { 0 } - if super::layout::b2_enabled(self) {5-super::layout::zero_batch_groups(self).len()} else {0}
            + if super::b3_features::pieces(self).is_some() {2} else {0}
    }
pub(crate) fn h_groups(&self) -> usize {
        // NATIVE R9: + the dictionary zero-check's helpers (one group)
        8 + 1 + usize::from(self.dd_cap > 0) - if super::layout::b2_enabled(self) {3-super::layout::zero_batch_groups(self).iter().filter(|g|g.members.iter().any(|s|[SC_DZC,SC_QZC,SC_SZC].contains(s))).count()} else {0}
    }
pub(crate) fn n_slots(&self) -> usize {
        N_SLOTS + usize::from(self.dd_cap > 0)
    }
pub(crate) fn m_rows(&self) -> usize {
        2 * super::layout::active_proof_plan(self).len() + 4
    }
pub(crate) fn n_functionals(&self) -> usize {
        N_FUNCTIONALS + if self.dd_cap > 0 { 2 } else { 0 } - if super::layout::b2_enabled(self) {2*(5-super::layout::zero_batch_groups(self).len())} else {0}
    }
pub fn windows(&self)->Vec<usize>{let(a,b,c,d,e)=self.w16_windows().unwrap();vec![a,b,c,d,e]}
}
}
pub mod b3_features {use crate::field::Fp2;impl FeaturePiece {
    pub fn weight(&self, feature_point: &[Fp2]) -> Fp2 {
        assert!(feature_point.len() >= self.prefix_len);
        (0..self.prefix_len).fold(Fp2::ONE, |w, j| {
            let r = feature_point[j];
            w.mul(if (self.prefix >> (self.prefix_len-1-j)) & 1 == 1 {r} else {Fp2::ONE.sub(r)})
        })
    }

    pub fn restricted_point(&self, point: &[Fp2], token_log: usize) -> Vec<Fp2> {
        assert!(point.len() >= token_log+self.prefix_len);
        point[..token_log].iter().chain(&point[token_log+self.prefix_len..]).copied().collect()
    }
}use super::{shape::Shape,layout::Dom};
#[derive(Clone,Copy,Debug)]
pub(crate) struct FeaturePiece {
    pub first_feature: usize,
    pub features: usize,
    pub word_offset: usize,
    pub words: usize,
    pub log: usize,
    pub prefix: usize,
    pub prefix_len: usize,
}
pub(crate) fn pieces(sh: &Shape) -> Option<[FeaturePiece;3]> {
    if !super::shape::is_w16r3_profile(sh.profile) || !sh.tokens.is_power_of_two()
        || sh.tokens != sh.t_pad || sh.f_pad < 8 || sh.hidden != 7*(sh.f_pad/8)
        || sh.tokens*(sh.f_pad/8) < 1usize << sh.log_cols {
        return None;
    }
    #[cfg(test)]
    if test_disabled() {return None;}
    let fp=sh.f_pad;
    let make=|first,features,prefix,prefix_len| FeaturePiece {
        first_feature:first,features,word_offset:sh.tokens*first,
        words:sh.tokens*features,log:(sh.tokens*features).trailing_zeros() as usize,
        prefix,prefix_len,
    };
    Some([make(0,fp/2,0,1),make(fp/2,fp/4,2,2),make(3*fp/4,fp/8,6,3)])
}
impl Shape {    pub(crate) fn storage_size(&self, dom: Dom) -> usize {
        if dom == Dom::F && pieces(self).is_some() {self.tokens*self.hidden}
        else {self.size(dom)}
    }}
}
pub mod accuracy_layout {
use super::accuracy_precision::{Precision, Stack};
use super::layout::*;
use super::range16::Fam;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub(crate) enum Limbs {
    X, Y, Nr, Ns, Ao, Rao, X1, Ym, Mr, Ms, Z, Rd, X2,
    Q, Rq, Qr, Rqr, O, Ro, K, Rk, V, Rv, Kr, Rkr,
    Rs, P, Sr, Sg, Rg, Up, Ru, H, Rh,
}
const GROUPS: usize = Limbs::Rh as usize + 1;

pub(crate) struct AccuracyIds {
    pub(crate) map: Vec<usize>,
    pub(crate) doms: Vec<Dom>,
    groups: [(usize, usize); GROUPS],
    pub(crate) names: Vec<String>,
    pub(crate) pdict: usize,
    pub(crate) mdd: usize,
    /// W16: the 16-bit limb layout (`new_w16`); false on every R13 allocation
    pub(crate) w16: bool,
    pub(crate) d78: bool,
    /// W16: the range families, in tag order, and the first of their `Dom::Tab`
    /// sub-planes (`usize::MAX` and empty on R13)
    pub(crate) fams: Vec<Fam>,
    pub(crate) first_range: usize,
}

impl AccuracyIds {
    fn word(&mut self, dom: Dom, old: usize, name: &str) -> usize {
        let index = self.doms.len();
        if old != usize::MAX { self.map[old] = index; }
        self.doms.push(dom);
        self.names.push(name.to_string());
        index
    }
    fn group(&mut self, dom: Dom, role: Limbs, name: &str, count: usize, old: usize, old_count: usize) {
        let first = self.doms.len();
        self.groups[role as usize] = (first, count);
        for k in 0..count {
            let label=if count==1 {name.to_string()} else {format!("{name}{k}")};
            self.word(dom, if k < old_count {old+k} else {usize::MAX}, &label);
        }
    }
    fn empty() -> Self {
        Self { map: vec![usize::MAX; N_A], doms: Vec::new(), groups: [(usize::MAX,0); GROUPS],
            names: Vec::new(), pdict: usize::MAX, mdd: usize::MAX, w16: false, d78: false, fams: Vec::new(), first_range: usize::MAX }
    }
    pub(crate) fn new(stack: Stack, dd: bool, ls: usize) -> Result<Self, String> {
        if stack == Stack::Legacy || !(2..=3).contains(&ls) {
            return Err("R13 planes require an explicit LOW stack and two/three softmax remainder limbs".into());
        }
        let h24 = stack == Stack::LowH24;
        let mut x = Self::empty();
        for (id,name) in [(A_D,"D"),(A_DSQ,"DSQ"),(A_DM,"DM"),(A_DSQM,"DSQM")] {x.word(Dom::T,id,name);}
        x.word(Dom::Ht,A_MX,"MX"); x.word(Dom::Ht,A_SUM,"SUM");
        x.word(Dom::L,A_LIMB,"LIMB"); x.word(Dom::L,A_LIMBM,"LIMBM");
        x.word(Dom::D,A_X,"X"); x.group(Dom::D,Limbs::X,"XL",2,A_XL0,2);
        x.word(Dom::D,A_Y,"Y"); x.group(Dom::D,Limbs::Y,"YL",2,usize::MAX,0);
        x.group(Dom::D,Limbs::Nr,"NR",3,A_NR0,LN_TOY); x.group(Dom::D,Limbs::Ns,"NS",3,A_NS0,LN_TOY);
        x.word(Dom::D,A_AO,"AO"); x.group(Dom::D,Limbs::Ao,"AL",2,A_AL0,2);
        x.group(Dom::D,Limbs::Rao,"RAL",3,A_RAL,1);
        x.word(Dom::D,A_X1,"X1"); x.group(Dom::D,Limbs::X1,"X1L",2,A_X1L0,2);
        x.word(Dom::D,A_YM,"YM"); x.group(Dom::D,Limbs::Ym,"YML",2,usize::MAX,0);
        x.group(Dom::D,Limbs::Mr,"MR",3,A_MR0,LN_TOY); x.group(Dom::D,Limbs::Ms,"MS",3,A_MS0,LN_TOY);
        x.word(Dom::D,A_Z16,"Z"); x.group(Dom::D,Limbs::Z,"ZL",2,A_ZL0,2);
        x.group(Dom::D,Limbs::Rd,"RDL",if h24 {3} else {2},A_RDL,1);
        x.word(Dom::D,A_X2,"X2"); x.group(Dom::D,Limbs::X2,"X2L",2,A_X2L0,2);
        x.word(Dom::Q,A_Q8,"Q"); x.group(Dom::Q,Limbs::Q,"QL",2,usize::MAX,0);
        x.group(Dom::Q,Limbs::Rq,"RQL",2,A_RQL,1);
        x.word(Dom::Q,A_QR8,"QR"); x.group(Dom::Q,Limbs::Qr,"QRL",2,usize::MAX,0);
        x.group(Dom::Q,Limbs::Rqr,"RQRL",1,A_RQRL,1);
        x.word(Dom::Q,A_O8,"O"); x.group(Dom::Q,Limbs::O,"OL",2,usize::MAX,0);
        x.group(Dom::Q,Limbs::Ro,"RO",2,A_RO0,2);
        x.word(Dom::Kv,A_K8,"K"); x.group(Dom::Kv,Limbs::K,"KL",2,usize::MAX,0);
        x.group(Dom::Kv,Limbs::Rk,"RKL",2,A_RKL,1);
        x.word(Dom::Kv,A_V8,"V"); x.group(Dom::Kv,Limbs::V,"VL",2,usize::MAX,0);
        x.group(Dom::Kv,Limbs::Rv,"RVL",2,A_RVL,1);
        x.word(Dom::Kv,A_KR8,"KR"); x.group(Dom::Kv,Limbs::Kr,"KRL",2,usize::MAX,0);
        x.group(Dom::Kv,Limbs::Rkr,"RKRL",1,A_RKRL,1);
        x.word(Dom::S,A_S8,"S"); x.group(Dom::S,Limbs::Rs,"RSL",3,A_RSL,1);
        x.word(Dom::S,A_ZSEL,"ZSEL"); x.word(Dom::S,A_E,"E"); x.word(Dom::S,A_P,"P");
        if !dd { x.division(Dom::S,ls); }
        x.word(Dom::F,A_G8,"G"); x.group(Dom::F,Limbs::Rg,"RGL",3,A_RGL,1);
        x.word(Dom::F,A_A16,"A_SCALED"); x.word(Dom::F,A_U16,"U"); x.group(Dom::F,Limbs::Up,"UL",2,A_UL0,2);
        x.group(Dom::F,Limbs::Ru,"RU",2,usize::MAX,0);
        x.word(Dom::F,A_H16,"H"); x.group(Dom::F,Limbs::H,"HL",if h24 {3} else {2},A_HL0,2);
        x.group(Dom::F,Limbs::Rh,"RH",if h24 {2} else {3},A_RH0,2);
        if dd {
            x.pdict=x.word(Dom::Dd,usize::MAX,"PDICT"); x.division(Dom::Dd,ls);
            x.mdd=x.word(Dom::Dd,usize::MAX,"MDD");
        }
        x.word(Dom::Tab,A_MU8,"MU8"); x.word(Dom::Tab,A_MEXP,"MEXP"); x.word(Dom::Tab,A_MACT,"MACT");
        let absent=[A_NR0+3,A_NS0+3,A_MR0+3,A_MS0+3];
        if x.map.iter().enumerate().any(|(id,&p)| (p==usize::MAX)!=absent.contains(&id)) {
            return Err("R13 planes: a legacy role was lost or an absent norm limb was aliased".into());
        }
        if x.groups.iter().any(|&(first,len)| first==usize::MAX || len==0) {
            return Err("R13 planes: a limb role has no allocation".into());
        }
        Ok(x)
    }

    /// **W16 (D54): the R13 roles at 16-bit limbs.** The 16-bit words have no
    /// limb plane (each is looked up directly as `word + 32768`); a remainder
    /// of `b` bits has `range16::limbs_of(b)` planes; the 24-bit product word
    /// keeps one committed top limb. No legacy LIMB id is mapped, so legacy
    /// code that reads a byte limb by its toy id cannot silently read a 16-bit
    /// one. The range families are collected from this allocation's own
    /// lookups and must equal the shape's independently counted set.
    pub(crate) fn new_w16(stack: Stack, dd: bool, p: &Precision, gate_shift: u32, wrho_s: u32, log_cols: usize) -> Result<Self, String> {
        Self::new_w16_d78(stack,dd,p,gate_shift,wrho_s,log_cols,false)
    }

    pub(crate) fn new_w16_d78(stack: Stack, dd: bool, p: &Precision, gate_shift: u32, wrho_s: u32, log_cols: usize,d78:bool) -> Result<Self, String> {
        use super::range16::{families_d78, limbs_of, sub_planes, widths_d78, d78_limbs_of};
        if stack == Stack::Legacy || p.stack != stack || !(9..=24).contains(&wrho_s) || !(17..=24).contains(&gate_shift) {
            return Err("W16 planes require an explicit LOW stack, its precision, a softmax window in 9..=24 and a gate shift in 17..=24".into());
        }
        let h24 = stack == Stack::LowH24;
        let none = usize::MAX;
        let mut x = Self::empty();
        x.w16 = true;
        x.d78 = d78;
        for (id,name) in [(A_D,"D"),(A_DSQ,"DSQ"),(A_DM,"DM"),(A_DSQM,"DSQM")] {x.word(Dom::T,id,name);}
        x.word(Dom::Ht,A_MX,"MX"); x.word(Dom::Ht,A_SUM,"SUM");
        x.word(Dom::L,A_LIMB,"LIMB"); x.word(Dom::L,A_LIMBM,"LIMBM");
        x.word(Dom::D,A_X,"X"); x.group(Dom::D,Limbs::X,"XL",0,none,0);
        x.word(Dom::D,A_Y,"Y"); x.group(Dom::D,Limbs::Y,"YL",0,none,0);
        x.group(Dom::D,Limbs::Nr,"NR",2,none,0); x.group(Dom::D,Limbs::Ns,"NS",2,none,0);
        x.word(Dom::D,A_AO,"AO"); x.group(Dom::D,Limbs::Ao,"AL",0,none,0);
        x.group(Dom::D,Limbs::Rao,"RAL",limbs_of(p.ao),none,0);
        x.word(Dom::D,A_X1,"X1"); x.group(Dom::D,Limbs::X1,"X1L",0,none,0);
        x.word(Dom::D,A_YM,"YM"); x.group(Dom::D,Limbs::Ym,"YML",0,none,0);
        x.group(Dom::D,Limbs::Mr,"MR",2,none,0); x.group(Dom::D,Limbs::Ms,"MS",2,none,0);
        x.word(Dom::D,A_Z16,"Z"); x.group(Dom::D,Limbs::Z,"ZL",0,none,0);
        x.group(Dom::D,Limbs::Rd,"RDL",limbs_of(p.down),none,0);
        x.word(Dom::D,A_X2,"X2"); x.group(Dom::D,Limbs::X2,"X2L",0,none,0);
        x.word(Dom::Q,A_Q8,"Q"); x.group(Dom::Q,Limbs::Q,"QL",0,none,0);
        x.group(Dom::Q,Limbs::Rq,"RQL",limbs_of(p.q),none,0);
        x.word(Dom::Q,A_QR8,"QR"); x.group(Dom::Q,Limbs::Qr,"QRL",0,none,0);
        x.group(Dom::Q,Limbs::Rqr,"RQRL",limbs_of(SH_ROPE),none,0);
        x.word(Dom::Q,A_O8,"O"); x.group(Dom::Q,Limbs::O,"OL",0,none,0);
        x.group(Dom::Q,Limbs::Ro,"RO",limbs_of(p.pv),none,0);
        x.word(Dom::Kv,A_K8,"K"); x.group(Dom::Kv,Limbs::K,"KL",0,none,0);
        x.group(Dom::Kv,Limbs::Rk,"RKL",limbs_of(p.k),none,0);
        x.word(Dom::Kv,A_V8,"V"); x.group(Dom::Kv,Limbs::V,"VL",0,none,0);
        x.group(Dom::Kv,Limbs::Rv,"RVL",limbs_of(p.v),none,0);
        x.word(Dom::Kv,A_KR8,"KR"); x.group(Dom::Kv,Limbs::Kr,"KRL",0,none,0);
        x.group(Dom::Kv,Limbs::Rkr,"RKRL",limbs_of(SH_ROPE),none,0);
        x.word(Dom::S,A_S8,"S"); x.group(Dom::S,Limbs::Rs,"RSL",d78_limbs_of(p.score,d78),none,0);
        x.word(Dom::S,A_ZSEL,"ZSEL"); x.word(Dom::S,A_E,"E"); x.word(Dom::S,A_P,"P");
        if !dd { x.division_w16(Dom::S,limbs_of(wrho_s)); }
        x.word(Dom::F,A_G8,"G"); x.group(Dom::F,Limbs::Rg,"RGL",d78_limbs_of(gate_shift,d78),none,0);
        x.word(Dom::F,A_A16,"A_SCALED"); x.word(Dom::F,A_U16,"U"); x.group(Dom::F,Limbs::Up,"UL",0,none,0);
        x.group(Dom::F,Limbs::Ru,"RU",limbs_of(p.up),none,0);
        x.word(Dom::F,A_H16,"H"); x.group(Dom::F,Limbs::H,"HT",usize::from(h24),none,0);
        x.group(Dom::F,Limbs::Rh,"RH",limbs_of(if h24 {16} else {24}),none,0);
        if dd {
            x.pdict=x.word(Dom::Dd,none,"PDICT"); x.division_w16(Dom::Dd,limbs_of(wrho_s));
            x.mdd=x.word(Dom::Dd,none,"MDD");
        }
        x.word(Dom::Tab,A_MU8,"MU8"); x.word(Dom::Tab,A_MEXP,"MEXP"); x.word(Dom::Tab,A_MACT,"MACT");
        if x.groups.iter().any(|&(first,_)| first==usize::MAX) {
            return Err("W16 planes: a limb role has no allocation".into());
        }
        // exactly the legacy WORD ids are mapped; no legacy limb id is
        let words=[A_D,A_DSQ,A_DM,A_DSQM,A_MX,A_SUM,A_LIMB,A_LIMBM,A_X,A_Y,A_AO,A_X1,A_YM,A_Z16,A_X2,
            A_Q8,A_QR8,A_O8,A_K8,A_V8,A_KR8,A_S8,A_ZSEL,A_E,A_P,A_G8,A_A16,A_U16,A_H16,A_MU8,A_MEXP,A_MACT];
        if x.map.iter().enumerate().any(|(id,&p)| (p!=usize::MAX)!=words.contains(&id)) {
            return Err("W16 planes: a legacy limb id was mapped or a word id was lost".into());
        }
        let mut seen=Vec::new();
        for dom in [Dom::L,Dom::D,Dom::Q,Dom::Kv,Dom::S,Dom::F,Dom::Dd] {
            if dom==Dom::Dd && !dd {continue;}
            for l in x.lookups_w16(dom,p,gate_shift,wrho_s)? {
                if let LkTag::Range(w)=l.tag {seen.push(w);}
            }
        }
        seen.sort_unstable(); seen.dedup();
        if seen!=widths_d78(stack,p,gate_shift,wrho_s,d78) {
            return Err("W16 planes: the lookups' range widths differ from the independently counted set".into());
        }
        x.fams=families_d78(&seen,log_cols,d78);
        x.first_range=x.doms.len();
        for (f,s) in sub_planes(&x.fams) {x.word(Dom::Tab,none,&format!("{}_{s}",f.label()));}
        Ok(x)
    }
    fn division(&mut self, dom: Dom, ls: usize) {
        self.group(dom,Limbs::P,"PL",2,A_PL0,LP_TOY);
        self.group(dom,Limbs::Sr,"SR",ls,A_SR0,LS_TOY);
        self.group(dom,Limbs::Sg,"SG",ls,A_SG0,LS_TOY);
    }
    fn division_w16(&mut self, dom: Dom, n: usize) {
        self.group(dom,Limbs::P,"PL",0,usize::MAX,0);
        self.group(dom,Limbs::Sr,"SR",n,usize::MAX,0);
        self.group(dom,Limbs::Sg,"SG",n,usize::MAX,0);
    }
    pub(crate) fn limb(&self, group: Limbs, k: usize) -> usize {
        let (first,len)=self.groups[group as usize];
        assert!(k<len,"R13 limb role out of bounds: {group:?}[{k}] of {len}");
        first+k
    }
    pub(crate) fn count(&self, group: Limbs) -> usize {self.groups[group as usize].1}
    pub(crate) fn direct_remainder_bits(&self,role:Limbs)->Option<u32> {
        if self.d78 && matches!(role,Limbs::Rg|Limbs::Rs) && self.count(role)==1 {Some(18)}else{None}
    }
    /// every plane of a limb role, low limb first
    pub(crate) fn planes(&self, group: Limbs) -> Vec<usize> {(0..self.count(group)).map(|k| self.limb(group,k)).collect()}
    /// W16: every range sub-plane, in plane order: `(family, sub-plane, A plane id)`
    pub(crate) fn range_planes(&self) -> Vec<(Fam, usize, usize)> {
        super::range16::sub_planes(&self.fams).into_iter().enumerate().map(|(j,(f,s))| (f,s,self.first_range+j)).collect()
    }
    /// W16: the family of a range sub-plane (`None` for every other plane)
    pub(crate) fn range_fam_of(&self, plane: usize) -> Option<Fam> {
        if !self.w16 || plane<self.first_range {return None;}
        super::range16::sub_planes(&self.fams).get(plane-self.first_range).map(|(f,_)| *f)
    }

    /// Emit byte and exact top-bit pins from the allocated roles. All word
    /// decompositions are checked by the host relations; these lookups pin
    /// only the declared limb ranges. ACT separately pins the int12 gate.
    /// (W16: dispatches to [`AccuracyIds::lookups_w16`].)
    pub(crate) fn lookups(&self, dom: Dom, p: &Precision, gate_shift: u32, wrho_s: u32) -> Result<Vec<Lk>,String> {
        if self.w16 {return self.lookups_w16(dom,p,gate_shift,wrho_s);}
        let ls=self.count(Limbs::Sr);
        if p.stack==Stack::Legacy || p.f_p!=12 || p.product_bits!=if self.count(Limbs::H)==3 {24} else {16}
            || !(9..=24).contains(&wrho_s) || wrho_s.div_ceil(8) as usize!=ls {
            return Err("R13 lookups: precision or softmax context mismatch".into());
        }
        let mut v=Vec::new();
        let mut bytes=|g:Limbs,bits:Option<u32>| -> Result<(),String> {
            let count=self.count(g);
            for k in 0..count {v.push(Lk::u8(vec![(self.limb(g,k),1)],0));}
            if let Some(bits)=bits {
                if bits==0 || bits>8*count as u32 || bits<=8*(count as u32-1) {
                    return Err(format!("R13 lookups: {g:?} shift does not fit its counted limb window"));
                }
                v.push(Lk::u8(vec![(self.limb(g,count-1),1i64<<(8*count as u32-bits))],0));
            }
            Ok(())
        };
        match dom {
            Dom::L => {
                v.push(Lk::u8(vec![(self.map[A_LIMB],1)],0));
                v.push(Lk::u8(vec![(self.map[A_LIMBM],1)],0));
            }
            Dom::D => {
                bytes(Limbs::X,None)?; bytes(Limbs::Y,None)?;
                bytes(Limbs::Nr,None)?; bytes(Limbs::Ns,None)?;
                bytes(Limbs::Ao,None)?; bytes(Limbs::Rao,Some(p.ao))?; bytes(Limbs::X1,None)?;
                bytes(Limbs::Ym,None)?; bytes(Limbs::Mr,None)?; bytes(Limbs::Ms,None)?;
                bytes(Limbs::Z,None)?; bytes(Limbs::Rd,Some(p.down))?; bytes(Limbs::X2,None)?;
            }
            Dom::Q => {
                bytes(Limbs::Q,None)?; bytes(Limbs::Rq,Some(p.q))?;
                bytes(Limbs::Qr,None)?; bytes(Limbs::Rqr,Some(SH_ROPE))?;
                bytes(Limbs::O,None)?; bytes(Limbs::Ro,Some(p.pv))?;
            }
            Dom::Kv => {
                bytes(Limbs::K,None)?; bytes(Limbs::Rk,Some(p.k))?;
                bytes(Limbs::V,None)?; bytes(Limbs::Rv,Some(p.v))?;
                bytes(Limbs::Kr,None)?; bytes(Limbs::Rkr,Some(SH_ROPE))?;
            }
            Dom::F => {
                bytes(Limbs::Rg,Some(gate_shift))?; bytes(Limbs::Up,None)?;
                bytes(Limbs::Ru,Some(p.up))?; bytes(Limbs::H,None)?; bytes(Limbs::Rh,None)?;
            }
            Dom::S|Dom::Dd => {
                if dom==Dom::S {bytes(Limbs::Rs,Some(p.score))?;}
                let division_dom=if self.pdict==usize::MAX {Dom::S} else {Dom::Dd};
                if dom==division_dom {
                    bytes(Limbs::P,Some(p.f_p+1))?; bytes(Limbs::Sr,Some(wrho_s))?; bytes(Limbs::Sg,Some(wrho_s))?;
                }
                if dom==Dom::S {
                    v.insert(0,Lk::u8(vec![(self.map[A_S8],-1)],127));
                    v.insert(0,Lk::u8(vec![(self.map[A_S8],1)],127));
                }
            }
            Dom::T|Dom::Ht|Dom::Tab => {}
        }
        if v.iter().flat_map(|l| &l.terms).any(|&(id,_)| id>=self.doms.len() || self.doms[id]!=dom) {
            return Err("R13 lookups: a lookup references an absent or cross-domain plane".into());
        }
        Ok(v)
    }

    /// **W16 (D54): the lookups of one domain at 16-bit limbs**, in plane
    /// order (helper `k` covers lookups `2k, 2k + 1`). Each 16-bit word is one
    /// width-16 query on `word + 32768`; each remainder is one query per limb
    /// at its own width (`range16::rem_lookups`); the 24-bit product word is a
    /// low expression and a top byte (`range16::word24`); the softmax quotient
    /// is one width-13 query on the word; the int8 score keeps its two
    /// symmetric byte queries; the isqrt limbs stay bytes.
    pub(crate) fn lookups_w16(&self, dom: Dom, p: &Precision, gate_shift: u32, wrho_s: u32) -> Result<Vec<Lk>,String> {
        use super::range16::{direct, word16, word24};
        if !self.w16 || p.f_p!=12 || p.product_bits!=if p.stack==Stack::LowH24 {24} else {16} {
            return Err("W16 lookups: a W16 allocation and its precision are required".into());
        }
        let h24=p.stack==Stack::LowH24;
        let mut v=Vec::new();
        let rem=|v:&mut Vec<Lk>,g:Limbs,bits:u32| v.extend(super::range16::d78_rem_lookups(&self.planes(g),bits,self.d78 && matches!(g,Limbs::Rg|Limbs::Rs)));
        let w=|v:&mut Vec<Lk>,old:usize| v.push(word16(self.map[old],32768));
        match dom {
            Dom::L => {
                v.push(Lk::u8(vec![(self.map[A_LIMB],1)],0));
                v.push(Lk::u8(vec![(self.map[A_LIMBM],1)],0));
            }
            Dom::D => {
                if !self.d78 {w(&mut v,A_X);} w(&mut v,A_Y);
                rem(&mut v,Limbs::Nr,24); rem(&mut v,Limbs::Ns,24);
                w(&mut v,A_AO); rem(&mut v,Limbs::Rao,p.ao); w(&mut v,A_X1);
                w(&mut v,A_YM); rem(&mut v,Limbs::Mr,24); rem(&mut v,Limbs::Ms,24);
                w(&mut v,A_Z16); rem(&mut v,Limbs::Rd,p.down); w(&mut v,A_X2);
            }
            Dom::Q => {
                w(&mut v,A_Q8); rem(&mut v,Limbs::Rq,p.q);
                w(&mut v,A_QR8); rem(&mut v,Limbs::Rqr,SH_ROPE);
                w(&mut v,A_O8); rem(&mut v,Limbs::Ro,p.pv);
            }
            Dom::Kv => {
                w(&mut v,A_K8); rem(&mut v,Limbs::Rk,p.k);
                w(&mut v,A_V8); rem(&mut v,Limbs::Rv,p.v);
                w(&mut v,A_KR8); rem(&mut v,Limbs::Rkr,SH_ROPE);
            }
            Dom::F => {
                rem(&mut v,Limbs::Rg,gate_shift); w(&mut v,A_U16); rem(&mut v,Limbs::Ru,p.up);
                if h24 {v.extend(word24(self.map[A_H16],self.limb(Limbs::H,0),1i64<<(p.product_bits-1)));}
                else {v.push(word16(self.map[A_H16],1i64<<(p.product_bits-1)));}
                rem(&mut v,Limbs::Rh,if h24 {16} else {24});
            }
            Dom::S|Dom::Dd => {
                if dom==Dom::S {
                    if self.d78 {v.push(Lk::tagged(vec![(self.map[A_S8],1)],127,LkTag::Score255));}
                    else {
                        v.push(Lk::u8(vec![(self.map[A_S8],1)],127));
                        v.push(Lk::u8(vec![(self.map[A_S8],-1)],127));
                    }
                    rem(&mut v,Limbs::Rs,p.score);
                }
                let division_dom=if self.pdict==usize::MAX {Dom::S} else {Dom::Dd};
                if dom==division_dom {
                    let quotient=if dom==Dom::S {self.map[A_P]} else {self.pdict};
                    v.push(direct(quotient,p.f_p+1)); rem(&mut v,Limbs::Sr,wrho_s); rem(&mut v,Limbs::Sg,wrho_s);
                }
            }
            Dom::T|Dom::Ht|Dom::Tab => {}
        }
        if v.iter().flat_map(|l| &l.terms).any(|&(id,_)| id>=self.doms.len() || self.doms[id]!=dom) {
            return Err("W16 lookups: a lookup references an absent or cross-domain plane".into());
        }
        Ok(v)
    }
}


}
pub mod plane_index {
use super::layout::*;use super::shape::Shape;use std::io::Write;
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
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
pub(super) struct PlaneIndex {
    pub a: Vec<APlane>,
    pub h: Vec<HPlane>,
    pub slots: Vec<Vec<Ref>>,
    pub a_data_rows: usize,
    pub h_data_rows: usize,
    pub cols: usize,
}
type Seg=(&'static str,bool,usize,Dom);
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
fn expand(segs: &[Seg]) -> Vec<(String, Dom)> {
    let mut out = Vec::new();
    for (name, indexed, len, dom) in segs {
        for k in 0..*len {
            out.push((if *indexed { format!("{name}{k}") } else { (*name).to_string() }, *dom));
        }
    }
    out
}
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
impl PlaneIndex {    fn name_of(&self, r: Ref) -> &str {
        match r {
            Ref::A(p) => &self.a[p].name,
            Ref::H(p) => &self.h[p].name,
            Ref::In => "IO_IN",
            Ref::Out => "IO_OUT",
        }
    }}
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

}
impl shape::Shape {pub fn hash_tag(&self) {}}
pub fn render_index(sh:&shape::Shape)->String{let lay=layout::Layout::metadata(sh);let index=plane_index::build_d78(&lay).unwrap();let bytes=index.render_d78(&lay).unwrap();format!("{{{}}}",String::from_utf8(bytes).unwrap())}
pub mod argument {
use super::layout::*;use super::shape::Shape;use crate::field::Fp2;use std::io::Write;
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Cm {
    A = 0,
    H = 1,
    In = 2,
    Out = 3,
}
#[derive(Clone,Debug)]
pub(crate) enum Coord {
    Rho(usize),
    /// `1 - rho_k` (the RoPE partner half)
    Flip(usize),
    Fixed(Fp2),
}
#[derive(Clone)]
pub(crate) struct Priv {
    pub cm: Cm,
    /// (element offset, coefficient): one slice for A, (re, 1) and (im, u) for H
    pub slices: Vec<(usize, Fp2)>,
    pub log: usize,
    pub coords: Vec<Coord>,
    /// the site's reserved pair is rows (mask_row, mask_row + 1)
    pub mask_row: usize,
    /// the extension round that masks this table (the bilinear slots have two)
    pub ext_round: usize,
    /// One virtual factor, bound through separately masked restricted claims.
    pub fanout: Option<PrivateFanout>,
}
#[derive(Clone)]
pub(crate) struct PrivateFanout {
    pub parts: Vec<Priv>,
    pub prefixes: Vec<super::b3_features::FeaturePiece>,
    pub feature_start: usize,
    pub feature_log: usize,
}
impl Priv {
    fn parts(&self) -> &[Priv] {
        self.fanout.as_ref().map(|f|f.parts.as_slice()).unwrap_or_else(||std::slice::from_ref(self))
    }
    fn part_weights(&self, rho: &[Fp2]) -> Vec<Fp2> {
        match &self.fanout {
            None => vec![Fp2::ONE],
            Some(f) => {
                let point=claim_point(self,rho);
                f.prefixes.iter().map(|p|p.weight(&point[f.feature_start..])).collect()
            }
        }
    }
}
pub(crate) enum Tab {
    /// eq(point, x[start .. start + |point|]), constant in the other variables
    Eq { point: Vec<Fp2>, start: usize },
    /// B2's PUBLIC family weight times this equality. No private table,
    /// transcript draw, terminal site, host coefficient or degree changes.
    EqScaled { point: Vec<Fp2>, start: usize, scale: Fp2 },
    Pub(Vec<Fp2>),
    Priv(Priv),
}
struct B<'a> {
    lay: &'a Layout<'a>,
    slot: usize,
    tabs: Vec<Tab>,
    ak: usize,
    hk: usize,
    /// **STEP C.** SHAPED plane id -> table index, filled by [`B::a_range`].
    /// The growing limb groups (the third `sigma_s` limb at the rung) have no
    /// toy id, so they are reached through this map and `Ids::sr` / `sg` /
    /// `pl` / `nr` / `ns` / `mr` / `ms`, never by arithmetic on a toy const.
    shaped: Vec<usize>,
    f_piece: Option<(usize,super::b3_features::FeaturePiece,usize)>,
}
fn rho(r: std::ops::Range<usize>) -> Vec<Coord> {
    r.map(Coord::Rho).collect()
}
fn fixed(p: &[Fp2]) -> Vec<Coord> {
    p.iter().map(|f| Coord::Fixed(*f)).collect()
}
fn lg(v: usize) -> usize {
    debug_assert!(v.is_power_of_two(), "an axis that is not a power of two reached a coordinate list");
    v.trailing_zeros() as usize
}
fn claim_point(p: &Priv, rho: &[Fp2]) -> Vec<Fp2> {
    p.coords
        .iter()
        .map(|c| match c {
            Coord::Rho(k) => rho[*k],
            Coord::Flip(k) => Fp2::ONE.sub(rho[*k]),
            Coord::Fixed(f) => *f,
        })
        .collect()
}
impl<'a> B<'a>{
    fn new(lay: &'a Layout<'a>, slot: usize) -> Self {
        B { lay, slot, tabs: Vec::new(), ak: 0, hk: 0, shaped: Vec::new(),f_piece:None }
    }
    fn for_f_piece(lay:&'a Layout<'a>,index:usize,piece:super::b3_features::FeaturePiece) -> Self {
        let sh=lay.shape();let shift=sh.slots()[SC_FZC].0-piece.log;
        let mut b=Self::new(lay,SC_FZC);
        b.ak=index*sh.a_planes_on(Dom::F);
        // C1 may alias FACT into the last odd range helper. Every B3
        // piece reserves exactly the actual helper count, not an extra
        // functional helper when that plane is paired.
        let helpers=sh.helpers(Dom::F)+usize::from(!sh.functional_helper_paired(Dom::F));
        b.hk=index*helpers;
        b.f_piece=Some((index,piece,shift));b
    }
    fn push(&mut self, t: Tab) -> usize {
        self.tabs.push(t);
        self.tabs.len() - 1
    }
    fn eq(&mut self, point: &[Fp2], start: usize) -> usize {
        self.push(Tab::Eq { point: point.to_vec(), start })
    }
    fn a_slice(&mut self, off: usize, log: usize, coords: Vec<Coord>, ext_round: usize) -> Result<usize, String> {
        let mask_row = self.lay.a_site(self.slot, self.ak)?;
        self.ak += 1;
        Ok(self.push(Tab::Priv(Priv { fanout: None, cm: Cm::A, slices: vec![(off, Fp2::ONE)], log, coords, mask_row, ext_round })))
    }
    fn a_log(&self, plane: usize) -> usize {
        if self.lay.ids().dom(plane)==Dom::F {
            if let Some((_,piece,_))=self.f_piece {return piece.log;}
        }
        self.lay.shape().log(self.lay.ids().dom(plane))
    }
    fn a_at(&mut self, plane: usize, coords: Vec<Coord>, ext_round: usize) -> Result<usize, String> {
        let (mut off, log) = (self.lay.a_off[plane], self.a_log(plane));
        if self.lay.ids().dom(plane)==Dom::F {
            if let Some((_,piece,_))=self.f_piece {off+=piece.word_offset;}
            else if let Some(pieces)=super::b3_features::pieces(self.lay.shape()) {
                // The only non-F consumer is down: one virtual multilinear
                // factor over the old logical tensor, three restricted sites.
                let sh=self.lay.shape();let lt=lg(sh.t_pad);let lf=lg(sh.f_pad);
                if self.slot!=SC_DMM || coords.len()!=lt+lf {
                    return Err("B3 virtual F factor used outside down".into());
                }
                let mut parts=Vec::new();
                for piece in pieces {
                    let mask_row=self.lay.a_site(self.slot,self.ak)?;self.ak+=1;
                    let point=coords[..lt].iter().chain(&coords[lt+piece.prefix_len..]).cloned().collect();
                    parts.push(Priv {fanout:None,cm:Cm::A,slices:vec![(off+piece.word_offset,Fp2::ONE)],
                        log:piece.log,coords:point,mask_row,ext_round});
                }
                let mask_row=parts[0].mask_row;
                let fanout=PrivateFanout {parts,prefixes:pieces.to_vec(),feature_start:lt,feature_log:lf};
                return Ok(self.push(Tab::Priv(Priv {fanout:Some(fanout),cm:Cm::A,
                    slices:vec![(off,Fp2::ONE)],log,coords,mask_row,ext_round})));
            }
        }
        self.a_slice(off, log, coords, ext_round)
    }
    fn a(&mut self, plane: usize) -> Result<usize, String> {
        let log = self.a_log(plane);
        let shift=if self.lay.ids().dom(plane)==Dom::F {self.f_piece.map(|p|p.2).unwrap_or(0)} else {0};
        self.a_at(plane, rho(shift..shift+log), 0)
    }
    fn a_range(&mut self, first: usize, last: usize) -> Result<Vec<usize>, String> {
        let lay: &'a Layout<'a> = self.lay;
        let ids = lay.ids();
        let mut shaped = vec![usize::MAX; ids.n_a()];
        for p in first..=last {
            shaped[p] = self.a(p)?;
        }
        let mut idx = vec![usize::MAX; N_A];
        for (p, slot) in idx.iter_mut().enumerate() {
            let q = ids.at(p);
            if (first..=last).contains(&q) {
                *slot = shaped[q];
            }
        }
        self.shaped = shaped;
        Ok(idx)
    }
    fn h(&mut self, plane: usize) -> Result<usize, String> {
        let mask_row = self.lay.h_site(self.slot, self.hk)?;
        self.hk += 1;
        let (mut re, mut im) = self.lay.h_off[plane];
        let mut log = self.lay.shape().log(self.lay.hids().dom(plane));let mut shift=0;
        if self.lay.hids().dom(plane)==Dom::F {
            if let Some((_,piece,s))=self.f_piece {re+=piece.word_offset;im+=piece.word_offset;log=piece.log;shift=s;}
        }
        Ok(self.push(Tab::Priv(Priv { fanout: None, cm: Cm::H, slices: vec![(re, Fp2::ONE), (im, Fp2::U)], log, coords: rho(shift..shift+log), mask_row, ext_round: 0 })))
    }
    fn endpoint(&mut self, cm: Cm) -> usize {
        let sh = self.lay.shape();
        let (log, mask_row) = (sh.log(Dom::D), self.lay.io_mask_row(cm == Cm::Out));
        self.push(Tab::Priv(Priv { fanout: None, cm, slices: vec![(0, Fp2::ONE)], log, coords: rho(0..log), mask_row, ext_round: 0 }))
    }
}
pub(super) struct D78CapturePart<'a> {
    pub table: usize,
    pub part: usize,
    pub terminal: usize,
    pub claim: usize,
    pub descriptor: &'a Priv,
    pub weight: Fp2,
}
fn d78_coordinates(out: &mut Vec<u8>, coordinates: &[Coord]) {
    write!(out,"[").expect("write to a Vec");
    for (i,c) in coordinates.iter().enumerate() {
        if i>0 {write!(out,",").expect("write to a Vec");}
        match c {
            Coord::Rho(k) => write!(out,"{{\"rho\":{k}}}"),
            Coord::Flip(k) => write!(out,"{{\"flip\":{k}}}"),
            Coord::Fixed(v) => write!(out,"{{\"fixed\":{:?}}}",fp2(*v)),
        }.expect("write to a Vec");
    }
    write!(out,"]").expect("write to a Vec");
}
fn d78_private(out: &mut Vec<u8>, part: &super::argument::D78CapturePart<'_>, main: usize) {
    let p=part.descriptor;
    let role=["A","H","Input","Output"][p.cm as usize];
    write!(out,"{{\"kind\":\"private\",\"role\":{role:?},\"claim\":{},\"terminal\":{},\"part\":{},\"local_main\":{main},\"log_size\":{},\"mask_row\":{},\"extension_round\":{},\"slices\":[",
        part.claim,part.terminal,part.part,p.log,p.mask_row,p.ext_round).expect("write to a Vec");
    for (i,(offset,coefficient)) in p.slices.iter().enumerate() {
        if i>0 {write!(out,",").expect("write to a Vec");}
        write!(out,"{{\"offset\":{offset},\"coefficient\":{:?}}}",fp2(*coefficient)).expect("write to a Vec");
    }
    write!(out,"],\"coordinates\":").expect("write to a Vec");
    d78_coordinates(out,&p.coords);
    write!(out,"}}").expect("write to a Vec");
}

fn fp2(v:Fp2)->[u64;2]{[v.c0.0,v.c1.0]}
fn pair_array(v:&[Fp2])->String{format!("{:?}",v.iter().map(|&x|fp2(x)).collect::<Vec<_>>())}
fn structural_counts(sh:&Shape)->Vec<usize>{
 let(lt,lh,ldh,ld,lf,lkv)=(lg(sh.t_pad),lg(sh.h_pad),lg(sh.head_dim),lg(sh.d_pad),lg(sh.f_pad),lg(sh.kv_heads));
 let mut n=vec![0;23];n[0]=lt;n[1]=lt;n[2]=sh.log(Dom::T)+6+usize::from(sh.pads(Dom::T))+2+usize::from(sh.pads(Dom::T));
 n[3]=sh.log(Dom::L)+2*usize::from(sh.pads(Dom::L));n[4]=sh.log(Dom::Ht)+1;
 n[5]=lt+lg(sh.q_pad());n[6]=lkv+ldh;n[7]=lkv+ldh;n[8]=lh+2*lt;n[9]=lh+lt+ldh;n[10]=lt+ld;
 n[11]=lt+lf;n[12]=lf;n[13]=lt+ld;
 n[14]=6+sh.helpers(Dom::D)+usize::from(sh.pads(Dom::D))+2+usize::from(sh.pads(Dom::D))+sh.log(Dom::D);
 for(s,dom)in[(15,Dom::Q),(16,Dom::Kv)]{n[s]=1+sh.helpers(dom)+usize::from(sh.pads(dom))+2+usize::from(sh.pads(dom))+sh.log(dom);}
 let pad=usize::from(sh.pads(Dom::S)||sh.pads(Dom::Ht));n[17]=sh.log(Dom::S)+3+sh.helpers(Dom::S)+usize::from(!sh.functional_helper_paired(Dom::S))+pad+2+pad;
 let head=if sh.functional_helper_paired(Dom::F){1}else{2};
 n[18]=if let Some(parts)=super::b3_features::pieces(sh){2+parts.iter().map(|p|head+sh.helpers(Dom::F)+p.log).sum::<usize>()}
  else{head+sh.helpers(Dom::F)+usize::from(sh.pads(Dom::F))+2+usize::from(sh.pads(Dom::F))+sh.log(Dom::F)};
 n[19]=sh.log(Dom::Tab)+3+super::range16::sub_planes(&sh.range_families()).len()+2;n[20]=0;n[21]=sh.log(Dom::D);n[22]=sh.log(Dom::D);n
}
fn helpers(b:&mut B<'_>,dom:Dom){let sh=b.lay.shape();let h=b.lay.hids();for j in 0..sh.helpers(dom){b.h(h.helper(dom,j)).unwrap();}
 if dom==Dom::S&&!sh.functional_helper_paired(dom){b.h(h.sexp()).unwrap();}if dom==Dom::F&&!sh.functional_helper_paired(dom){b.h(h.fact()).unwrap();}}
fn domain(b:&mut B<'_>,dom:Dom){let r=b.lay.ids().domain_range(dom).unwrap();b.a_range(r.start,r.end-1).unwrap();}
fn logical<'a>(lay:&'a Layout<'a>,draws:&[Vec<Fp2>])->Vec<Vec<(Priv,usize)>>{
 let sh=lay.shape();let ids=lay.ids();let hids=lay.hids();let(lt,lh,ldh,ld,lf,lkv)=(lg(sh.t_pad),lg(sh.h_pad),lg(sh.head_dim),lg(sh.d_pad),lg(sh.f_pad),lg(sh.kv_heads));
 let mut out=Vec::new();let mut rq=Vec::new();let mut rtf=Vec::new();
 for slot in 0..23{let mut b=B::new(lay,slot);let v=&draws[slot];let main=sh.slots()[slot].0;
  if slot==18{if let Some(pieces)=super::b3_features::pieces(sh){let mut own=Vec::new();
   for(index,piece)in pieces.iter().copied().enumerate(){let mut bp=B::for_f_piece(lay,index,piece);domain(&mut bp,Dom::F);helpers(&mut bp,Dom::F);
    for t in bp.tabs{if let Tab::Priv(p)=t{own.push((p,piece.log));}}}
   out.push(own);continue;}}
  match slot{
   0=>{b.a(ids.at(A_X)).unwrap();},1=>{b.a(ids.at(A_X1)).unwrap();},
   2=>{b.a(ids.at(A_D)).unwrap();b.a(ids.at(A_DSQ)).unwrap();for k in 0..N_LIMBS{b.a_slice(lay.a_off[ids.at(A_LIMB)]+k*sh.t_pad,lt,rho(0..lt),0).unwrap();}
    b.a(ids.at(A_DM)).unwrap();b.a(ids.at(A_DSQM)).unwrap();for k in 0..N_LIMBS{b.a_slice(lay.a_off[ids.at(A_LIMBM)]+k*sh.t_pad,lt,rho(0..lt),0).unwrap();}},
   3=>{domain(&mut b,Dom::L);helpers(&mut b,Dom::L);},4=>{b.a(ids.at(A_E)).unwrap();b.a(ids.at(A_ZSEL)).unwrap();},
   5|6|7|10=>{if slot==5||slot==10{rq=v[..lt].to_vec();}let inner=if slot==10{lg(sh.q_pad())}else{ld};let plane=if slot==10{A_O8}else{A_Y};
    let mut coords=fixed(&rq);coords.extend(rho(0..inner));b.a_at(ids.at(plane),coords,0).unwrap();},
   8=>{let rh=&v[..lh];let rt=&v[lh..lh+lt];let rj=&v[lh+lt..];let rhj=&rh[lkv..];
    let mut cq=fixed(rt);cq.extend(rho(0..lkv));cq.extend(fixed(rhj));cq.extend(rho(lkv..lkv+ldh));b.a_at(ids.at(A_QR8),cq,0).unwrap();
    let mut ck=fixed(rj);ck.extend(rho(0..lkv));ck.extend(rho(lkv..lkv+ldh));b.a_at(ids.at(A_KR8),ck,1).unwrap();},
   9=>{let rh=&v[..lh];let rt=&v[lh..lh+lt];let ri=&v[lh+lt..];let mut cp=rho(0..lkv);cp.extend(fixed(&rh[lkv..]));cp.extend(fixed(rt));cp.extend(rho(lkv..lkv+lt));b.a_at(ids.at(A_P),cp,0).unwrap();
    let mut cv=rho(lkv..lkv+lt);cv.extend(rho(0..lkv));cv.extend(fixed(ri));b.a_at(ids.at(A_V8),cv,1).unwrap();},
   11|12|13=>{if slot==11{rtf=v[..lt].to_vec();}let row=if slot==13{&v[..lt]}else{rtf.as_slice()};let mut coords=fixed(row);coords.extend(rho(0..if slot==13{lf}else{ld}));
    b.a_at(ids.at(if slot==13{A_H16}else{A_YM}),coords,0).unwrap();},
   14=>{domain(&mut b,Dom::D);b.a_slice(lay.a_off[ids.at(A_D)],lt,rho(0..lt),0).unwrap();b.a_slice(lay.a_off[ids.at(A_DM)],lt,rho(0..lt),0).unwrap();helpers(&mut b,Dom::D);},
   15|16=>{let dom=if slot==15{Dom::Q}else{Dom::Kv};domain(&mut b,dom);let n=sh.log(dom);let mut cf=rho(0..n);cf[n-lg(sh.head_dim)]=Coord::Flip(n-lg(sh.head_dim));
    b.a_at(ids.at(if slot==15{A_Q8}else{A_K8}),cf,0).unwrap();helpers(&mut b,dom);},
   17=>{domain(&mut b,Dom::S);let n=sh.log(Dom::Ht);b.a_slice(lay.a_off[ids.at(A_MX)],n,rho(0..n),0).unwrap();b.a_slice(lay.a_off[ids.at(A_SUM)],n,rho(0..n),0).unwrap();helpers(&mut b,Dom::S);},
   18=>{domain(&mut b,Dom::F);helpers(&mut b,Dom::F);},
   19=>{let th=hids.table_helpers();for(old,hp)in[A_MU8,A_MEXP,A_MACT].into_iter().zip(th){b.a(ids.at(old)).unwrap();b.h(hp).unwrap();}
    for((_,_,plane),hp)in ids.accuracy().unwrap().range_planes().into_iter().zip(hids.range_helpers()){b.a(plane).unwrap();b.h(hp).unwrap();}},
   20=>{b.h(hids.u()).unwrap();},21|22=>{b.a(ids.at(if slot==21{A_X}else{A_X2})).unwrap();b.endpoint(if slot==21{Cm::In}else{Cm::Out});},_=>unreachable!()
  }
  out.push(b.tabs.into_iter().filter_map(|t|if let Tab::Priv(p)=t{Some((p,main))}else{None}).collect());
 }out
}
pub fn render_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let counts=structural_counts(sh);let draws:Vec<Vec<Fp2>>=(0..23).map(|s|(0..counts[s]).map(|j|
  Fp2{c0:crate::field::Fp::new(((s+1)*1000+j+2)as u64),c1:crate::field::Fp::new(((s+1)*2000+j+3)as u64)}).collect()).collect();
 let defs=logical(&lay,&draws);let plans=active_proof_plan(sh);let mut role_counts=[0usize;4];let mut args=Vec::new();let mut expected=Vec::new();
 for(at,plan)in plans.iter().enumerate(){let rho:Vec<Fp2>=(0..plan.main+plan.ext).map(|j|Fp2{c0:crate::field::Fp::new((at*100+j+2)as u64),c1:crate::field::Fp::new((at*200+j+3)as u64)}).collect();
  let all=plan.members.iter().flat_map(|&s|draws[s].iter().copied()).collect::<Vec<_>>();
  let families=plan.members.iter().map(|&s|format!("{{\"logical_slot\":{s},\"definition_challenges\":{}}}",pair_array(&draws[s]))).collect::<Vec<_>>().join(",");
  args.push(format!("{{\"slot\":{at},\"members\":{:?},\"main\":{},\"extension\":{},\"degree\":{},\"definition_challenges\":{},\"families\":[{families}],\"rho\":{}}}",plan.members,plan.main,plan.ext,plan.degree,pair_array(&all),pair_array(&rho)));
  let mut tables=Vec::new();let mut terminal=0;
  for &member in &plan.members{for(p,local)in &defs[member]{let mut parts=Vec::new();for(part,descriptor)in p.parts().iter().enumerate(){let cm=descriptor.cm as usize;let mut out=Vec::new();
    let item=D78CapturePart{table:0,part,terminal,claim:role_counts[cm],descriptor,weight:Fp2::ONE};d78_private(&mut out,&item,*local);role_counts[cm]+=1;terminal+=1;parts.push(String::from_utf8(out).unwrap());}
    if let Some(f)=&p.fanout{let mut coords=Vec::new();d78_coordinates(&mut coords,&p.coords);let prefixes=f.prefixes.iter().map(|p|format!("{{\"prefix\":{},\"prefix_len\":{}}}",p.prefix,p.prefix_len)).collect::<Vec<_>>().join(",");
      tables.push(format!("{{\"kind\":\"private_fanout\",\"local_main\":{local},\"feature_start\":{},\"feature_log\":{},\"coordinates\":{},\"weights\":{},\"prefixes\":[{prefixes}],\"parts\":[{}]}}",f.feature_start,f.feature_log,String::from_utf8(coords).unwrap(),pair_array(&p.part_weights(&rho[..plan.main])),parts.join(",")));
    }else{tables.push(parts.remove(0));}
  }}assert_eq!(terminal,plan.terms);expected.push(format!("[{}]",tables.join(",")));
 }
 format!("{{\"arguments\":[{}],\"private\":[{}]}}",args.join(","),expected.join(","))
}

}
}
mod pcs {#[derive(Debug)]pub enum Encoding{Coefficients}pub fn row_encoding_for_tag(_: &())->Encoding{Encoding::Coefficients}}

use private_block::{shape::Shape,accuracy_precision::{BaseShifts,Stack},layout::{self,Dom},range16,b3_features};
fn obj(entries:Vec<(&str,String)>)->String{format!("{{{}}}",entries.into_iter().map(|(k,v)|format!("{k:?}:{v}")).collect::<Vec<_>>().join(","))}
fn arr(entries:Vec<String>)->String{format!("[{}]",entries.join(","))}
fn j<T:std::fmt::Debug>(v:T)->String{format!("{v:?}")}
fn base_json(b:BaseShifts)->String{obj(vec![("norm_tn",j(b.norm_tn)),("qkv",j(b.qkv)),("score",j(b.score)),("pv",j(b.pv)),("ao",j(b.ao)),("gate",j(b.gate)),("up",j(b.up)),("product",j(b.product)),("down",j(b.down))])}
fn plan_json(members:&[usize],main:usize,ext:usize,degree:usize,terms:Option<usize>,kind:Option<layout::SlotKind>)->String{
 let mut pairs=vec![("members",j(members)),("main",j(main)),("ext",j(ext)),("degree",j(degree))];
 if let Some(v)=terms{pairs.push(("terms",j(v)));}if let Some(v)=kind{pairs.push(("kind",j(format!("{v:?}"))));}obj(pairs)
}
fn geometry(sh:&Shape)->String{
 let doms=[Dom::T,Dom::Ht,Dom::L,Dom::D,Dom::Q,Dom::Kv,Dom::S,Dom::F,Dom::Tab];let mut entries=Vec::new();
 let mut domains=Vec::new();let mut queries=Vec::new();let mut paired=Vec::new();let mut helpers=Vec::new();
 for dom in doms{let name=format!("{dom:?}");domains.push((name.clone(),obj(vec![("natural_log",j(sh.natural_log(dom))),("true_size",j(sh.true_size(dom))),
  ("log",j(sh.log(dom))),("size",j(sh.size(dom))),("storage_size",j(sh.storage_size(dom))),("rows",j(sh.rows_of(dom))),("pads",j(sh.pads(dom)))])));
  queries.push((name.clone(),j(sh.lookups_per_position(dom))));paired.push((name.clone(),j(sh.functional_helper_paired(dom))));helpers.push((name,j(sh.helpers(dom))));}
 let dyn_obj=|v:Vec<(String,String)>|format!("{{{}}}",v.into_iter().map(|(k,v)|format!("{k:?}:{v}")).collect::<Vec<_>>().join(","));
 entries.push(("domains",dyn_obj(domains)));entries.push(("queries",dyn_obj(queries)));entries.push(("paired",dyn_obj(paired)));entries.push(("helpers",dyn_obj(helpers)));
 entries.push(("windows",j(sh.windows())));
 let fam=sh.range_families();entries.push(("range_families",arr(fam.iter().map(|f|obj(vec![("name",j(f.label())),("width",j(f.width)),("entries",j(f.entries)),("sub",j(f.sub))])).collect())));
 entries.push(("range_subplanes",j(range16::sub_planes(&fam).len())));
 let parts=b3_features::pieces(sh);entries.push(("feature_pieces",arr(parts.as_ref().map(|p|p.iter().map(|p|obj(vec![("first_feature",j(p.first_feature)),("features",j(p.features)),("word_offset",j(p.word_offset)),("words",j(p.words)),("log",j(p.log)),("prefix",j(p.prefix)),("prefix_len",j(p.prefix_len))])).collect::<Vec<_>>()).unwrap_or_default())));
 let ad=sh.a_plane_doms();let hd=sh.h_plane_doms();entries.push(("a_plane_domains",j(ad.iter().map(|d|format!("{d:?}")).collect::<Vec<_>>())));entries.push(("h_plane_domains",j(hd.iter().map(|d|format!("{d:?}")).collect::<Vec<_>>())));
 let(a,h)=sh.claim_sites();entries.push(("a_sites",j(&a[..23])));entries.push(("h_sites",j(&h[..23])));
 let slots=sh.slots();let terms=sh.slot_terms();entries.push(("logical_slots",arr((0..23).map(|s|plan_json(&[s],slots[s].0,slots[s].1,slots[s].2,Some(terms[s]),Some(layout::SLOT_KINDS[s]))).collect())));
 let groups=layout::zero_batch_groups(sh);entries.push(("zero_groups",arr(groups.iter().map(|g|plan_json(&g.members,g.main,g.ext,g.degree,None,None)).collect())));
 let physical=layout::active_proof_plan(sh);entries.push(("physical_slots",arr(physical.iter().map(|p|plan_json(&p.members,p.main,p.ext,p.degree,Some(p.terms),Some(p.kind))).collect())));
 let natural=groups.len()==3&&groups[0].members==[14]&&groups[1].members==[15,17]&&groups[2].members==[21,22];entries.push(("natural_group_order",j(natural)));
 let ar:usize=ad.iter().map(|&d|sh.rows_of(d)).sum();let hr:usize=2*hd.iter().map(|&d|sh.rows_of(d)).sum::<usize>();let ac:usize=a.iter().sum();let hc:usize=h.iter().sum();
 entries.extend(vec![("a_data_rows",j(ar)),("h_data_rows",j(hr)),("a_rows",j(ar+2*ac+2)),("h_rows",j(hr+2*hc+2)),("a_prox",j(ar+2*ac)),("h_prox",j(hr+2*hc)),("a_groups",j(sh.a_groups())),("h_groups",j(sh.h_groups())),("mask_rows",j(sh.m_rows())),("functionals",j(sh.n_functionals()))]);obj(entries)
}
fn main(){
 use private_block::shape::{W16R3_RUNG_H24,W16R3_SHIELD_T128_H24,W16R3_8B_T128_H24};
 let base=BaseShifts{norm_tn:10,qkv:8,score:6,pv:9,ao:7,gate:8,up:0,product:14,down:6};
 let bases=[base,BaseShifts{score:5,ao:3,down:3,..base},BaseShifts{score:8,ao:8,down:8,..base},BaseShifts{norm_tn:9,qkv:2,pv:13,product:16,..base}];
 for(profile,tokens,width,hidden,qheads,kv,dh)in[(W16R3_RUNG_H24,32usize,384usize,768usize,16usize,8usize,64usize),(W16R3_SHIELD_T128_H24,128,3072,9216,32,8,128),(W16R3_8B_T128_H24,128,4096,14336,32,8,128)]{
  for b in bases{assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_ok());for gate in 17..=24{for wrho in[9,16,17,24]{
   let sh=Shape{profile,tokens,width,hidden,q_heads:qheads,kv_heads:kv,head_dim:dh,t_pad:tokens.next_power_of_two(),d_pad:width.next_power_of_two(),h_pad:qheads.next_power_of_two(),f_pad:hidden.next_power_of_two(),log_cols:14,dd_cap:0,norm_wrho:31,wrho_s:wrho,accuracy_gate_shift:gate,
      norm_tn:b.norm_tn,sh_qkv:b.qkv,sh_s:b.score,sh_o:b.pv,sh_ao:b.ao,sh_g:b.gate,sh_h:b.product,sh_z:b.down};
   println!("{{\"valid\":true,\"profile\":{profile:?},\"base\":{},\"gate\":{gate},\"wrho\":{wrho},\"private_case\":{}}}",base_json(b),private_block::argument::render_case(&sh));
  }}}
 }
 for b in[BaseShifts{norm_tn:8,..base},BaseShifts{qkv:0,..base},BaseShifts{qkv:1,..base},BaseShifts{score:4,..base},BaseShifts{pv:14,..base},BaseShifts{ao:2,..base},BaseShifts{gate:0,..base},BaseShifts{up:1,..base},BaseShifts{product:12,..base},BaseShifts{down:2,..base}]{
  assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_err());println!("{{\"valid\":false,\"base\":{}}}",base_json(b));
 }
}
