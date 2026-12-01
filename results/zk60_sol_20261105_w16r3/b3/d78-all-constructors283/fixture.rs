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
use crate::field::Fp2;
pub(crate) fn pow256(k: usize) -> Fp2 {
    Fp2::from_u64(1u64 << (8 * k))
}
impl<'a>Layout<'a>{    pub(crate) fn limb_off(&self, k: usize) -> usize {
        self.a_off[self.ids.at(A_LIMB)] + k * self.sh.t_pad
    }
    pub(crate) fn limb_off_m(&self, k: usize) -> usize {
        self.a_off[self.ids.at(A_LIMBM)] + k * self.sh.t_pad
    }}
pub(crate) const U8_LEN: usize = 256;
pub(crate) const MASK_SCORE: i64 = -127;
pub(crate) const ALL_DOMS: [Dom; 9] = [Dom::T, Dom::Ht, Dom::L, Dom::D, Dom::Q, Dom::Kv, Dom::S, Dom::F, Dom::Tab];
impl Ids {    pub(crate) fn is_multiplicity(&self, plane: usize) -> bool {
        plane >= self.map[A_MU8]
    }}
impl<'a> Layout<'a>{pub fn lookups(&self,dom:Dom)->Vec<Lk>{self.ids().accuracy().unwrap().lookups(dom,&self.sh.accuracy_precision().unwrap(),self.sh.accuracy_gate_shift,self.sh.wrho_s).unwrap()}}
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
pub mod range16 {pub(crate) fn support(f: Fam, log_cols: usize) -> usize {
    f.entries.min(1usize << log_cols)
}
pub(crate) fn full(f: Fam, log_cols: usize) -> bool {
    support(f, log_cols) == 1usize << log_cols
}
pub(crate) fn value(f: Fam, s: usize, i: usize, log_cols: usize) -> i64 {
    if f.tag==LkTag::Score255 {
        assert_eq!(s,0);
        if i<SCORE255_ENTRIES {i as i64}else{0}
    } else {(s * (1usize << log_cols) + i % support(f, log_cols)) as i64}
}
pub(crate) fn table_column(f: Fam, s: usize, log_cols: usize, g: Fp2) -> Vec<Fp2> {
    (0..1usize << log_cols).map(|i| Fp2::from_i64(value(f, s, i, log_cols)).add(g)).collect()
}
pub(crate) fn support_column(f: Fam, log_cols: usize) -> Vec<Fp2> {
    let n = support(f, log_cols);
    (0..1usize << log_cols).map(|i| if i < n { Fp2::ONE } else { Fp2::ZERO }).collect()
}use crate::field::{Fp,Fp2};const TAG_U8:u64=133;const TAG_RANGE0:u64=200;const TAG_SCORE255:u64=225;pub(crate) fn tag_value(width: u32) -> u64 {
    TAG_RANGE0 + u64::from(width)
}
pub(crate) fn g_range(g_u8: Fp2, width: u32) -> Fp2 {
    // (test builds: the F3 positive control folds every width with one tag)
    #[cfg(test)]
    let width = if COLLAPSED_TAGS.with(|c| c.get()) { 16 } else { width };
    g_u8.mul_base(Fp::new(tag_value(width)).mul(Fp::new(TAG_U8).inv()))
}
pub(crate) fn g_of(tag: LkTag, g_u8: Fp2) -> Fp2 {
    match tag {
        LkTag::U8 => g_u8,
        LkTag::Range(w) => g_range(g_u8, w),
        LkTag::Score255 => g_u8.mul_base(Fp::new(TAG_SCORE255).mul(Fp::new(TAG_U8).inv())),
    }
}use super::layout::Lk;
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

#[derive(Clone)]
pub struct Shape{pub profile:&'static str,pub tokens:usize,pub width:usize,pub hidden:usize,pub q_heads:usize,pub kv_heads:usize,pub head_dim:usize,
 pub t_pad:usize,pub d_pad:usize,pub h_pad:usize,pub f_pad:usize,pub log_cols:usize,pub dd_cap:usize,pub norm_wrho:u32,pub wrho_s:u32,pub accuracy_gate_shift:u32,
 pub norm_ceps:i64,pub norm_cn_a:i64,pub norm_cn_m:i64,pub norm_tn:u32,pub sh_qkv:u32,pub sh_s:u32,pub sh_o:u32,pub sh_ao:u32,pub sh_g:u32,pub sh_h:u32,pub sh_z:u32}
impl Shape{    pub(crate) fn slots_per_kv_group(&self) -> usize {
        self.h_pad / self.kv_heads
    }
    pub(crate) fn head_slot(&self, h: usize) -> usize {
        let group = self.q_heads / self.kv_heads;
        (h / group) * self.slots_per_kv_group() + (h % group)
    }
    pub(crate) fn slot_is_true_head(&self, sl: usize) -> bool {
        sl < self.h_pad && sl % self.slots_per_kv_group() < self.q_heads / self.kv_heads
    }    pub(crate) fn q_width(&self) -> usize {
        self.q_heads * self.head_dim
    }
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
use zkp_core::mle::{eq_table_msb,fold_rows_i8,fold_cols_i8};
impl Transcript{fn challenge_fp2(&mut self)->Fp2{let value=self.inner.challenge_fp2();self.draws.push(value);self.requests.push(1);value}}
fn cat(parts: &[&Vec<Fp2>]) -> Vec<Fp2> {
    parts.iter().flat_map(|p| p.iter().copied()).collect()
}
impl<'a>B<'a>{    fn group_eq(&mut self, r_g: &[Fp2]) -> Option<usize> {
        if r_g.is_empty() {
            return None;
        }
        Some(self.eq(r_g, 0))
    }}
pub(super) fn b2_eq_scaled()->bool {std::env::var("HL_B2_EQ_SCALED").map(|v|v!="0").unwrap_or(true)}
pub(super) fn compose_zero_batch(
    group: &ZeroBatchGroup, defs: Vec<SlotDef>, tau: &[Fp2], weights: &[Fp2],
) -> Result<SlotDef, String> {
    let first=defs.first().ok_or("B2: empty definition batch")?;
    let sh=first.sh.clone();
    if !zero_batch_groups(&sh).contains(group) || defs.len()!=group.members.len()
        || weights.len()!=defs.len() || tau.len()!=group.main || group.ext!=1 {
        return Err("B2: undeclared batch geometry or coefficient count".into());
    }
    let mut tabs=Vec::new();
    let mut pieces:Vec<(usize,usize,Fp2,Poly)>=Vec::new();
    let mut hosted=Vec::new();
    for ((mut def,&member),&weight) in defs.into_iter().zip(&group.members).zip(weights) {
        if def.slot!=member || def.sh.profile!=sh.profile
            || def.sh.slots()[member]!=(group.main,group.ext,sh.slots()[member].2)
            || SLOT_KINDS[member]==SlotKind::Private
            || def.hosted.iter().any(|(host,_)|*host>=SC_DZC) {
            return Err("B2: family order, geometry, kind or prerequisite differs".into());
        }
        match def.tabs.first_mut() {
            Some(Tab::Eq {point,start}) if *start==0 && point.len()==group.main => *point=tau.to_vec(),
            _=>return Err("B2: zero equality is not the first full-cube table".into()),
        }
        let scaled=b2_eq_scaled();
        if scaled {
            for tab in &mut def.tabs {
                if let Tab::Eq {point,start}=tab {
                    *tab=Tab::EqScaled {point:std::mem::take(point),start:*start,scale:weight};
                }
            }
        }
        let lo=tabs.len();
        tabs.extend(def.tabs);
        pieces.push((lo,tabs.len(),if scaled {Fp2::ONE}else{weight},def.poly));
        hosted.extend(def.hosted.into_iter().map(|(host,coef)|(host,weight.mul(coef))));
    }
    let count=tabs.len();
    // The equality-scaled path already placed every public family weight
    // in its equality tables. Its residual piece weights are exactly ONE.
    // Select the closure once; keep the original dimension guard and the
    // general weighted path (including zero/extension-valued coefficients).
    let poly:Poly=if pieces.len()==1 && pieces[0].2==Fp2::ONE {
        let (lo,hi,_,inner)=pieces.pop().expect("one piece");
        assert_eq!((lo,hi),(0,count),"B2: singleton table coverage");
        Box::new(move |values:&[Fp2]| {
            assert_eq!(values.len(),count,"B2: combined table vector length");
            inner(values)
        })
    } else if pieces.iter().all(|(_,_,weight,_)|*weight==Fp2::ONE) {
        Box::new(move |values:&[Fp2]| {
            assert_eq!(values.len(),count,"B2: combined table vector length");
            pieces.iter().fold(Fp2::ZERO,|sum,(lo,hi,_,inner)|sum.add(inner(&values[*lo..*hi])))
        })
    } else {
        Box::new(move |values:&[Fp2]| {
            assert_eq!(values.len(),count,"B2: combined table vector length");
            pieces.iter().fold(Fp2::ZERO,|sum,(lo,hi,weight,inner)|sum.add(weight.mul(inner(&values[*lo..*hi]))))
        })
    };
    Ok(SlotDef {forest:None,slot:group.members[0],tabs,poly,groups:None,hosted,
        #[cfg(feature="gpu-metal")] metal:None,#[cfg(feature="gpu-metal")] metal_forest:None,sh})
}
fn base_constructor(slot:usize,ctx:&Ctx<'_>,pts:&mut Points,tr:&mut Transcript)->Result<SlotDef,String>{
    let lay = ctx.lay;
    let (sh, ids, hids) = (lay.shape(), lay.ids(), lay.hids());
    let (alpha, beta, g_u8, g_exp, g_act) = (ctx.alpha, ctx.beta, ctx.g_u8, ctx.g_exp, ctx.g_act);
    let mut b = B::new(lay, slot);
    let (p1, p2) = (pow256(1), pow256(2));
    // the axis logs, once: tokens, head slots, head dimension, width, hidden,
    // and the key-value group bits that sit at the TOP of the head slot (C-1)
    let (lt, lh, ldh) = (lg(sh.t_pad), lg(sh.h_pad), lg(sh.head_dim));
    let (ld, lf, lkv) = (lg(sh.d_pad), lg(sh.f_pad), lg(sh.kv_heads));
    let (ln, ls, lp) = (sh.limbs_norm(), sh.limbs_sigma_s(), sh.limbs_p());
    // **RULING P-1 (S9 part 4), per slot.** `pad_doms` are the padded domains
    // whose batched pad-zero term THIS slot hosts, in `ALL_DOMS` order — the
    // declared order the `zeta` powers follow. `n_pad` is the one extra `mu`
    // entry the term costs, and `cube` is the slot's own main cube, which is
    // the length every public table of the slot must have. All three are
    // empty / zero on the frozen toy profile (`Shape::carries_pad_rule`).
    let pad_doms: Vec<Dom> = ALL_DOMS.into_iter().filter(|d| super::pad::pad_zero_host(*d) == slot && !super::pad::zero_rule_a_planes(sh, ids, *d).is_empty()).collect();
    let (pad_on, cube) = (!pad_doms.is_empty(), 1usize << sh.slots()[slot].0);
    let n_pad = usize::from(pad_on);
match slot {
        SC_SS => {
            pts.r_t = tr.challenge_fp2_vec(lt);
            b.eq(&pts.r_t, 0);
            b.a(ids.at(A_X))?;
            let g = Gate(b.supp(Dom::D, cube)?);
            b.finish(Box::new(move |v: &[Fp2]| g.at(v).mul(v[0]).mul(v[1]).mul(v[1])), vec![])
        }
        SC_SSM => {
            pts.r_t2 = tr.challenge_fp2_vec(lt);
            b.eq(&pts.r_t2, 0);
            b.a(ids.at(A_X1))?;
            let g = Gate(b.supp(Dom::D, cube)?);
            b.finish(Box::new(move |v: &[Fp2]| g.at(v).mul(v[0]).mul(v[1]).mul(v[1])), vec![])
        }
        SC_TZC => {
            let tau = tr.challenge_fp2_vec(lt);
            let mu = tr.challenge_fp2_vec(6 + n_pad);
            let nu = nonzero(tr.challenge_fp2_vec(2))?;
            let zeta = if pad_on { nonzero(tr.challenge_fp2_vec(1))?[0] } else { Fp2::ZERO };
            // Table indices are CAPTURED from the builder, never written as
            // literals (defect D-1 of the code review: a hand-written list had
            // drifted from the code it documented). The nine sub-slices of each
            // limb plane are pushed by the loop that follows their `+ 1`, in
            // sub-plane order: D's three, a1's three, a2's three.
            let i_tau = b.eq(&tau, 0);
            let i_rt = b.eq(&pts.r_t, 0);
            let i_rt2 = b.eq(&pts.r_t2, 0);
            let i_d = b.a(ids.at(A_D))?;
            let i_dsq = b.a(ids.at(A_DSQ))?;
            let i_limb = i_dsq + 1;
            for kk in 0..N_LIMBS {
                b.a_slice(lay.limb_off(kk), lt, rho(0..lt), 0)?;
            }
            let i_dm = b.a(ids.at(A_DM))?;
            let i_dsqm = b.a(ids.at(A_DSQM))?;
            let i_limbm = i_dsqm + 1;
            for kk in 0..N_LIMBS {
                b.a_slice(lay.limb_off_m(kk), lt, rho(0..lt), 0)?;
            }
            let hosted = vec![(SC_SS, nu[0]), (SC_SSM, nu[1])];
            // **S9 part 4.** `Dom::T`'s four ZERO-rule planes are exactly the
            // four pushed above; the term is batched on `zeta` and weighted by
            // the slot's extra `mu`. The two HOST terms take `supp_T`, because
            // `SC_SS` / `SC_SSM`'s summands now run over the true columns only
            // and a padded row's claimed sum is zero, not `NORM_CEPS`
            // (finding S9-F8). Neither raises the slot's degree, so `SC_TZC`
            // is NOT one of the eight `INDICATOR_SLOT_DOMAIN` slots.
            let gt = Gate(b.supp(Dom::T, cube)?);
            let mut pz = PadTerm::none();
            if pad_on {
                let planes: Result<Vec<usize>, String> = super::pad::zero_rule_a_planes(sh, ids, Dom::T)
                    .iter()
                    .map(|p| match *p {
                        q if q == ids.at(A_D) => Ok(i_d),
                        q if q == ids.at(A_DSQ) => Ok(i_dsq),
                        q if q == ids.at(A_DM) => Ok(i_dm),
                        q if q == ids.at(A_DSQM) => Ok(i_dsqm),
                        q => Err(format!("private block: Dom::T plane {q} is outside SC_TZC's pad-zero group")),
                    })
                    .collect();
                pz.mu = mu[6];
                pz.add(gt.0, &planes?, zeta);
            }
            // LANE C SCRATCH: the norm epsilon is the SHAPE's (the frozen 1
            // at every registered shape)
            let k_ceps = k(sh.norm_ceps);
            let poly = move |v: &[Fp2]| {
                let l3 = |o: usize| v[o].add(v[o + 1].mul(p1)).add(v[o + 2].mul(p2));
                let (d, dsq, dl, a1, a2) = (v[i_d], v[i_dsq], l3(i_limb), l3(i_limb + 3), l3(i_limb + 6));
                let (dm, dsqm, dlm, a1m, a2m) = (v[i_dm], v[i_dsqm], l3(i_limbm), l3(i_limbm + 3), l3(i_limbm + 6));
                let zc = mu[0].mul(dsq.sub(d.mul(d))).add(mu[1].mul(d.sub(dl))).add(mu[2].mul(d.double().sub(a1).sub(a2)));
                let zc = zc.add(mu[3].mul(dsqm.sub(dm.mul(dm)))).add(mu[4].mul(dm.sub(dlm))).add(mu[5].mul(dm.double().sub(a1m).sub(a2m)));
                let g = gt.at(v);
                v[i_tau]
                    .mul(zc.add(pz.eval(v)))
                    .add(nu[0].mul(v[i_rt]).mul(g).mul(dsq.add(a1).sub(k_ceps)))
                    .add(nu[1].mul(v[i_rt2]).mul(g).mul(dsqm.add(a1m).sub(k_ceps)))
            };
            b.finish(Box::new(poly), hosted)
        }
        SC_LZC => {
            let tau = tr.challenge_fp2_vec(sh.log(Dom::L));
            // S9 part 4: this slot batches its helpers with the all-ones
            // vector and draws no `mu`, so the pad term's weight is drawn
            // here. The LogUp arm itself is never gated (§3.7a).
            let mu_pad = if pad_on { tr.challenge_fp2() } else { Fp2::ZERO };
            let zeta = if pad_on { nonzero(tr.challenge_fp2_vec(1))?[0] } else { Fp2::ZERO };
            b.eq(&tau, 0);
            b.a_range(ids.at(A_LIMB), ids.at(A_LIMBM))?;
            let h0 = b.h(hids.first_helper(Dom::L))?;
            let lks = lk_tables(lay, Dom::L, &b.shaped, g_u8);
            // D63 L3 finding F2: the all-ones batching below is sound for ONE helper
            // relation only. Two or more could cancel each other pointwise on the cube,
            // and the single sum claim would then absorb a failed lookup. Every shape has
            // one today (`lookups_per_position(Dom::L) = 2`); a shape with more must draw
            // `mu` as the other slots do, which changes the receipt bytes.
            if sh.helpers(Dom::L) != 1 {
                return Err(format!("private block: SC_LZC batches its helper relations with the all-ones vector, which is sound only for one helper; this shape has {}", sh.helpers(Dom::L)));
            }
            let mu = vec![Fp2::ONE; sh.helpers(Dom::L)];
            let mut pz = PadTerm::none();
            if pad_on {
                let si = b.supp(Dom::L, cube)?;
                let planes: Vec<usize> = super::pad::zero_rule_a_planes(sh, ids, Dom::L).iter().map(|p| b.tab(*p)).collect();
                pz.mu = mu_pad;
                pz.add(si, &planes, zeta);
            }
            b.finish(Box::new(move |v: &[Fp2]| v[0].mul(helper_sum(v, &lks, h0, alpha, &mu).add(pz.eval(v)))), vec![])
        }
        SC_RS => {
            pts.p_ht = tr.challenge_fp2_vec(sh.log(Dom::Ht));
            pts.lam_z = tr.challenge_fp2();
            let lam = pts.lam_z;
            b.eq(&pts.p_ht, 0);
            b.public(causal_mask_at(sh));
            b.a(ids.at(A_E))?;
            b.a(ids.at(A_ZSEL))?;
            // P-1: the row sums run over the padded `Dom::S` cube, so the
            // SUMMAND takes `supp_S`; `SC_SZC`'s matching host term takes
            // `supp_Ht`, which is constant in `j` and so leaves `per_row`
            // alone.
            let g = Gate(b.supp(Dom::S, cube)?);
            b.finish(Box::new(move |v: &[Fp2]| g.at(v).mul(v[0]).mul(v[1].mul(v[2]).add(lam.mul(v[3])))), vec![])
        }
        SC_QMM | SC_KMM | SC_VMM | SC_WO => {
            if slot == SC_QMM || slot == SC_WO {
                pts.r_q = tr.challenge_fp2_vec(lt);
            }
            // M-2: the four matmuls do NOT share one output width. The Q and
            // the output projection write the full width; the key and value
            // projections write `kv_heads * head_dim`.
            let kvw = sh.kv_heads * sh.head_dim;
            // NATIVE R12 (F2): `Wq` writes the QUERY axis (`q_pad`) and reads
            // the model axis; `Wo` reads the query axis and writes the model
            // axis. At every profile before R12 `q_pad == d_pad`, so no
            // challenge length, coordinate or fold moves.
            let (plane, w, outer, inner): (usize, &[i8], usize, usize) = match slot {
                SC_QMM => (ids.at(A_Y), ctx.public.wq.as_slice(), sh.q_pad(), sh.d_pad),
                SC_KMM => (ids.at(A_Y), ctx.public.wk.as_slice(), kvw, sh.d_pad),
                SC_VMM => (ids.at(A_Y), ctx.public.wv.as_slice(), kvw, sh.d_pad),
                _ => (ids.at(A_O8), ctx.public.wo.as_slice(), sh.d_pad, sh.q_pad()),
            };
            let r_j = tr.challenge_fp2_vec(lg(outer));
            let point = cat(&[&pts.r_q, &r_j]);
            let mut coords = fixed(&pts.r_q);
            coords.extend(rho(0..lg(inner)));
            b.a_at(plane, coords, 0)?;
            // w is (output j, input i): sum_j eq(r_j, j) w[j, i]
            let weights=eq_table_msb(&r_j);
            let folded=if sh.accuracy_stack()==crate::private_block::accuracy_precision::Stack::Legacy {
                fold_rows_i8(w,outer,inner,&weights)
            } else {
                use crate::private_block::accuracy_fold::{Site,Axis,coefficients,fold};
                let data=ctx.accuracy.ok_or("R13 matmul requires bound accuracy data")?;
                let site=match slot {SC_QMM=>Site::Q,SC_KMM=>Site::K,SC_VMM=>Site::V,_=>Site::O};
                fold(w,outer,inner,Axis::Rows,&coefficients(sh,data,site)?,&weights)?
            };
            b.public(folded);
            match slot {
                SC_QMM => pts.pq = point,
                SC_KMM => pts.pk = point,
                SC_VMM => pts.pv = point,
                _ => pts.p_a = point,
            }
            b.finish(Box::new(|v: &[Fp2]| v[0].mul(v[1])), vec![])
        }
        SC_SCORE => {
            let r_h = tr.challenge_fp2_vec(lh);
            let r_t = tr.challenge_fp2_vec(lt);
            let r_j = tr.challenge_fp2_vec(lt);
            pts.p_s = cat(&[&r_h, &r_t, &r_j]);
            // `r_h` splits into the key-value GROUP bits `r_g` — the top `lkv`
            // entries, C-1's high bits of the head slot — and `r_hj`, the
            // query head WITHIN its group. `r_hj` is the tail, so it is built
            // as a copy of `r_h` with the group split off.
            let r_g = &r_h[..lkv];
            let mut r_hj = cat(&[&r_h]);
            r_hj = r_hj.split_off(lkv);
            let ig = Gate(b.group_eq(r_g));
            // the head-dimension segment of the slot's variables, one copy per
            // factor, because a coordinate list owns its entries
            let mut tq = rho(0..lkv + ldh);
            tq = tq.split_off(lkv);
            let mut tk = rho(0..lkv + ldh);
            tk = tk.split_off(lkv);
            // two private factors: qr is masked in extension round 0, kr in round 1
            // `A_QR8` lives on `Dom::Q = (t, head slot, c)`; the head slot is
            // `(g, r_hj)` — the group SUMMED, the within-group head fixed.
            let mut cq = fixed(&r_t);
            cq.extend(rho(0..lkv));
            cq.extend(fixed(&r_hj));
            cq.extend(tq);
            let iq = b.a_at(ids.at(A_QR8), cq, 0)?;
            // `A_KR8` lives on `Dom::Kv = (j, group, c)`: the group is the
            // SAME summed variable, which is the whole point of the repair
            // (C-1 / trap T-3).
            let mut ck = fixed(&r_j);
            ck.extend(rho(0..lkv));
            ck.extend(tk);
            let ik = b.a_at(ids.at(A_KR8), ck, 1)?;
            b.finish(Box::new(move |v: &[Fp2]| ig.at(v).mul(v[iq]).mul(v[ik])), vec![])
        }
        SC_PV => {
            let r_h = tr.challenge_fp2_vec(lh);
            let r_t = tr.challenge_fp2_vec(lt);
            let r_i = tr.challenge_fp2_vec(ldh);
            pts.p_o = cat(&[&r_t, &r_h, &r_i]);
            let r_g = &r_h[..lkv];
            let mut r_hj = cat(&[&r_h]);
            r_hj = r_hj.split_off(lkv);
            let ig = Gate(b.group_eq(r_g));
            // the source-token segment of the slot's variables, one copy per factor
            let mut tp = rho(0..lkv + lt);
            tp = tp.split_off(lkv);
            // `A_P` lives on `Dom::S = (head slot, t, s)`
            let mut cp = rho(0..lkv);
            cp.extend(fixed(&r_hj));
            cp.extend(fixed(&r_t));
            cp.extend(tp);
            let ip = b.a_at(ids.at(A_P), cp, 0)?;
            // `A_V8` lives on `Dom::Kv = (s, group, i)`
            let mut cv = rho(0..lkv + lt);
            cv = cv.split_off(lkv);
            cv.extend(rho(0..lkv));
            cv.extend(fixed(&r_i));
            let iv = b.a_at(ids.at(A_V8), cv, 1)?;
            b.finish(Box::new(move |v: &[Fp2]| ig.at(v).mul(v[ip]).mul(v[iv])), vec![])
        }
        SC_GMM | SC_UMM | SC_DMM => {
            if slot == SC_GMM {
                pts.r_tf = tr.challenge_fp2_vec(lt);
            }
            // SC_DMM draws its own row point `r_td`; the other two reuse `r_tf`
            let r_row = if slot == SC_DMM { tr.challenge_fp2_vec(lt) } else { pts.r_tf.clone() };
            let r_j = tr.challenge_fp2_vec(if slot == SC_DMM { ld } else { lf });
            let (plane, w, rows, cols): (usize, &[i8], usize, usize) = match slot {
                SC_GMM => (ids.at(A_YM), ctx.ff.wg_t.as_slice(), sh.d_pad, sh.f_pad),
                SC_UMM => (ids.at(A_YM), ctx.ff.wu_t.as_slice(), sh.d_pad, sh.f_pad),
                _ => (ids.at(A_H16), ctx.ff.wd_t.as_slice(), sh.f_pad, sh.d_pad),
            };
            let mut coords = fixed(&r_row);
            coords.extend(rho(0..if slot == SC_DMM { lf } else { ld }));
            b.a_at(plane, coords, 0)?;
            // w is (input i, output j): sum_j eq(r_j, j) w[i, j]
            let weights=eq_table_msb(&r_j);
            let folded=if sh.accuracy_stack()==crate::private_block::accuracy_precision::Stack::Legacy {
                fold_cols_i8(w,rows,cols,&weights)
            } else {
                use crate::private_block::accuracy_fold::{Site,Axis,coefficients,fold};
                let data=ctx.accuracy.ok_or("R13 FFN matmul requires bound accuracy data")?;
                let site=match slot {SC_GMM=>Site::Gate,SC_UMM=>Site::Up,_=>Site::Down};
                fold(w,rows,cols,Axis::Columns,&coefficients(sh,data,site)?,&weights)?
            };
            b.public(folded);
            let point = cat(&[&r_row, &r_j]);
            match slot {
                SC_GMM => pts.p_g = point,
                SC_UMM => pts.p_u = point,
                _ => pts.p_z = point,
            }
            b.finish(Box::new(|v: &[Fp2]| v[0].mul(v[1])), vec![])
        }
        SC_ZS => {
            // The zero-sum row `u` lives on `h_dom(H_U) = Dom::Tab`, so the
            // all-ones vector is as long as THAT DOMAIN — not the row width
            // `N` and not the table size `U8_LEN`. The three coincide at the
            // toy; after the P-3 lift (S4) `Dom::Tab` sits at the row width and
            // this slot's cube grows with it, which is what §4.1 means by
            // "`SC_ZS`'s rounds 8 -> 14".
            b.public(vec![Fp2::ONE; sh.size(Dom::Tab)]);
            b.h(hids.u())?;
            b.finish(Box::new(|v: &[Fp2]| v[0].mul(v[1])), vec![])
        }
        SC_IO_IN | SC_IO_OUT => {
            let tau = tr.challenge_fp2_vec(sh.log(Dom::D));
            b.eq(&tau, 0);
            // the block's two external endpoints: x_in and xres2 (D12 item 2)
            b.a(ids.at(if slot == SC_IO_IN { A_X } else { A_X2 }))?;
            b.endpoint(if slot == SC_IO_IN { Cm::In } else { Cm::Out });
            b.finish(Box::new(|v: &[Fp2]| v[0].mul(v[1].sub(v[2]))), vec![])
        }
_=>Err("fixture base member".into())}}
fn all_constructor(slot:usize,ctx:&Ctx<'_>,pts:&mut Points,tr:&mut Transcript)->Result<SlotDef,String>{match slot{14..=17|19=>accuracy::w16(slot,ctx,pts,tr),18=>accuracy::define(ctx,pts,tr),_=>base_constructor(slot,ctx,pts,tr)}}

fn observed_tables(def:&SlotDef)->String{
 let mut tabs=Vec::new();for tab in &def.tabs{tabs.push(match tab{
  Tab::Eq{point,start}=>format!("{{\"kind\":\"eq\",\"point\":{},\"start\":{start}}}",pair_array(point)),
  Tab::EqScaled{point,start,scale}=>format!("{{\"kind\":\"eq_scaled\",\"point\":{},\"start\":{start},\"scale\":{:?}}}",pair_array(point),fp2(*scale)),
  Tab::Pub(values)=>format!("{{\"kind\":\"public\",\"len\":{}}}",values.len()),
  Tab::Priv(p)=>format!("{{\"kind\":{:?}}}",if p.fanout.is_some(){"private_fanout"}else{"private"}),
 });}format!("[{}]",tabs.join(","))
}
fn field_tests(def:&SlotDef,case:u64)->(Vec<[u64;2]>,Vec<[u64;2]>){
 let raw=(0..16).map(|trial|fp2((def.poly)(&vector(case,trial,def.tabs.len())))).collect();
 let encoded=(0..16).map(|trial|{let mut v=vector(case,trial,def.tabs.len());for(i,tab)in def.tabs.iter().enumerate(){if let Tab::EqScaled{scale,..}=tab{v[i]=v[i].mul(*scale);}}fp2((def.poly)(&v))}).collect();(raw,encoded)
}
pub fn render_all_case(sh:&Shape)->String{
 let lay=Layout::metadata(sh);let mut pts=Points::default();
 let data=super::accuracy_public::AccuracyPublic{geometry:super::accuracy_public::Geometry{width:sh.width,query_width:sh.q_width(),kv_width:sh.kv_heads*sh.head_dim,hidden:sh.hidden},ids:(0..sh.hidden).map(|i|i%2).collect(),folds:super::accuracy_public::GroupFolds{product:super::accuracy_public::Folded{shift:16}},groups:vec![0,1],tables:vec![vec![0;4096];2]};
 let public=AttentionPublic{gamma_a:vec![64;sh.d_pad],rope_cos:vec![127;sh.tokens*sh.head_dim/2],rope_sin:vec![7;sh.tokens*sh.head_dim/2],exp:vec![4096;256],wq:vec![],wk:vec![],wv:vec![],wo:vec![]};
 let ff=FeedForwardPublic{gamma_m:vec![63;sh.d_pad],wg_t:vec![],wu_t:vec![],wd_t:vec![]};
 let(alpha,beta,gamma)=(Fp2::new(Fp::new(7),Fp::new(11)),Fp2::new(Fp::new(13),Fp::new(15)),Fp2::new(Fp::new(17),Fp::new(19)));
 let(g_exp,g_act)=(gamma.mul(Fp2::from_i64(129)),gamma.mul(Fp2::from_i64(134)));
 let ctx=Ctx{lay:&lay,accuracy:Some(&data),public:&public,ff:&ff,alpha,beta,g_u8:gamma.mul(Fp2::from_i64(133)),g_exp,g_act};
 let mut tr=Transcript{inner:zkp_core::transcript::Transcript::new(b"public-native-all-283"),draws:vec![],requests:vec![]};
 let mut defs=Vec::new();let mut logical=Vec::new();let mut draws=Vec::new();
 let axis=if sh.width==384{0}else if sh.width==3072{1}else{2};
 for member in 0..23{
  let start=tr.draws.len();let request_start=tr.requests.len();let def=all_constructor(member,&ctx,&mut pts,&mut tr).unwrap();
  let own=tr.draws[start..].to_vec();let case=axis*100+member as u64;let(raw,_)=field_tests(&def,case);
  let hosts=def.hosted.iter().map(|&(h,c)|format!("[{h},{:?}]",fp2(c))).collect::<Vec<_>>().join(",");
  logical.push(format!("{{\"member\":{member},\"tables\":{},\"values\":{:?},\"vector_case\":{case},\"requests\":{:?},\"hosted\":[{hosts}]}}",observed_tables(&def),raw,&tr.requests[request_start..]));
  draws.push(own);defs.push(Some(def));
 }
 let groups=zero_batch_groups(sh);let mut physical=Vec::new();
 for(at,plan)in active_proof_plan(sh).iter().enumerate(){
  let group=groups.iter().find(|g|g.members==plan.members);let weights:Vec<Fp2>=group.map(|_|plan.members.iter().map(|&m|Fp2::new(Fp::new((m+2)as u64),Fp::new((m+3)as u64))).collect()).unwrap_or_default();
  let tau:Vec<Fp2>=group.map(|_|(0..plan.main).map(|j|Fp2::new(Fp::new((j+101)as u64),Fp::new((j+103)as u64))).collect()).unwrap_or_default();
  let def=if let Some(group)=group{let families=plan.members.iter().map(|&m|defs[m].take().unwrap()).collect();compose_zero_batch(group,families,&tau,&weights).unwrap()}else{defs[plan.members[0]].take().unwrap()};
  let case=axis*100+at as u64+1000;let(raw,encoded)=field_tests(&def,case);
  let hosts=def.hosted.iter().map(|&(h,c)|format!("[{h},{:?}]",fp2(c))).collect::<Vec<_>>().join(",");
  physical.push(format!("{{\"members\":{:?},\"main\":{},\"extension\":{},\"degree\":{},\"weights\":{},\"tau\":{},\"tables\":{},\"raw\":{:?},\"encoded\":{:?},\"vector_case\":{case},\"hosted\":[{hosts}]}}",plan.members,plan.main,plan.ext,plan.degree,pair_array(&weights),pair_array(&tau),observed_tables(&def),raw,encoded));
 }
 assert!(defs.iter().all(|d|d.is_none()));let draws=draws.iter().map(|v|pair_array(v)).collect::<Vec<_>>().join(",");
 format!("{{\"scaled\":{},\"logical\":[{}],\"physical\":[{}],\"draws\":[{draws}],\"counter\":{},\"state\":{:?},\"norm\":{{\"cn_a\":{},\"cn_m\":{},\"ceps\":{}}},\"alpha\":{:?},\"beta\":{:?},\"gamma\":{:?},\"g_exp\":{:?},\"g_act\":{:?}}}",b2_eq_scaled(),logical.join(","),physical.join(","),tr.inner.counter(),tr.inner.state(),sh.norm_cn_a,sh.norm_cn_m,sh.norm_ceps,fp2(alpha),fp2(beta),fp2(gamma),fp2(g_exp),fp2(g_act))
}

fn fp2(v:Fp2)->[u64;2]{[v.c0.0,v.c1.0]}
fn pair_array(v:&[Fp2])->String{format!("{:?}",v.iter().map(|&x|fp2(x)).collect::<Vec<_>>())}
fn vector(case:u64,trial:u64,count:usize)->Vec<Fp2>{
 let mut state=0x9e3779b97f4a7c15u64^(case<<32)^trial;
 let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;Fp::new(state)};
 (0..count).map(|_|if trial==0{Fp2::ZERO}else if trial==1{Fp2::ONE}else{Fp2::new(next(),next())}).collect()
}
pub(super) fn rope_tables_at(sh: &Shape, public: &AttentionPublic, dom: Dom) -> (Vec<Fp2>, Vec<Fp2>) {
    let (dh, half) = (sh.head_dim, sh.head_dim / 2);
    // `Dom::Q` is indexed by the PADDED head slot, `Dom::Kv` by the key-value
    // head, which is not padded (`kv_heads` divides the padded head count)
    let heads = if dom == Dom::Q { sh.h_pad } else { sh.kv_heads };
    let n = sh.size(dom);
    let (mut c, mut s) = (vec![Fp2::ZERO; n], vec![Fp2::ZERO; n]);
    for x in 0..n {
        let (i, slot, t) = (x % dh, (x / dh) % heads, x / (dh * heads));
        let live = t < sh.tokens && (dom != Dom::Q || sh.slot_is_true_head(slot)) && x < sh.t_pad * heads * dh;
        if !live {
            continue;
        }
        let at = t * half + i % half;
        c[x] = k(public.rope_cos[at]);
        s[x] = k(if i < half { -public.rope_sin[at] } else { public.rope_sin[at] });
    }
    (c, s)
}
pub(crate) fn causal_mask_at(sh: &Shape) -> Vec<Fp2> {
    let t = sh.t_pad;
    (0..sh.size(Dom::S)).map(|x| if x % t <= (x / t) % t { Fp2::ONE } else { Fp2::ZERO }).collect()
}
pub(crate) fn table_values_u8_at(len: usize, g_u8: Fp2) -> Vec<Fp2> {
    (0..len).map(|i| k((i % U8_LEN) as i64).add(g_u8)).collect()
}
pub(crate) fn table_values_exp_at(len: usize, public: &AttentionPublic, beta: Fp2, g_exp: Fp2) -> Vec<Fp2> {
    (0..len).map(|x| x % U8_LEN).map(|i| k(i as i64).add(beta.mul(k(public.exp[i]))).add(g_exp)).collect()
}
pub(crate) fn tab_group_is_declared(sh: &Shape, ids: &Ids, a_declared: &[usize], h_declared: &[usize]) -> Result<(), String> {
    if super::pad::zero_rule_h_planes(sh, Dom::Tab) != h_declared {
        return Err("private block: a Dom::Tab helper is outside SC_TAB's pad-zero group".into());
    }
    if super::pad::zero_rule_a_planes(sh, ids, Dom::Tab) != a_declared {
        return Err("private block: a Dom::Tab multiplicity is outside SC_TAB's pad-zero group".into());
    }
    Ok(())
}
use crate::field::Fp;use zkp_core::sumcheck;

struct AttentionPublic{wq:Vec<i8>,wk:Vec<i8>,wv:Vec<i8>,wo:Vec<i8>,gamma_a:Vec<i16>,rope_cos:Vec<i64>,rope_sin:Vec<i64>,exp:Vec<i64>}
struct FeedForwardPublic{wg_t:Vec<i8>,wu_t:Vec<i8>,wd_t:Vec<i8>,gamma_m:Vec<i16>}
struct Ctx<'a>{lay:&'a Layout<'a>,accuracy:Option<&'a super::accuracy_public::AccuracyPublic>,public:&'a AttentionPublic,ff:&'a FeedForwardPublic,alpha:Fp2,beta:Fp2,g_u8:Fp2,g_exp:Fp2,g_act:Fp2}
struct Transcript{inner:zkp_core::transcript::Transcript,draws:Vec<Fp2>,requests:Vec<usize>}
impl Transcript{fn challenge_fp2_vec(&mut self,n:usize)->Vec<Fp2>{let v=self.inner.challenge_fp2_vec(n);self.draws.extend_from_slice(&v);self.requests.push(n);v}}
pub(crate) type Poly = Box<dyn Fn(&[Fp2]) -> Fp2 + Send + Sync>;
type GroupPoly=std::sync::Arc<dyn Fn(usize,&[Fp2])->Fp2+Send+Sync>;
#[derive(Clone)]
pub(super) struct LiftedGroup {pub range:std::ops::Range<usize>,pub main:usize}
pub(crate) struct SlotDef {
    pub slot: usize,
    pub tabs: Vec<Tab>,
    pub poly: Poly,
    /// Experimental prover arithmetic only; the original polynomial remains
    /// the verifier/extension oracle. No extra transcript or blinding draws.
    groups: Option<(Vec<sumcheck::EqualityGroup>, GroupPoly)>,
    forest: Option<(Vec<LiftedGroup>, GroupPoly)>,
    /// (hosted private slot, nu * kappa)
    pub hosted: Vec<(usize, Fp2)>,
    /// [ZK60-METAL M3] the slot's polynomial as generated MSL plus its coefficient
    /// buffer, built from the slot's expression IR on a TWIN transcript (so no
    /// challenge or absorb of the real transcript moves). Only set on the prove
    /// side with HL_GPU=1; `None` keeps the CPU evaluator.
    #[cfg(feature = "gpu-metal")]
    pub(crate) metal: Option<(String, Vec<Fp2>, Vec<bool>)>,
    #[cfg(feature = "gpu-metal")]
    metal_forest: Option<Vec<(String, Vec<Fp2>, Vec<bool>)>>,
    /// **STEP C.** The slot schedule this definition was built against, so
    /// that `run_slot` reads the SHAPE's `(main, ext, degree)` and terminal
    /// counts instead of the toy constants. At the toy it is `Shape::toy()`
    /// and `sh.slots() == SLOTS` is asserted by `Layout::new`.
    pub sh: Shape,
}
fn compose_lifted_f(sh:&Shape,defs:Vec<SlotDef>,mains:&[usize],hosted:Vec<(usize,Fp2)>) -> Result<SlotDef,String> {
    if defs.len()!=mains.len() || defs.is_empty() {return Err("B3 lifted piece count".into());}
    let n=sh.slots()[SC_FZC].0;
    let mut tabs=Vec::new();let mut groups=Vec::new();let mut polys=Vec::new();
    for (def,&main) in defs.into_iter().zip(mains) {
        if def.slot!=SC_FZC || main>n || def.forest.is_some() || def.groups.is_some() {
            return Err("B3 lifted definition geometry".into());
        }
        let start=tabs.len();tabs.extend(def.tabs);groups.push(LiftedGroup {range:start..tabs.len(),main});polys.push(def.poly);
    }
    let bracket:GroupPoly=std::sync::Arc::new(move|i,v|(polys[i])(v));
    let ranges=groups.clone();let eval=bracket.clone();
    let scales:Vec<Fp2>=mains.iter().map(|&m|Fp2::from_u64(1u64<<(n-m)).inv()).collect();
    let poly:Poly=Box::new(move|v|ranges.iter().enumerate().fold(Fp2::ZERO,|a,(i,g)| {
        a.add(scales[i].mul(eval(i,&v[g.range.clone()])))
    }));
    Ok(SlotDef {slot:SC_FZC,tabs,poly,groups:None,forest:Some((groups,bracket)),hosted,sh:sh.clone(),
        #[cfg(feature="gpu-metal")] metal:None,#[cfg(feature="gpu-metal")] metal_forest:None})
}
#[derive(Default)]
pub(crate) struct Points {
    r_t: Vec<Fp2>,
    /// norm_m's row point (SC_SSM), read again by SC_TZC's second host term
    r_t2: Vec<Fp2>,
    p_ht: Vec<Fp2>,
    lam_z: Fp2,
    r_q: Vec<Fp2>,
    pq: Vec<Fp2>,
    pk: Vec<Fp2>,
    pv: Vec<Fp2>,
    p_s: Vec<Fp2>,
    p_o: Vec<Fp2>,
    p_a: Vec<Fp2>,
    /// the row point shared by the gate and up matmuls (T2 decision 9)
    r_tf: Vec<Fp2>,
    p_g: Vec<Fp2>,
    p_u: Vec<Fp2>,
    p_z: Vec<Fp2>,
    /// **[A18]** set by [`argument_with`] (and nothing else) when a D55 fork's
    /// preflight record covers THIS argument's accuracy data at THIS shape
    /// (`protocol::CheckedPublic::covers_accuracy`): then `define_changed` skips
    /// its per-slot `check_for_registry`, which the record's check already ran
    /// with the same arguments. `false` (every other `Points`): it checks.
    registry_checked: bool,
}
impl<'a> B<'a>{
    fn public(&mut self, v: Vec<Fp2>) -> usize {
        self.push(Tab::Pub(v))
    }
    fn tab(&self, plane: usize) -> usize {
        self.shaped[plane]
    }
    fn supp(&mut self, dom: Dom, cube_len: usize) -> Result<Option<usize>, String> {
        let sh = self.lay.shape();
        if !sh.carries_pad_rule() || !sh.pads(dom) {
            return Ok(None);
        }
        let t = super::pad::indicator_table(sh, dom);
        let rep = tile_rep(t.len(), cube_len)?;
        Ok(Some(self.public((0..cube_len).map(|x| k(t[x / rep])).collect())))
    }
    fn finish(self, poly: Poly, hosted: Vec<(usize, Fp2)>) -> Result<SlotDef, String> {
        let (a_expected,h_expected)=if let Some((index,_,_))=self.f_piece {
            ((index+1)*self.lay.shape().a_planes_on(Dom::F),(index+1)*(self.lay.shape().helpers(Dom::F)+usize::from(!self.lay.shape().functional_helper_paired(Dom::F))))
        } else {(self.lay.a_sites()[self.slot],self.lay.h_sites()[self.slot])};
        if self.ak != a_expected || self.hk != h_expected {
            return Err(format!("private block: slot {} uses {} A / {} H sites, schedule declares {} / {}", self.slot, self.ak, self.hk, self.lay.a_sites()[self.slot], self.lay.h_sites()[self.slot]));
        }
        Ok(SlotDef {forest:None,
            slot: self.slot,
            tabs: self.tabs,
            poly,
            groups: None,
            hosted,
            sh: self.lay.shape().clone(),
            #[cfg(feature = "gpu-metal")]
            metal: None,
            #[cfg(feature="gpu-metal")] metal_forest:None,
        })
    }
}
pub(crate) fn tile_rep(t_len: usize, cube_len: usize) -> Result<usize, String> {
    if t_len == 0 || cube_len == 0 || cube_len % t_len != 0 {
        return Err(format!("private block: an indicator that does not tile its slot's cube ({t_len} entries in {cube_len})"));
    }
    Ok(cube_len / t_len)
}
fn k(v: i64) -> Fp2 {
    Fp2::from_i64(v)
}
fn nonzero(v: Vec<Fp2>) -> Result<Vec<Fp2>, String> {
    if v.iter().any(|x| x.is_zero()) {
        return Err("zero batching challenge; discard attempt".into());
    }
    Ok(v)
}
fn limbs16(v: &[Fp2], ix: &[usize]) -> Fp2 {
    ix.iter().enumerate().fold(Fp2::ZERO, |a, (k, i)| a.add(v[*i].mul_base(Fp::new(1u64 << (16 * k)))))
}
fn lk_tables(lay: &Layout, dom: Dom, shaped: &[usize], g_u8: Fp2) -> Vec<LkT> {
    // W16 (D54): each lookup folds ITS family's tag; a U8 lookup's is `g_u8`
    // itself, so every legacy and R13 constant is the element it always was
    lay.lookups(dom)
        .into_iter()
        .map(|l| LkT { terms: l.terms.iter().map(|(p, c)| (shaped[*p], Fp::from_i64(*c))).collect(), cst: Fp2::from_i64(l.cst).add(super::range16::g_of(l.tag, g_u8)) })
        .collect()
}
fn helper_sum(v: &[Fp2], lks: &[LkT], h0: usize, alpha: Fp2, mu: &[Fp2]) -> Fp2 {
    let den = |l: &LkT| alpha.sub(l.terms.iter().fold(l.cst, |a, (i, c)| a.add(v[*i].mul_base(*c))));
    let mut acc = Fp2::ZERO;
    for k in 0..lks.len().div_ceil(2) {
        let h = v[h0 + k];
        let d1 = den(&lks[2 * k]);
        let rel = match lks.get(2 * k + 1) {
            Some(l2) => {
                let d2 = den(l2);
                h.mul(d1).mul(d2).sub(d1.add(d2))
            }
            None => h.mul(d1).sub(Fp2::ONE),
        };
        acc = acc.add(mu[k].mul(rel));
    }
    acc
}
fn helper_sum_functional(v:&[Fp2],lks:&[LkT],h0:usize,alpha:Fp2,mu:&[Fp2],query:Fp2)->Fp2 {
    assert!(!lks.is_empty() && lks.len()%2==1 && mu.len()==lks.len().div_ceil(2));
    let paired=lks.len()/2;
    let prefix=helper_sum(v,&lks[..lks.len()-1],h0,alpha,&mu[..paired]);
    let last=&lks[lks.len()-1];
    let d1=alpha.sub(last.terms.iter().fold(last.cst,|a,(i,c)|a.add(v[*i].mul_base(*c))));
    let d2=alpha.sub(query);
    prefix.add(mu[paired].mul(v[h0+paired].mul(d1).mul(d2).sub(d1).sub(d2)))
}
#[derive(Clone)]
struct LkT {
    terms: Vec<(usize, Fp)>,
    cst: Fp2,
}
struct PadTerm {
    groups: Vec<(usize, Vec<(usize, Fp2)>)>,
    mu: Fp2,
}
impl PadTerm {
    fn none() -> PadTerm {
        PadTerm { groups: Vec::new(), mu: Fp2::ZERO }
    }
    /// the powers `zeta^0, zeta^1, ..` continue ACROSS the groups of one slot,
    /// so a plane is batched at one power and one only
    fn add(&mut self, supp: Option<usize>, planes: &[usize], zeta: Fp2) {
        let Some(supp) = supp else { return };
        if planes.is_empty() {
            return;
        }
        let mut p = Fp2::ONE;
        for _ in 0..self.groups.iter().map(|(_, g)| g.len()).sum::<usize>() {
            p = p.mul(zeta);
        }
        let mut g = Vec::with_capacity(planes.len());
        for t in planes {
            g.push((*t, p));
            p = p.mul(zeta);
        }
        self.groups.push((supp, g));
    }
    fn eval(&self, v: &[Fp2]) -> Fp2 {
        let mut acc = Fp2::ZERO;
        for (supp, planes) in &self.groups {
            let anti = Fp2::ONE.sub(v[*supp]);
            let mut inner = Fp2::ZERO;
            for (t, w) in planes {
                inner = inner.add(w.mul(v[*t]));
            }
            acc = acc.add(anti.mul(inner));
        }
        self.mu.mul(acc)
    }
}
#[derive(Clone,Copy)]
struct Gate(Option<usize>);
impl Gate {
    fn at(self, v: &[Fp2]) -> Fp2 {
        match self.0 {
            Some(i) => v[i],
            None => Fp2::ONE,
        }
    }
}
mod accuracy {use super::*;fn dzc_w16(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String> {
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());let low=ids.accuracy()?;
    let precision=sh.accuracy_precision()?;let cube=sh.size(Dom::D);let mut b=B::new(lay,SC_DZC);
    let pad_on=!crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::D).is_empty();
    let n_help=sh.helpers(Dom::D);let mu=tr.challenge_fp2_vec(6+n_help+usize::from(pad_on));
    let nu=nonzero(tr.challenge_fp2_vec(2))?;let zeta=if pad_on {nonzero(tr.challenge_fp2_vec(1))?[0]} else {Fp2::ZERO};
    b.eq(&tr.challenge_fp2_vec(sh.log(Dom::D)),0);b.eq(&pts.p_a,0);b.eq(&pts.p_z,0);
    let ig=b.public((0..cube).map(|i|k(ctx.public.gamma_a[i%sh.d_pad] as i64)).collect());
    let igm=b.public((0..cube).map(|i|k(ctx.ff.gamma_m[i%sh.d_pad] as i64)).collect());
    let range=ids.domain_range(Dom::D)?;let idx=b.a_range(range.start,range.end-1)?;
    let (nr,ns,mr,ms)=(role(&b,low,L::Nr)?,role(&b,low,L::Ns)?,role(&b,low,L::Mr)?,role(&b,low,L::Ms)?);
    let (ral,rdl)=(role(&b,low,L::Rao)?,role(&b,low,L::Rd)?);
    let lt=lg(sh.t_pad);
    let id=b.a_slice(lay.a_off[ids.at(A_D)],lt,rho(0..lt),0)?;
    let idm=b.a_slice(lay.a_off[ids.at(A_DM)],lt,rho(0..lt),0)?;
    let h0=b.h(hids.first_helper(Dom::D))?;for j in 1..n_help {b.h(hids.helper(Dom::D,j))?;}
    let lks=lk_tables(lay,Dom::D,&b.shaped,ctx.g_u8);
    let gd=Gate(b.supp(Dom::D,cube)?);let mut pz=PadTerm::none();
    if pad_on {
        let planes:Vec<_>=crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::D).iter().map(|&p|b.tab(p)).collect();
        pz.mu=mu[6+n_help];pz.add(gd.0,&planes,zeta);
    }
    let (num,num_m,dv,den)=(k(2*sh.norm_cn_a),k(2*sh.norm_cn_m),k(1i64<<precision.norm_tn),k(1i64<<(precision.norm_tn+1)));
    let alpha=ctx.alpha;let hosted=vec![(SC_WO,nu[0]),(SC_DMM,nu[1])];
    let poly=move |v:&[Fp2]| {
        let at=|old|v[idx[old]];let lb=|ix:&[usize]|limbs16(v,ix);
        let(x,y,ao,x1,ym,z,x2)=(at(A_X),at(A_Y),at(A_AO),at(A_X1),at(A_YM),at(A_Z16),at(A_X2));
        let (d,dm)=(v[id],v[idm]);let(kd,kdm)=(den.mul(d),den.mul(dm));
        let(nr,ns,mr,ms)=(lb(&nr),lb(&ns),lb(&mr),lb(&ms));
        let clauses=[v[ig].mul(x).mul(num).add(d.mul(dv)).sub(kd.mul(y)).sub(nr),
            nr.add(ns).add(Fp2::ONE).sub(kd),x1.sub(x).sub(ao),
            v[igm].mul(x1).mul(num_m).add(dm.mul(dv)).sub(kdm.mul(ym)).sub(mr),
            mr.add(ms).add(Fp2::ONE).sub(kdm),x2.sub(x1).sub(z)];
        let batch=mu.iter().zip(clauses).fold(Fp2::ZERO,|a,(m,c)|a.add(m.mul(c)));
        let zc=helper_sum(v,&lks,h0,alpha,&mu[6..6+n_help]).add(pz.eval(v)).add(gd.at(v).mul(batch));
        let host_o=k(1i64<<precision.ao).mul(ao).add(lb(&ral)).sub(k(1i64<<(precision.ao-1)));
        let host_d=k(1i64<<precision.down).mul(z).add(lb(&rdl)).sub(k(1i64<<(precision.down-1)));
        v[0].mul(zc).add(nu[0].mul(v[1]).mul(gd.at(v)).mul(host_o)).add(nu[1].mul(v[2]).mul(gd.at(v)).mul(host_d))
    };
    b.finish(Box::new(poly),hosted)
}
fn qzc_w16(slot:usize,ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String> {
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());let low=ids.accuracy()?;let precision=sh.accuracy_precision()?;
    let q=slot==SC_QZC;let dom=if q {Dom::Q} else {Dom::Kv};let cube=sh.size(dom);let log=sh.log(dom);let mut b=B::new(lay,slot);
    let pad_on=!crate::private_block::pad::zero_rule_a_planes(sh,ids,dom).is_empty();let n_help=sh.helpers(dom);
    let mu=tr.challenge_fp2_vec(1+n_help+usize::from(pad_on));let nu=nonzero(tr.challenge_fp2_vec(2))?;
    let zeta=if pad_on {nonzero(tr.challenge_fp2_vec(1))?[0]} else {Fp2::ZERO};
    b.eq(&tr.challenge_fp2_vec(log),0);b.eq(if q {&pts.pq} else {&pts.pk},0);b.eq(if q {&pts.p_o} else {&pts.pv},0);
    let(ct,st)=rope_tables_at(sh,ctx.public,dom);let ic=b.public(ct);let is=b.public(st);
    let range=ids.domain_range(dom)?;let idx=b.a_range(range.start,range.end-1)?;
    let(source,rotated,rr,other,rsource,rother,s1,s2)=if q {
        (A_Q8,A_QR8,L::Rqr,A_O8,L::Rq,L::Ro,precision.q,precision.pv)
    } else {(A_K8,A_KR8,L::Rkr,A_V8,L::Rk,L::Rv,precision.k,precision.v)};
    let (r1,r2,rotrem)=(role(&b,low,rsource)?,role(&b,low,rother)?,role(&b,low,rr)?);
    let mut cf=rho(0..log);cf[log-lg(sh.head_dim)]=Coord::Flip(log-lg(sh.head_dim));
    let flip=b.a_at(ids.at(source),cf,0)?;
    let h0=b.h(hids.first_helper(dom))?;for j in 1..n_help {b.h(hids.helper(dom,j))?;}
    let lks=lk_tables(lay,dom,&b.shaped,ctx.g_u8);let gate=Gate(b.supp(dom,cube)?);let mut pz=PadTerm::none();
    if pad_on {let planes:Vec<_>=crate::private_block::pad::zero_rule_a_planes(sh,ids,dom).iter().map(|&p|b.tab(p)).collect();
        pz.mu=mu[1+n_help];pz.add(gate.0,&planes,zeta);}
    let alpha=ctx.alpha;
    let hosted=if q {vec![(SC_QMM,nu[0]),(SC_PV,nu[1])]} else {vec![(SC_KMM,nu[0]),(SC_VMM,nu[1])]};
    let poly=move |v:&[Fp2]| {
        let at=|old|v[idx[old]];let lb=|ix:&[usize]|limbs16(v,ix);
        let rope=v[ic].mul(at(source)).add(v[is].mul(v[flip])).sub(k(1<<SH_ROPE).mul(at(rotated)))
            .sub(lb(&rotrem)).add(k(1<<(SH_ROPE-1)));
        let zc=helper_sum(v,&lks,h0,alpha,&mu[1..1+n_help]).add(pz.eval(v)).add(gate.at(v).mul(mu[0].mul(rope)));
        let host1=k(1i64<<s1).mul(at(source)).add(lb(&r1)).sub(k(1i64<<(s1-1)));
        let host2=k(1i64<<s2).mul(at(other)).add(lb(&r2)).sub(k(1i64<<(s2-1)));
        v[0].mul(zc).add(nu[0].mul(v[1]).mul(gate.at(v)).mul(host1)).add(nu[1].mul(v[2]).mul(gate.at(v)).mul(host2))
    };
    b.finish(Box::new(poly),hosted)
}
fn szc_w16(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String> {
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());
    let low=ids.accuracy()?;let precision=sh.accuracy_precision()?;
    let(alpha,beta,g_exp)=(ctx.alpha,ctx.beta,ctx.g_exp);
    let mut b=B::new(lay,SC_SZC);
    let pad_on=ALL_DOMS.into_iter().any(|d|crate::private_block::pad::pad_zero_host(d)==SC_SZC && !crate::private_block::pad::zero_rule_a_planes(sh,ids,d).is_empty());
    let n_pad=usize::from(pad_on);
    let tau=tr.challenge_fp2_vec(sh.log(Dom::S));
    let n_help=sh.helpers(Dom::S);
    let paired=sh.functional_helper_paired(Dom::S);
    let n_functional=usize::from(!paired);
    let omit_booleanity=sh.d78_bundle();
    let n_arithmetic=if omit_booleanity {3}else{4};
    let mu=tr.challenge_fp2_vec(n_arithmetic+n_help+n_functional+n_pad);
    let nu=nonzero(tr.challenge_fp2_vec(2))?;
    let zeta=if pad_on {nonzero(tr.challenge_fp2_vec(1))?[0]} else {Fp2::ZERO};
    let lam=pts.lam_z;
    b.eq(&tau,0);b.eq(&pts.p_ht,0);b.eq(&pts.p_s,0);
    let im=b.public(causal_mask_at(sh));
    let range=ids.domain_range(Dom::S)?;let idx=b.a_range(range.start,range.end-1)?;
    let(i_sr,i_sg,rsl_ix)=(role(&b,low,L::Sr)?,role(&b,low,L::Sg)?,role(&b,low,L::Rs)?);
    let lht=sh.log(Dom::Ht);
    let imx=b.a_slice(lay.a_off[ids.at(A_MX)],lht,rho(0..lht),0)?;
    let isum=b.a_slice(lay.a_off[ids.at(A_SUM)],lht,rho(0..lht),0)?;
    let h0=b.h(hids.first_helper(Dom::S))?;
    for j in 1..n_help {b.h(hids.helper(Dom::S,j))?;}
    let ihx=if paired {h0+n_help-1}else{b.h(hids.sexp())?};
    let lks=lk_tables(lay,Dom::S,&b.shaped,ctx.g_u8);
    let (b_fp,b_shs)=(k(1<<sh.f_p()).c0,k(1i64<<precision.score).c0);
    let k_s_half=k(crate::private_block::witness::half(precision.score));
    let per_row=(sh.size(Dom::S)/sh.size(Dom::Ht)) as i64;
    let hosted=vec![(SC_RS,nu[0].mul(k(per_row))),(SC_SCORE,nu[1])];
    let cube=1usize<<sh.slots()[SC_SZC].0;
    let ght=Gate(b.supp(Dom::Ht,cube)?);
    let gs=Gate(b.supp(Dom::S,cube)?);
    let mut pz=PadTerm::none();
    if pad_on {
        pz.mu=mu[n_arithmetic+n_help+n_functional];
        if crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::Ht)!=vec![ids.at(A_MX),ids.at(A_SUM)] {
            return Err("private block: a Dom::Ht plane is outside SC_SZC's pad-zero group".into());
        }
        pz.add(ght.0,&[imx,isum],zeta);
        let planes:Vec<usize>=crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::S).iter().map(|p|b.tab(*p)).collect();
        pz.add(gs.0,&planes,zeta);
    }
    let groups=vec![
        sumcheck::EqualityGroup{point:tau,start:0,bracket_degree:if pad_on || paired {4} else {3}},
        sumcheck::EqualityGroup{point:pts.p_ht.clone(),start:0,bracket_degree:if pad_on {2} else {1}},
        sumcheck::EqualityGroup{point:pts.p_s.clone(),start:0,bracket_degree:if pad_on {2} else {1}},
    ];
    let bracket:GroupPoly=std::sync::Arc::new(move |group:usize,v:&[Fp2]| {
        let at=|p:usize|v[idx[p]];
        if group==1 {return nu[0].mul(ght.at(v)).mul(v[isum].add(lam));}
        if group==2 {
            let host_s=at(A_S8).mul_base(b_shs).add(limbs16(v,&rsl_ix)).sub(k_s_half);
            return nu[1].mul(gs.at(v)).mul(host_s);
        }
        assert_eq!(group,0);
        let (mask,s8,zsel,e,p,sum)=(v[im],at(A_S8),at(A_ZSEL),at(A_E),at(A_P),v[isum]);
        let sr=limbs16(v,&i_sr);
        let delta=v[imx].sub(mask.mul(s8.add(k(-MASK_SCORE)))).add(k(-MASK_SCORE));
        let c0=if omit_booleanity {Fp2::ZERO}else{zsel.mul(zsel).sub(zsel)};
        let c1=zsel.mul(delta);
        let c2=mask.mul(e).mul_base(b_fp).sub(p.mul(sum)).sub(sr);
        let c3=limbs16(v,&i_sg).add(sr).add(Fp2::ONE).sub(sum);
        let cx=v[ihx].mul(alpha.sub(delta.add(beta.mul(e)).add(g_exp))).sub(Fp2::ONE);
        let mut clauses=Fp2::ZERO;
        let arithmetic=if omit_booleanity {vec![c1,c2,c3]}else{vec![c0,c1,c2,c3]};
        for (m,c) in mu.iter().zip(arithmetic) {clauses=clauses.add(m.mul(c));}
        let helper_part=if paired {
            helper_sum_functional(v,&lks,h0,alpha,&mu[n_arithmetic..n_arithmetic+n_help],delta.add(beta.mul(e)).add(g_exp))
        } else {helper_sum(v,&lks,h0,alpha,&mu[n_arithmetic..n_arithmetic+n_help]).add(mu[n_arithmetic+n_help].mul(cx))};
        helper_part.add(pz.eval(v)).add(gs.at(v).mul(clauses))
    });
    let poly_bracket=bracket.clone();
    let poly=move |v:&[Fp2]| (0..3).fold(Fp2::ZERO,|a,group|a.add(v[group].mul(poly_bracket(group,v))));
    let mut def=b.finish(Box::new(poly),hosted)?;
    def.groups=Some((groups,bracket));
    Ok(def)
}
fn tab_w16(ctx:&Ctx<'_>,tr:&mut Transcript)->Result<SlotDef,String> {
    use crate::private_block::range16;
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());
    let data=ctx.accuracy.ok_or("W16 table relation requires bound accuracy data")?;
    let(alpha,beta,g_u8,g_exp,g_act)=(ctx.alpha,ctx.beta,ctx.g_u8,ctx.g_exp,ctx.g_act);
    let len=sh.size(Dom::Tab);let mut b=B::new(lay,SC_TAB);
    let rp=ids.accuracy()?.range_planes();let rh:Vec<usize>=hids.range_helpers().collect();
    if rp.len()!=rh.len() {return Err("W16: the range sub-planes and their table helpers differ in number".into());}
    let pad_on=!crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::Tab).is_empty();
    let tau=tr.challenge_fp2_vec(sh.log(Dom::Tab));let mu=tr.challenge_fp2_vec(3+rp.len()+usize::from(pad_on));
    let zeta=if pad_on {nonzero(tr.challenge_fp2_vec(1))?[0]} else {Fp2::ZERO};let th=hids.table_helpers();
    let act=crate::private_block::accuracy_act::table(data,len,beta,g_act)?;
    b.eq(&tau,0);
    // (multiplicity, helper, public table) triples: the three, then one per
    // range sub-plane, every table index taken from the builder
    let mut triples=Vec::with_capacity(3+rp.len());
    triples.push((b.a(ids.at(A_MU8))?,b.h(th[0])?,b.public(table_values_u8_at(len,g_u8))));
    triples.push((b.a(ids.at(A_MEXP))?,b.h(th[1])?,b.public(table_values_exp_at(len,ctx.public,beta,g_exp))));
    triples.push((b.a(ids.at(A_MACT))?,b.h(th[2])?,b.public(act.compressed)));
    for (j,(f,s,plane)) in rp.iter().enumerate() {
        triples.push((b.a(*plane)?,b.h(rh[j])?,b.public(range16::table_column(*f,*s,sh.log_cols,range16::g_of(f.tag,g_u8)))));
    }
    let mut pz=PadTerm::none();
    if pad_on {
        // the declared zero group: the three histograms and helpers, and the
        // narrow range families' (a full family has no padded copy)
        let narrow:Vec<usize>=(0..rp.len()).filter(|&j| !range16::full(rp[j].0,sh.log_cols)).collect();
        let a_decl:Vec<usize>=[ids.at(A_MU8),ids.at(A_MEXP),ids.at(A_MACT)].into_iter().chain(narrow.iter().map(|&j| rp[j].2)).collect();
        let h_decl:Vec<usize>=th.into_iter().chain(narrow.iter().map(|&j| rh[j])).collect();
        tab_group_is_declared(sh,ids,&a_decl,&h_decl)?;
        let bytes=b.supp(Dom::Tab,len)?;let activation=Some(b.public(act.support));
        pz.mu=mu[3+rp.len()];
        pz.add(bytes,&[triples[0].0,triples[1].0],zeta);pz.add(bytes,&[triples[0].1,triples[1].1],zeta);
        pz.add(activation,&[triples[2].0],zeta);pz.add(activation,&[triples[2].1],zeta);
        for &j in &narrow {
            let support=Some(b.public(range16::support_column(rp[j].0,sh.log_cols)));
            let (m,h,_)=triples[3+j];
            pz.add(support,&[m],zeta);pz.add(support,&[h],zeta);
        }
    }
    b.finish(Box::new(move |v:&[Fp2]| {
        let rel=triples.iter().zip(mu.iter()).fold(Fp2::ZERO,|a,(&(m,h,t),c)| a.add(c.mul(v[h].mul(alpha.sub(v[t])).sub(v[m]))));
        v[0].mul(rel.add(pz.eval(v)))
    }),vec![])
}pub(super) fn w16(slot:usize,ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String>{match slot{SC_DZC=>dzc_w16(ctx,pts,tr),SC_QZC|SC_KVZC=>qzc_w16(slot,ctx,pts,tr),SC_SZC=>szc_w16(ctx,pts,tr),SC_TAB=>tab_w16(ctx,tr),_=>Err("fixture member".into())}}use crate::private_block::accuracy_layout::{AccuracyIds,Limbs as L};
fn role(b:&B<'_>,ids:&AccuracyIds,group:L)->Result<Vec<usize>,String> {
    let ix:Vec<_>=(0..ids.count(group)).map(|k|b.tab(ids.limb(group,k))).collect();
    if ix.contains(&usize::MAX) {return Err("R13 relation references a limb outside its claimed domain".into());}
    Ok(ix)
}
fn fzc_w16(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String> {
    if crate::private_block::b3_features::pieces(ctx.lay.shape()).is_some() {
        return fzc_w16_compact(ctx,pts,tr);
    }
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());let low=ids.accuracy()?;
    let data=ctx.accuracy.ok_or("W16 FFN requires public accuracy data")?;let precision=sh.accuracy_precision()?;
    let cube=sh.size(Dom::F);let mut b=B::new(lay,SC_FZC);let pad_on=!crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::F).is_empty();
    let n_help=sh.helpers(Dom::F);let paired=sh.functional_helper_paired(Dom::F);let mu_head=if paired {1}else{2};let mu=tr.challenge_fp2_vec(mu_head+n_help+usize::from(pad_on));let nu=nonzero(tr.challenge_fp2_vec(2))?;
    let zeta=if pad_on {nonzero(tr.challenge_fp2_vec(1))?[0]} else {Fp2::ZERO};
    b.eq(&tr.challenge_fp2_vec(sh.log(Dom::F)),0);b.eq(&pts.p_g,0);b.eq(&pts.p_u,0);
    let range=ids.domain_range(Dom::F)?;let idx=b.a_range(range.start,range.end-1)?;
    let(rg,ru,rh)=(role(&b,low,L::Rg)?,role(&b,low,L::Ru)?,role(&b,low,L::Rh)?);
    let h0=b.h(hids.first_helper(Dom::F))?;for j in 1..n_help {b.h(hids.helper(Dom::F,j))?;}
    let fact=if paired {h0+n_help-1}else{b.h(hids.fact())?};let lks=lk_tables(lay,Dom::F,&b.shaped,ctx.g_u8);
    let group=b.public(crate::private_block::accuracy_act::group_column(sh,data)?);
    let gf=Gate(b.supp(Dom::F,cube)?);let mut pz=PadTerm::none();
    if pad_on {
        let planes:Vec<_>=crate::private_block::pad::zero_rule_a_planes(sh,ids,Dom::F).iter().map(|&p|b.tab(p)).collect();
        pz.mu=mu[mu_head+n_help];pz.add(gf.0,&planes,zeta);
    }
    let (r,gate)=(data.folds().product.shift,sh.accuracy_gate_shift);
    let(alpha,beta,tag)=(ctx.alpha,ctx.beta,ctx.g_act);let beta2=beta.mul(beta);
    let hosted=vec![(SC_GMM,nu[0]),(SC_UMM,nu[1])];
    let poly=move |v:&[Fp2]| {
        let at=|old|v[idx[old]];let lb=|ix:&[usize]|limbs16(v,ix);
        let(g,a,u,h)=(at(A_G8),at(A_A16),at(A_U16),at(A_H16));
        let f0=a.mul(u).sub(k(1i64<<r).mul(h)).sub(lb(&rh)).add(k(1i64<<(r-1)));
        let query=g.add(k(2048)).add(beta.mul(a)).add(beta2.mul(v[group])).add(tag);
        let fa=v[fact].mul(alpha.sub(query)).sub(Fp2::ONE);
        let zc=(if paired {helper_sum_functional(v,&lks,h0,alpha,&mu[mu_head..mu_head+n_help],query)}else{helper_sum(v,&lks,h0,alpha,&mu[mu_head..mu_head+n_help]).add(mu[1].mul(fa))}).add(pz.eval(v)).add(gf.at(v).mul(mu[0].mul(f0)));
        let host_g=k(1i64<<gate).mul(g).add(lb(&rg)).sub(k(1i64<<(gate-1)));
        let host_u=k(1i64<<precision.up).mul(u).add(lb(&ru)).sub(k(1i64<<(precision.up-1)));
        v[0].mul(zc).add(nu[0].mul(v[1]).mul(gf.at(v)).mul(host_g)).add(nu[1].mul(v[2]).mul(gf.at(v)).mul(host_u))
    };
    b.finish(Box::new(poly),hosted)
}
fn fzc_w16_compact(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String> {
    let lay=ctx.lay;let(sh,ids,hids)=(lay.shape(),lay.ids(),lay.hids());let low=ids.accuracy()?;
    let pieces=crate::private_block::b3_features::pieces(sh).ok_or("B3 feature geometry")?;
    let data=ctx.accuracy.ok_or("W16 FFN requires public accuracy data")?;let precision=sh.accuracy_precision()?;
    let nu=nonzero(tr.challenge_fp2_vec(2))?;
    let hosted=vec![(SC_GMM,nu[0]),(SC_UMM,nu[1])];
    let group_all=crate::private_block::accuracy_act::group_column(sh,data)?;
    let lt=lg(sh.t_pad);let main=sh.slots()[SC_FZC].0;let n_help=sh.helpers(Dom::F);let paired=sh.functional_helper_paired(Dom::F);let mu_head=if paired {1}else{2};
    let mut defs=Vec::new();
    for (index,piece) in pieces.iter().copied().enumerate() {
        let mut b=B::for_f_piece(lay,index,piece);let shift=main-piece.log;
        let mu=tr.challenge_fp2_vec(mu_head+n_help);
        let tau=tr.challenge_fp2_vec(piece.log);
        let pg=piece.restricted_point(&pts.p_g,lt);let pu=piece.restricted_point(&pts.p_u,lt);
        let ng=nu[0].mul(piece.weight(&pts.p_g[lt..]));
        let nu_piece=nu[1].mul(piece.weight(&pts.p_u[lt..]));
        b.eq(&tau,shift);b.eq(&pg,shift);b.eq(&pu,shift);
        let range=ids.domain_range(Dom::F)?;let idx=b.a_range(range.start,range.end-1)?;
        let(rg,ru,rh)=(role(&b,low,L::Rg)?,role(&b,low,L::Ru)?,role(&b,low,L::Rh)?);
        let h0=b.h(hids.first_helper(Dom::F))?;for j in 1..n_help {b.h(hids.helper(Dom::F,j))?;}
        let fact=if paired {h0+n_help-1}else{b.h(hids.fact())?};let lks=lk_tables(lay,Dom::F,&b.shaped,ctx.g_u8);
        let group=b.public(group_all[piece.word_offset..piece.word_offset+piece.words].to_vec());
        let (r,gate)=(data.folds().product.shift,sh.accuracy_gate_shift);
        let(alpha,beta,tag)=(ctx.alpha,ctx.beta,ctx.g_act);let beta2=beta.mul(beta);
        let poly=move |v:&[Fp2]| {
            let at=|old|v[idx[old]];let lb=|ix:&[usize]|limbs16(v,ix);
            let(g,a,u,h)=(at(A_G8),at(A_A16),at(A_U16),at(A_H16));
            let f0=a.mul(u).sub(k(1i64<<r).mul(h)).sub(lb(&rh)).add(k(1i64<<(r-1)));
            let query=g.add(k(2048)).add(beta.mul(a)).add(beta2.mul(v[group])).add(tag);
            let fa=v[fact].mul(alpha.sub(query)).sub(Fp2::ONE);
            // Every local cube is occupied. No old F padding indicator or
            // padded query remains; all original exact word/lookup clauses do.
            let zc=(if paired {helper_sum_functional(v,&lks,h0,alpha,&mu[mu_head..mu_head+n_help],query)}else{helper_sum(v,&lks,h0,alpha,&mu[mu_head..mu_head+n_help]).add(mu[1].mul(fa))}).add(mu[0].mul(f0));
            let host_g=k(1i64<<gate).mul(g).add(lb(&rg)).sub(k(1i64<<(gate-1)));
            let host_u=k(1i64<<precision.up).mul(u).add(lb(&ru)).sub(k(1i64<<(precision.up-1)));
            v[0].mul(zc).add(ng.mul(v[1]).mul(host_g)).add(nu_piece.mul(v[2]).mul(host_u))
        };
        defs.push(b.finish(Box::new(poly),hosted.clone())?);
    }
    compose_lifted_f(sh,defs,&pieces.iter().map(|p|p.log).collect::<Vec<_>>(),hosted)
}
pub(super) fn define(ctx:&Ctx<'_>,pts:&Points,tr:&mut Transcript)->Result<SlotDef,String>{fzc_w16(ctx,pts,tr)}}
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

}

pub mod accuracy_public {
 #[derive(Clone,Copy,Debug,PartialEq,Eq)]pub struct Geometry{pub width:usize,pub query_width:usize,pub kv_width:usize,pub hidden:usize}
 pub struct Folded{pub shift:u32}pub struct GroupFolds{pub product:Folded}
 pub struct AccuracyPublic{pub geometry:Geometry,pub ids:Vec<usize>,pub folds:GroupFolds,pub groups:Vec<usize>,pub tables:Vec<Vec<i64>>}
 impl AccuracyPublic{pub fn geometry(&self)->Geometry{self.geometry}pub fn group_ids(&self)->&[usize]{&self.ids}pub fn folds(&self)->&GroupFolds{&self.folds}pub fn groups(&self)->&[usize]{&self.groups}pub fn scaled_tables(&self)->&[Vec<i64>]{&self.tables}}
}

pub mod accuracy_act {pub(crate) struct ActTable {
    pub(crate) compressed:Vec<Fp2>,
    pub(crate) support:Vec<Fp2>,
    pub(crate) entries:usize,
}
pub(crate) fn table(a:&AccuracyPublic,len:usize,beta:Fp2,tag:Fp2)->Result<ActTable,String> {
    let entries=a.groups().len().checked_mul(4096).ok_or("R13 ACT: table size overflow")?;
    if !len.is_power_of_two() || !(4096..=16384).contains(&entries) || entries>len {
        return Err("R13 ACT: one to four registered tables must fit in exactly one row".into());
    }
    let beta2=beta.mul(beta);
    let zero=Fp2::from_i64(2048).add(tag);
    let mut compressed=vec![zero;len];let mut support=vec![Fp2::ZERO;len];
    for (group,words) in a.scaled_tables().iter().enumerate() {
        if words.len()!=4096 || words[2048]!=0 {return Err("R13 ACT: invalid generated table shape/zero row".into());}
        let group_term=beta2.mul(Fp2::from_i64(group as i64));
        for (gate,&word) in words.iter().enumerate() {
            let i=group*4096+gate;
            compressed[i]=Fp2::from_i64(gate as i64).add(beta.mul(Fp2::from_i64(word))).add(group_term).add(tag);
            support[i]=Fp2::ONE;
        }
    }
    Ok(ActTable{compressed,support,entries})
}
use super::{shape::Shape,layout::Dom,accuracy_public::{AccuracyPublic,Geometry}};use crate::field::Fp2;pub(crate) fn group_column(sh:&Shape,a:&AccuracyPublic)->Result<Vec<Fp2>,String> {
    let geometry=Geometry{width:sh.width,query_width:sh.q_width(),kv_width:sh.kv_heads*sh.head_dim,hidden:sh.hidden};
    if geometry!=a.geometry() {return Err("R13 ACT: geometry context mismatch".into());}
    let mut out=vec![Fp2::ZERO;sh.storage_size(Dom::F)];
    if let Some(pieces)=super::b3_features::pieces(sh) {
        for p in pieces {for t in 0..sh.tokens {for j in 0..p.features {
            out[p.word_offset+t*p.features+j]=Fp2::from_i64(a.group_ids()[p.first_feature+j] as i64);
        }}}
    } else {
        for t in 0..sh.tokens {for j in 0..sh.hidden {
            out[t*sh.f_pad+j]=Fp2::from_i64(a.group_ids()[j] as i64);
        }}
    }
    Ok(out)
}}
pub mod pad {use super::{layout::*,shape::Shape,witness::Geom};const LIMBS_ISQRT:usize=3;
#[derive(Clone,Debug,PartialEq,Eq)]
pub(crate) enum BitForm {
    /// the axis is full: the factor is the constant 1
    Always,
    /// `lim` is a power of two: `prod_{b in bits} (1 - x_b)`
    AllZero(Vec<usize>),
    /// `pad - lim` is a power of two: `1 - prod_{b in bits} x_b`
    NotAllOne(Vec<usize>),
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub(crate) enum Rule {
    /// covered by the domain's batched pad-zero term
    Zero,
    /// named in the table with a reason; excluded from the summations listed
    /// there by the support indicator
    Exempt,
    /// no pad rule at all (`H_U`, the zero-sum masking pair)
    None,
}
impl BitForm {
    fn of(lim: usize, pad: usize) -> Option<BitForm> {
        assert!(pad.is_power_of_two() && lim <= pad && lim > 0);
        let m = pad.trailing_zeros() as usize;
        if lim == pad {
            return Some(BitForm::Always);
        }
        if lim.is_power_of_two() {
            return Some(BitForm::AllZero((lim.trailing_zeros() as usize..m).collect()));
        }
        if (pad - lim).is_power_of_two() {
            return Some(BitForm::NotAllOne(((pad - lim).trailing_zeros() as usize..m).collect()));
        }
        None
    }
    /// the factor's value at `x`, the axis's own field of the flat index
    fn at(&self, x: usize) -> i64 {
        match self {
            BitForm::Always => 1,
            BitForm::AllZero(bits) => i64::from(bits.iter().all(|b| (x >> b) & 1 == 0)),
            BitForm::NotAllOne(bits) => i64::from(!bits.iter().all(|b| (x >> b) & 1 == 1)),
        }
    }
}
pub(crate) fn support_indicator(s: &Shape, dom: Dom) -> Vec<i64> {
    let mut v = vec![0i64; s.size(dom)];
    for i in Geom::new(s).support(dom) {
        v[i] = 1;
    }
    v
}
pub(crate) fn closed_form_indicator(s: &Shape, dom: Dom) -> Option<(Vec<i64>, Vec<(usize, BitForm)>)> {
    let (t_pad, d_pad, f_pad, dh) = (s.t_pad, s.d_pad, s.f_pad, s.head_dim);
    // the padded head slots are the last `per - g` of each key-value group,
    // so the head factor lives on the LOW bits of the slot index
    let per = s.h_pad / s.kv_heads;
    let head = || BitForm::of(s.q_heads / s.kv_heads, per);
    // `(stride of the axis in the flat index, its factor)`, axis by axis
    let axes: Vec<(usize, Option<BitForm>)> = match dom {
        Dom::T => vec![(1, BitForm::of(s.tokens, t_pad))],
        Dom::D => vec![(1, BitForm::of(s.width, d_pad)), (d_pad, BitForm::of(s.tokens, t_pad))],
        Dom::F => vec![(1, BitForm::of(s.hidden, f_pad)), (f_pad, BitForm::of(s.tokens, t_pad))],
        Dom::Kv => vec![(s.kv_heads * dh, BitForm::of(s.tokens, t_pad))],
        // `Dom::Q` is `(t, slot, i')`: the head factor sits above `log2(dh)`
        // NATIVE R12 (F2): its row stride is the QUERY width `q_pad`
        Dom::Q => vec![(dh, head()), (s.q_pad(), BitForm::of(s.tokens, t_pad))],
        Dom::Ht => vec![(1, BitForm::of(s.tokens, t_pad)), (t_pad, head())],
        Dom::S => vec![(1, BitForm::of(s.tokens, t_pad)), (t_pad, BitForm::of(s.tokens, t_pad)), (t_pad * t_pad, head())],
        Dom::L => vec![(1, BitForm::of(s.tokens, t_pad)), (t_pad, BitForm::of(3 * LIMBS_ISQRT, s.size(dom) / t_pad))],
        Dom::Tab => vec![(1, BitForm::of(U8_LEN, s.size(dom)))],
        // NATIVE R9: (h, t | k), unpadded on a DD profile (`check_dd_geometry`)
        Dom::Dd => vec![(1, BitForm::of(s.dd_cap.max(1), s.dd_cap.max(1))), (s.dd_cap.max(1), BitForm::of(s.tokens, t_pad)), (t_pad * s.dd_cap.max(1), head())],
    };
    let mut factors = Vec::new();
    for (stride, form) in axes {
        let form = form?;
        if form != BitForm::Always {
            factors.push((stride.trailing_zeros() as usize, form));
        }
    }
    let mut v = vec![1i64; s.size(dom)];
    for (x, e) in v.iter_mut().enumerate() {
        for (shift, form) in &factors {
            *e *= form.at(x >> shift);
        }
    }
    Some((v, factors))
}
pub(crate) fn indicator_table(s: &Shape, dom: Dom) -> Vec<i64> {
    match closed_form_indicator(s, dom) {
        Some((v, _)) => v,
        None => support_indicator(s, dom),
    }
}
pub(crate) fn pad_zero_host(dom: Dom) -> usize {
    match dom {
        Dom::T => SC_TZC,
        Dom::Ht => SC_SZC,
        Dom::L => SC_LZC,
        Dom::D => SC_DZC,
        Dom::Q => SC_QZC,
        Dom::Kv => SC_KVZC,
        Dom::S => SC_SZC,
        Dom::F => SC_FZC,
        Dom::Tab => SC_TAB,
        // NATIVE R9: the dictionary's own zero-check (a DD profile's
        // dictionary never pads, so it never hosts a term)
        Dom::Dd => SC_DD,
    }
}
pub(crate) fn a_rule(s: &Shape, ids: &Ids, plane: usize) -> Option<Rule> {
    let dom = ids.dom(plane);
    if dom == Dom::F && super::b3_features::pieces(s).is_some() {return None;}
    if !s.pads(dom) {
        return None;
    }
    // W16 (D54): a range sub-plane whose every entry is a true table row has
    // no padded copy to hold at zero (EXEMPT, as `A_E` is for its genuine
    // row); a narrower family is ZERO above its own support, under its own
    // indicator in `SC_TAB` (`argument_accuracy::tab_w16`)
    if let Some(f) = ids.accuracy().ok().and_then(|a| a.range_fam_of(plane)) {
        return Some(if super::range16::full(f, s.log_cols) { Rule::Exempt } else { Rule::Zero });
    }
    if ids.is_multiplicity(plane) {
        // the three histograms are `Dom::Tab` planes and ARE proved zero
        // above index 255 — that is what makes the P-3 lift safe
        return Some(Rule::Zero);
    }
    if plane == ids.at(A_E) {
        return Some(Rule::Exempt);
    }
    Some(Rule::Zero)
}
pub(crate) fn h_rule(s: &Shape, doms: &[Dom], plane: usize) -> Option<Rule> {
    if doms[plane] == Dom::F && super::b3_features::pieces(s).is_some() {return None;}
    if !s.pads(doms[plane]) {
        return None;
    }
    let n = doms.len();
    if plane == n - 1 {
        return Some(Rule::None);
    }
    // W16 (D54): the range families' table helpers sit between the three and
    // `u`, one per sub-plane, with the multiplicity's rule (`a_rule`)
    let range = super::range16::sub_planes(&s.range_families());
    if plane >= n - 1 - range.len() {
        let (f, _) = range[plane - (n - 1 - range.len())];
        return Some(if super::range16::full(f, s.log_cols) { Rule::Exempt } else { Rule::Zero });
    }
    if plane >= n - 4 - range.len() {
        return Some(Rule::Zero);
    }
    Some(Rule::Exempt)
}
pub(crate) fn zero_rule_a_planes(s: &Shape, ids: &Ids, dom: Dom) -> Vec<usize> {
    if !s.carries_pad_rule() {
        return Vec::new();
    }
    (0..ids.n_a()).filter(|p| ids.dom(*p) == dom && a_rule(s, ids, *p) == Some(Rule::Zero)).collect()
}
pub(crate) fn zero_rule_h_planes(s: &Shape, dom: Dom) -> Vec<usize> {
    if !s.carries_pad_rule() {
        return Vec::new();
    }
    let doms = s.h_plane_doms();
    (0..doms.len()).filter(|p| doms[*p] == dom && h_rule(s, &doms, *p) == Some(Rule::Zero)).collect()
}
}
pub mod witness {use super::{shape::Shape,layout::*};const LIMBS_ISQRT:usize=3;
pub(super) struct Geom<'a> {
    s: &'a Shape,
    /// true extents
    t: usize,
    d: usize,
    f: usize,
    hq: usize,
    hkv: usize,
    dh: usize,
    half: usize,
    /// padded strides
    t_pad: usize,
    d_pad: usize,
    /// NATIVE R12 (F2): the padded QUERY width `h_pad * head_dim`, the row
    /// stride of `Dom::Q` (equal to `d_pad` at every profile before R12)
    q_pad: usize,
    f_pad: usize,
    h_pad: usize,
    kvw: usize,
    group: usize,
    /// byte-limb counts of the two integer windows
    ln: usize,
    ls: usize,
    lp: usize,
}
impl<'a> Geom<'a>{
    pub(super) fn new(s: &'a Shape) -> Geom<'a> {
        Geom {
            s,
            t: s.tokens,
            d: s.width,
            f: s.hidden,
            hq: s.q_heads,
            hkv: s.kv_heads,
            dh: s.head_dim,
            half: s.head_dim / 2,
            t_pad: s.t_pad,
            d_pad: s.d_pad,
            q_pad: s.q_pad(),
            f_pad: s.f_pad,
            h_pad: s.h_pad,
            kvw: s.kv_heads * s.head_dim,
            group: s.q_heads / s.kv_heads,
            ln: s.limbs_norm(),
            ls: s.limbs_sigma_s(),
            lp: s.limbs_p(),
        }
    }
    pub(super) fn support(&self, dom: Dom) -> Vec<usize> {
        let mut v = Vec::with_capacity(self.s.true_size(dom));
        match dom {
            Dom::D => {
                for t in 0..self.t {
                    for i in 0..self.d {
                        v.push(self.dix(t, i));
                    }
                }
            }
            // `Dom::Q` (row stride `q_pad`; `== d_pad` before R12) is NOT
            // `Dom::D`'s support (§3.7a note 1): `D` pads the top of each token's row,
            // `Q` pads one head slot per key-value group. The order is
            // `(t, h, i')` with `h` the LOGICAL head, which is the order the
            // reference kernel lays its `q8` / `o8` buffers out in.
            Dom::Q => {
                for t in 0..self.t {
                    for h in 0..self.hq {
                        for i in 0..self.dh {
                            v.push(self.qix(t, self.slot(h), i));
                        }
                    }
                }
            }
            Dom::Kv => {
                for t in 0..self.t {
                    for kv in 0..self.hkv {
                        for i in 0..self.dh {
                            v.push(self.kvix(t, kv, i));
                        }
                    }
                }
            }
            Dom::S => {
                for h in 0..self.hq {
                    for t in 0..self.t {
                        for j in 0..self.t {
                            v.push(self.six(self.slot(h), t, j));
                        }
                    }
                }
            }
            Dom::F => {
                for t in 0..self.t {
                    for j in 0..self.f {
                        v.push(self.fix(t, j));
                    }
                }
            }
            Dom::T => v.extend(0..self.t),
            Dom::Ht => {
                for h in 0..self.hq {
                    for t in 0..self.t {
                        v.push(self.htix(self.slot(h), t));
                    }
                }
            }
            Dom::L => {
                for k in 0..3 * LIMBS_ISQRT {
                    for t in 0..self.t {
                        v.push(self.lix(k, t));
                    }
                }
            }
            Dom::Tab => v.extend(0..U8_LEN),
            // NATIVE R9: a DD profile's dictionary is unpadded
            // (`Shape::check_dd_geometry`): every slot of every row is support
            Dom::Dd => v.extend(0..self.s.size(Dom::Dd)),
        }
        v
    }
    pub(super) fn slot(&self, h: usize) -> usize {
        self.s.head_slot(h)
    }
    fn dix(&self, t: usize, i: usize) -> usize {
        t * self.d_pad + i
    }
    fn qix(&self, t: usize, sl: usize, i: usize) -> usize {
        t * self.q_pad + sl * self.dh + i
    }
    fn kvix(&self, t: usize, kv: usize, i: usize) -> usize {
        t * self.kvw + kv * self.dh + i
    }
    fn six(&self, h: usize, t: usize, j: usize) -> usize {
        (h * self.t_pad + t) * self.t_pad + j
    }
    fn fix(&self, t: usize, j: usize) -> usize {
        t * self.f_pad + j
    }
    fn htix(&self, h: usize, t: usize) -> usize {
        h * self.t_pad + t
    }
    fn lix(&self, k: usize, t: usize) -> usize {
        k * self.t_pad + t
    }
}
pub(super) fn half(sh: u32) -> i64 {
    if sh == 0 {
        0
    } else {
        1i64 << (sh - 1)
    }
}}

pub mod accuracy_fold {use super::{shape::Shape,accuracy_public::AccuracyPublic};use crate::field::Fp2;
 pub enum Site{Q,K,V,O,Gate,Up,Down}pub enum Axis{Rows,Columns}
 pub fn coefficients(_: &Shape,_:&AccuracyPublic,_:Site)->Result<Vec<u64>,String>{Ok(vec![])}
 pub fn fold(_:&[i8],rows:usize,cols:usize,axis:Axis,_:&[u64],_:&[Fp2])->Result<Vec<Fp2>,String>{Ok(vec![Fp2::ZERO;match axis{Axis::Rows=>cols,Axis::Columns=>rows}])}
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
      norm_ceps:1,norm_cn_a:4000+b.norm_tn as i64,norm_cn_m:5000+b.qkv as i64,norm_tn:b.norm_tn,sh_qkv:b.qkv,sh_s:b.score,sh_o:b.pv,sh_ao:b.ao,sh_g:b.gate,sh_h:b.product,sh_z:b.down};
   println!("{{\"valid\":true,\"profile\":{profile:?},\"base\":{},\"gate\":{gate},\"wrho\":{wrho},\"all_case\":{}}}",base_json(b),private_block::argument::render_all_case(&sh));
  }}}
 }
 for b in[BaseShifts{norm_tn:8,..base},BaseShifts{qkv:0,..base},BaseShifts{qkv:1,..base},BaseShifts{score:4,..base},BaseShifts{pv:14,..base},BaseShifts{ao:2,..base},BaseShifts{gate:0,..base},BaseShifts{up:1,..base},BaseShifts{product:12,..base},BaseShifts{down:2,..base}]{
  assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_err());println!("{{\"valid\":false,\"base\":{}}}",base_json(b));
 }
}
