#![allow(dead_code,unused_imports)]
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
pub mod range16 {use super::accuracy_precision::{Stack,Precision};use super::layout::{LkTag,SH_ROPE};const SCORE255_ENTRIES:usize=255;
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
#[derive(Clone,Copy,Debug)]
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
pub mod b3_features {use super::{shape::Shape,layout::Dom};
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
}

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
   println!("{{\"valid\":true,\"profile\":{profile:?},\"base\":{},\"gate\":{gate},\"wrho\":{wrho},\"geometry\":{}}}",base_json(b),geometry(&sh));
  }}}
 }
 for b in[BaseShifts{norm_tn:8,..base},BaseShifts{qkv:0,..base},BaseShifts{qkv:1,..base},BaseShifts{score:4,..base},BaseShifts{pv:14,..base},BaseShifts{ao:2,..base},BaseShifts{gate:0,..base},BaseShifts{up:1,..base},BaseShifts{product:12,..base},BaseShifts{down:2,..base}]{
  assert!(private_block::accuracy_precision::derive(Stack::LowH24,b).is_err());println!("{{\"valid\":false,\"base\":{}}}",base_json(b));
 }
}
