//! D27 backend-only tier accounting, version 1 of the reviewed R14 bound.
//! No classifier/token, privacy, hash-collision or grinding guarantee is added.
//! The PCS ceiling and CFS lemma retain REVIEW_R14's explicit assumptions.
use super::{layout::{lookups_at, Dom, Ids}, split_profile::SplitProfile};
use crate::{merkle::Digest, zk};

const P: u128 = 0xffff_ffff_0000_0001;
const PCS_CEILING: u128 = 4096; // REVIEW_R14 §3 A5, carried, not re-derived.
const VERSION: &[u8] = b"hashline/private-block/split-r14/backend-tier-accounting/v1\0";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Tier { Mvp95, Bits100, Bits128 }
impl Tier {
    pub(crate) fn bits(self) -> u64 {
        match self { Self::Mvp95 => 95, Self::Bits100 => 100, Self::Bits128 => 128 }
    }
    pub(crate) fn parse(value: &str) -> Result<Self, String> {
        match value {
            "95" => Ok(Self::Mvp95), "100" => Ok(Self::Bits100), "128" => Ok(Self::Bits128),
            _ => Err("R14 security: expected tier 95, 100 or 128".into()),
        }
    }
    pub(crate) fn from_code(value: u64) -> Result<Self, String> {
        match value { 95 => Ok(Self::Mvp95), 100 => Ok(Self::Bits100), 128 => Ok(Self::Bits128),
            _ => Err("R14 security: unknown tier code".into()) }
    }
}

/// ceil((num / den) * 2^128), with no float or wide-integer dependency.
/// Both operands are below 2^128 and num < den. Each step performs binary
/// long division; the carry case is an exact wrapping subtraction.
fn fraction_units(num: u128, den: u128) -> Result<u128, String> {
    if den == 0 || num >= den { return Err("R14 security: invalid probability fraction".into()); }
    let (mut remainder, mut q) = (num, 0u128);
    for _ in 0..128 {
        let carry = remainder >> 127;
        remainder <<= 1;
        q <<= 1;
        if carry != 0 || remainder >= den {
            remainder = remainder.wrapping_sub(den);
            q |= 1;
        }
    }
    q.checked_add(u128::from(remainder != 0)).ok_or("R14 security: rounded probability overflow".into())
}
/// ceil(value * num / den). Splitting at den avoids a 256-bit product.
fn scale_up(value: u128, num: u128, den: u128) -> Result<u128, String> {
    if den == 0 || num > den { return Err("R14 security: invalid probability scale".into()); }
    let whole = (value / den).checked_mul(num);
    let tail = (value % den).checked_mul(num).and_then(|v| v.checked_add(den - 1));
    whole.and_then(|w| tail.and_then(|t| w.checked_add(t / den)))
        .ok_or("R14 security: probability scale overflow".into())
}
fn power_units(num: u128, den: u128, exponent: usize) -> Result<u128, String> {
    if exponent == 0 || exponent > 4096 { return Err("R14 security: unsupported column count".into()); }
    let mut value = fraction_units(num, den)?;
    for _ in 1..exponent { value = scale_up(value, num, den)?; }
    Ok(value)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Params { n: u64, rate: u64, q: u64, mask_n: u64, mask_dom: u64, mask_q: u64 }
impl Params {
    fn of(p: &SplitProfile) -> Result<Self, String> {
        let sh = p.base();
        if sh.inv_rate != sh.endpoint_inv_rate || sh.log_cols != sh.endpoint_log_n {
            return Err("R14 security: distinct endpoint/core parameters need separate accounting".into());
        }
        Ok(Self { n: p.layout().n as u64, rate: sh.inv_rate as u64, q: sh.opened_cols as u64,
            mask_n: 1 << zk::MASK_LOG_MSG, mask_dom: 1 << zk::MASK_LOG_DOM, mask_q: zk::MASK_Q as u64 })
    }
}

pub(crate) struct Counter {
    params: Option<Params>, blocks: u64, tokens: u64, dd: bool,
    lookup: u128, sumcheck: u128, zerocheck: u128,
}
impl Counter {
    pub(crate) fn new() -> Self {
        Self { params: None, blocks: 0, tokens: 0, dd: false, lookup: 0, sumcheck: 0, zerocheck: 0 }
    }
    /// Caller authenticates the public block before supplying its group count.
    pub(crate) fn add(&mut self, p: &SplitProfile, groups: usize) -> Result<(), String> {
        let sh = p.base();
        let params = Params::of(p)?;
        if groups == 0 || groups > 4 || self.blocks >= 128 {
            return Err("R14 security: group/block count outside the reviewed R14 family".into());
        }
        if let Some(old) = self.params {
            if old != params || self.tokens != sh.tokens as u64 || self.dd != (sh.dd_cap > 0) {
                return Err("R14 security: mixed geometry needs separate accounting".into());
            }
        }
        let ids = Ids::new(sh)?;
        let bytes = sh.lookup_doms().into_iter().map(|dom| {
            let size = match dom {
                Dom::D => sh.tokens * sh.width, Dom::F => sh.tokens * sh.hidden,
                _ => sh.size(dom),
            };
            (lookups_at(sh, &ids, dom).len() as u128) * size as u128
        }).sum::<u128>();
        let exp = sh.size(Dom::S) as u128;
        let act = (sh.tokens * sh.hidden) as u128;
        let dd_queries = if sh.dd_cap > 0 { exp } else { 0 };
        let dd_table = if sh.dd_cap > 0 { sh.size(Dom::Dd) as u128 } else { 0 };
        let queries = bytes + exp + act + dd_queries;
        if queries >= P { return Err("R14 security: query counts can wrap the base field".into()); }
        let table = 512 + 4096 * groups as u128 + dd_table;
        self.lookup += queries + 4 * table - 1;
        for slot in &p.layout().slots {
            self.sumcheck += ((slot.main + slot.ext) * slot.degree) as u128;
            self.zerocheck += (3 * (slot.main + slot.ext) + 3) as u128;
        }
        self.params = Some(params);
        self.blocks += 1;
        self.tokens = sh.tokens as u64;
        self.dd = sh.dd_cap > 0;
        Ok(())
    }
    pub(crate) fn finish(self, tier: Tier) -> Result<Claim, String> {
        // D27 authorizes MVP implementation now; the other tiers are policy
        // names only until new profiles/levers receive their own review.
        if tier != Tier::Mvp95 { return Err("R14 security: only the MVP 95 tier is implemented".into()); }
        let params = self.params.ok_or("R14 security: empty workload")?;
        let (n, rate, q) = (u128::from(params.n), u128::from(params.rate), u128::from(params.q));
        let encoded = n.checked_mul(rate).ok_or("R14 security: code size overflow")?;
        if rate < 2 || n + q >= encoded { return Err("R14 security: invalid padded code distance".into()); }
        let regular = 3 * self.blocks + 1;
        let erasure = (encoded - (n + q)) / 3;
        let mask_n = u128::from(params.mask_n);
        let mask_dom = u128::from(params.mask_dom);
        if 2 * mask_n >= mask_dom { return Err("R14 security: invalid mask code distance".into()); }
        let pcs = u128::from(regular) * (erasure + 1 + PCS_CEILING)
            + u128::from(self.blocks) * (2 * mask_n + 1 + PCS_CEILING);
        let field = fraction_units(self.lookup + self.sumcheck + self.zerocheck + pcs, P * P)?;
        let column = power_units(2 * encoded + n + q, 3 * encoded, params.q as usize)?
            .checked_mul(u128::from(regular)).ok_or("R14 security: column union overflow")?;
        let mask = power_units(2 * mask_dom + 2 * mask_n, 3 * mask_dom, params.mask_q as usize)?
            .checked_mul(u128::from(self.blocks)).ok_or("R14 security: mask union overflow")?;
        let units = field.checked_add(column).and_then(|v| v.checked_add(mask))
            .ok_or("R14 security: whole-run union overflow")?;
        if units > 1u128 << (128 - tier.bits()) {
            return Err("R14 security: derived whole-run bound does not meet the selected tier".into());
        }
        Ok(Claim { tier, params, blocks: self.blocks, tokens: self.tokens, dd: self.dd,
            lookup: self.lookup, sumcheck: self.sumcheck, zerocheck: self.zerocheck, pcs, units })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Claim {
    tier: Tier, params: Params, blocks: u64, tokens: u64, dd: bool,
    lookup: u128, sumcheck: u128, zerocheck: u128, pcs: u128, units: u128,
}
impl Claim {
    pub(crate) const ENCODED_LEN: usize = 10 * 8 + 5 * 16;
    pub(crate) fn tier(&self) -> Tier { self.tier }
    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(Self::ENCODED_LEN);
        for value in [self.tier.bits(), self.blocks, self.tokens, u64::from(self.dd),
            self.params.n, self.params.rate, self.params.q, self.params.mask_n,
            self.params.mask_dom, self.params.mask_q] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        for value in [self.lookup, self.sumcheck, self.zerocheck, self.pcs, self.units] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        bytes
    }
    pub(crate) fn digest(&self) -> Digest {
        let mut h = blake3::Hasher::new(); h.update(VERSION); h.update(&self.encode()); *h.finalize().as_bytes()
    }
    pub(crate) fn require(&self, minimum: Tier) -> Result<(), String> {
        if self.tier < minimum { Err("R14 security: receipt tier is below the verifier minimum".into()) }
        else { Ok(()) }
    }
    pub(crate) fn json(&self) -> String {
        let ceil_log = 128 - self.units.leading_zeros() as u64 - u64::from(self.units.is_power_of_two());
        format!("{{\"schema\":\"r14-backend-security/1\",\"scope\":\"conditional native backend only; excludes classifier/token stages, privacy, hash-collision and grinding budgets\",\"tier_bits\":{},\"blocks\":{},\"tokens\":{},\"dd\":{},\"bound_units\":\"{}\",\"bound_denominator_power_of_two\":128,\"whole_bits_floor\":{},\"claim_digest\":\"{}\"}}",
            self.tier.bits(), self.blocks, self.tokens, self.dd, self.units, 128 - ceil_log,
            super::trained_block::hex(&self.digest()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::private_block::shape::{self, NormCalibration, Shape};
    #[test]
    fn exact_upward_fraction_arithmetic_and_thresholds() {
        assert_eq!(fraction_units(0, 3).unwrap(), 0);
        assert_eq!(fraction_units(1, 2).unwrap(), 1 << 127);
        assert_eq!(fraction_units(1, 3).unwrap(), u128::MAX / 3 + 1);
        assert_eq!(fraction_units(P * P - 1, P * P).unwrap(), u128::MAX);
        assert_eq!(power_units(1, 2, 95).unwrap(), 1 << 33);
        assert_eq!(power_units(1, 2, 128).unwrap(), 1);
        assert!(fraction_units(1, 1).is_err());
        assert!(scale_up(1, u128::MAX, u128::MAX).is_err());
    }

    #[test]
    fn split_security_integer_vectors_for_independent_fraction_check() {
        let mut state = 0x42e765bf0157deadu128;
        for i in 0..96 {
            state ^= state << 13; state ^= state >> 7; state ^= state << 17;
            let den = state | 1 | (1u128 << 127);
            let num = if i % 3 == 0 { den - 1 } else { state.rotate_left(41) % den };
            let units = fraction_units(num, den).unwrap();
            eprintln!("R14_SECURITY_FRACTION {{\"num\":\"{num}\",\"den\":\"{den}\",\"units\":\"{units}\"}}");
        }
        for (num, den) in [(1, 2), (3, 4), (147712, 196608), (295168, 393216)] {
            for exponent in [1, 2, 95, 128, 256, 4096] {
                let units = power_units(num, den, exponent).unwrap();
                eprintln!("R14_SECURITY_POWER {{\"num\":{num},\"den\":{den},\"exponent\":{exponent},\"units\":\"{units}\"}}");
            }
        }
    }

    #[test]
    fn split_security_counts_for_independent_reviewed_recount() {
        let cal = NormCalibration { tn: 9, cn_a: 100, cn_m: 100, ceps: 1,
            sh_ao: 7, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 6 };
        for profile in [shape::R13_SHIELD_T128_H24, shape::R13_SHIELD_T128_H24_DD,
            shape::R13_SHIELD_T256_H24, shape::R13_SHIELD_T256_H24_DD] {
            let mut mixed = Counter::new();
            let p = SplitProfile::new(Shape::accuracy_trained(profile, &cal, 9, 20).unwrap()).unwrap();
            for k in 0..26 { mixed.add(&p, if k < 12 { 3 } else { 4 }).unwrap(); }
            let mixed = mixed.finish(Tier::Mvp95).unwrap();
            eprintln!("R14_SECURITY_MIXED {{\"tokens\":{},\"dd\":{},\"f_e\":9,\"groups\":{},\"blocks\":26,\"passed\":true,\"claim\":\"{}\"}}",
                p.base().tokens, p.base().dd_cap > 0, format!("{:?}", (0..26).map(|k| if k < 12 { 3 } else { 4 }).collect::<Vec<_>>()),
                crate::private_block::trained_block::hex(&mixed.encode()));
            for fe in [9, 12, 16] {
                let p = SplitProfile::new(Shape::accuracy_trained(profile, &cal, fe, 20).unwrap()).unwrap();
                for groups in 1..=4 {
                    for blocks in [1, 26, 128] {
                        let mut counter = Counter::new();
                        for _ in 0..blocks { counter.add(&p, groups).unwrap(); }
                        let (passed, claim) = match counter.finish(Tier::Mvp95) {
                            Ok(c) => (true, format!("\"{}\"", crate::private_block::trained_block::hex(&c.encode()))),
                            Err(e) => { assert!(e.contains("does not meet")); (false, "null".into()) }
                        };
                        eprintln!("R14_SECURITY_COUNT {{\"tokens\":{},\"dd\":{},\"f_e\":{fe},\"groups\":{groups},\"blocks\":{blocks},\"passed\":{passed},\"claim\":{claim}}}", p.base().tokens, p.base().dd_cap > 0);
                    }
                }
            }
        }
        assert!(Counter::new().finish(Tier::Mvp95).is_err());
    }
}
