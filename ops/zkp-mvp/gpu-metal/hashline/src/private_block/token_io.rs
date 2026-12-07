//! **TOKEN I/O, RUNG R1 (token-I/O R1 lane, 2026-10-17).** The first native
//! rung of proving the next token, built to
//! `results/zk60_token_io_design_20261017/DESIGN.md` v3, section 6.1: the
//! PUBLIC-ROW variant (the prompt fills the public bucket `T`; D26's two-site
//! endpoint is a later rung), the tiny-vocabulary rung (`V = 300`, padded to
//! 512), the trained-calibration development block geometry (`rung_tc`).
//!
//! ONE private run under ONE transcript:
//!
//! ```text
//! [stage IN] -> B_in -> block 0 -> B_1 -> ... -> block L-1 -> B_out -> [stage OUT]
//! ```
//!
//! * stage IN: hidden token ids (sealed in the input token endpoint, row width
//!   2^8 rate 1/8, one site) -> hidden `x_in` (the boundary `B_in`) through
//!   the public int16 embedding table, by the indexed LogUp of the compressed
//!   row (option (b)), BOS forced at position 0 by a clause with its OWN fresh
//!   coefficient (v3, CHECK2 N-1);
//! * the blocks: unchanged; every block stage is an interior stage (its two
//!   IO roles are two-site boundaries, D12a);
//! * stage OUT: `x` = `B_out` row `T - 1` (fixed public row bits), the final
//!   RMSNorm with a uniform gain (D24 window exactly 32 bits), the raw-integer
//!   logits through the public int8 head (virtual, never committed), the
//!   keyed argmax (numpy's first maximum), the hidden next token sealed in the
//!   output token endpoint.
//!
//! Every batched clause of every new slot carries its own fresh challenge
//! (DESIGN v3 3.1, CHECK2 N-3). Every new commitment is opened exactly once.
//!
//! **What this is NOT.** Not a privacy claim (no lane makes one; the G-1..G-7
//! gates of DESIGN 4.2 are owed), not a registered production profile beyond
//! the development rung, not the hidden-length variant. The profile string is
//! new (D17); no existing profile, relation, slot or byte moves.

pub(crate) mod cli;
pub(crate) mod load;
pub(crate) mod run;
pub(crate) mod stage_in;
pub(crate) mod stage_out;
// TOKEN I/O ROUND 12: the classifier variant (DESIGN_CLASSIFIER v2, rung
// R-C1), in new files only: the next-token stages above are untouched
pub(crate) mod classify;
mod classify_joint;
pub(crate) mod classify_run;
// ROUND 12 (R-C1): the classifier CLI (examples/zk60_classify.rs)
pub(crate) mod classify_cli;
/// TOKEN I/O ROUND 13 (rung R-C2): the classifier's tables re-derived from the pinned tied tensor
pub(crate) mod classify_tied;
pub(crate) mod stage_in_c;
pub(crate) mod stage_out_c;
#[cfg(test)]
mod r0_words;
#[cfg(test)]
pub(crate) mod tests;
#[cfg(test)]
mod r2_tests;
#[cfg(test)]
mod r3_tests;
#[cfg(test)]
mod cli_tests;
// TOKEN I/O (round 7): the token-run captures for the privacy gate
#[cfg(test)]
mod capture_tests;
// TOKEN I/O (round 8): the 128-token next-token profiles
#[cfg(test)]
mod t128_tests;
// TOKEN I/O (round 9): F-T1, the token run's sealing pass
#[cfg(test)]
mod r9_tests;
// TOKEN I/O (round 9, the coordinator on t34): runs a prover without the
// sealing check finishes are rejected by the verifier
#[cfg(test)]
mod r9v_tests;
// TOKEN I/O (round 11, review REVIEW6 TR7-5): the CLI's stage-shape
// derivation is the library's at every registered profile
#[cfg(test)]
mod r11_tests;
// TOKEN I/O (round 12, rung R-C1): the classifier variant's tests
#[cfg(test)]
mod classify_tests;
#[cfg(test)]
mod classify_cli_tests;
#[cfg(test)]
mod classify_tied_tests;
// TOKEN I/O (round 12, gate round 16): classifier run captures
#[cfg(test)]
mod classify_capture_tests;
// TOKEN I/O (round 14): REVIEW_R13 N-r13-1 (the library binding) and short items
#[cfg(test)]
mod classify_r14_tests;
// TOKEN I/O (round 15): REVIEW_R14 N-r14-1 (label --expect-total)
#[cfg(test)]
mod classify_r15_tests;
// TOKEN I/O (round 16): the Shieldstral classifier on native R13 (REVIEW_R13 §10)
#[cfg(test)]
mod classify_r16_tests;

/// **THE TOKEN-I/O RUN PROFILES THIS BUILD REGISTERS, with their block shape**
/// (test only): the one list the profile-registry censuses (s24 / s25 / s33)
/// read, so a second token-I/O profile is added to every census in one place.
/// The run uses its BLOCK shape's hash-tag key set, exactly as every block-run
/// profile does (s24 item 4 measures it; review finding TR-7 recorded).
#[cfg(test)]
pub(crate) fn registered_token_runs() -> Vec<(&'static str, Shape)> {
    vec![
        (super::run::RUN_PROFILE_TOKEN_IO_RUNG_TC, Shape::rung_tc(&super::trained_calib_tests::rung_tc_calibration()).expect("the trained-calibration rung")),
        (super::run::RUN_PROFILE_TOKEN_IO_TINYLLAMA_T32, Shape::tinyllama_trained(32, &r2_calibration(), R2_F_E).expect("the trained TinyLlama T32 shape")),
        (super::run::RUN_PROFILE_TOKEN_IO_LLAMA3_8B_T32, Shape::llama3_8b_t32_trained(&r3_calibration(), R3_F_E).expect("the trained Llama-3-8B T32 shape")),
        // TOKEN I/O ROUND 8: the T128 next-token profiles (the T32 profiles'
        // calibrations stand in; each run builds its shape from its export)
        (super::run::RUN_PROFILE_TOKEN_IO_TINYLLAMA_T128, Shape::tinyllama_trained(128, &r2_calibration(), R2_F_E).expect("the trained TinyLlama T128 shape")),
        (super::run::RUN_PROFILE_TOKEN_IO_LLAMA3_8B_T128, Shape::llama3_8b_trained(128, &r3_calibration(), R3_F_E).expect("the trained Llama-3-8B T128 shape")),
    ]
}

/// **R2's block calibration** (test only): the `pg_rot1_b4_T32_cal128`
/// export's ONE profile calibration (`profile.json` `profile_constants`:
/// `tn 10`, `Cn_a 3583`, `Cn_m 2873`, `Ceps 74429`, shifts AO 3 / QKV 8 /
/// score 6 / O 9 / gate 8 / product 14 / down 4). The R2 run itself builds
/// its shape from the export (`TrainedExport::shape_for`); the censuses and
/// the counted layout use these values.
#[cfg(test)]
pub(crate) fn r2_calibration() -> super::shape::NormCalibration {
    super::shape::NormCalibration { tn: 10, cn_a: 3583, cn_m: 2873, ceps: 74_429, sh_ao: 3, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 4 }
}
/// the export's softmax table bits (`f_e 9`)
#[cfg(test)]
pub(crate) const R2_F_E: u32 = 9;

/// **R3's block calibration** (test only): the `llama3_8b_pg_rot1_T32`
/// export's ONE profile calibration (`profile_constants`: `tn 9`, `Cn_a
/// 2266`, `Cn_m 1557`, `Ceps 78617`, shifts AO 3 / QKV 8 / score 6 / O 9 /
/// gate 8 / product 14 / down 5). The R3 run builds its shape from the
/// export; the censuses and the counted layout use these values.
#[cfg(test)]
pub(crate) fn r3_calibration() -> super::shape::NormCalibration {
    super::shape::NormCalibration { tn: 9, cn_a: 2266, cn_m: 1557, ceps: 78_617, sh_ao: 3, sh_qkv: 8, sh_s: 6, sh_o: 9, sh_g: 8, sh_h: 14, sh_z: 5 }
}
/// the 8B export's softmax table bits (`f_e 9`)
#[cfg(test)]
pub(crate) const R3_F_E: u32 = 9;

use super::argument::{build_tables_at, Acc, Cm, Coord, Poly, Priv, Side, SlotProof, Tab, TABLES_PAR_MIN};
use super::layout::SlotKind;
use super::shape::{ColumnRegime, Shape};
use crate::field::{Fp, Fp2, P};
use crate::merkle::Digest;
use crate::mle::{eq_point, eq_table_msb, eval_mle_ext};
use crate::pcs::{OpeningZk, PcsParams, Slice, ZClaim, ZPart};
use crate::sumcheck::{self, masked_terminal, CfsMask, SumcheckProof};
use crate::transcript::Transcript;
use crate::zk::{extension, MaskFunctional, MaskOpening};

// ---------------------------------------------------------------- constants

/// **THE SECURITY TIER'S LEVERS (D27, Victor 2026-10-17 20:22 UTC).** Proofs
/// must eventually be selectable at different security tiers, so every
/// soundness lever of the new stages is a PROFILE PARAMETER carried by the
/// run statement, never a literal of the stage code: the column checks `Q`
/// (= the ZK pads per row), the row width (the B-1 floor) and inverse rate of
/// the stage commitments, the token endpoints' row width and inverse rate,
/// and the extension degree of the field the LogUp challenges live in. The
/// registered R1 profile carries [`Tier::R1_MVP`], today's values. Not a
/// lever here: the mask commitment `M`'s `Q`, which is `zk.rs`'s `MASK_Q` for
/// every stage and block alike (a shared file this lane does not edit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Tier {
    pub name: &'static str,
    /// column checks of every new-stage and token-endpoint opening, and the
    /// ZK pad count of each committed row (`ZkOpts::standard`)
    pub opened_cols: usize,
    /// the row width of `A_in`, `H_in`, `A_out`, `H_out` (DESIGN B-1's floor)
    pub stage_log_n: usize,
    pub stage_inv_rate: usize,
    /// the token endpoints' row width and inverse rate (DESIGN B-1)
    pub ep_log_n: usize,
    pub ep_inv_rate: usize,
    /// the LogUp challenges (alpha, beta, gamma, r_emb) live in F_p^k; k = 2
    /// (`Fp2`) is the only field built
    pub lookup_ext_degree: usize,
}

impl Tier {
    /// The R1 profile's tier: the D27 MVP tier's values as the design fixed
    /// them (stages at 2^12 rate 1/4, 2^-103.69 per opening; token endpoints
    /// at 2^8 rate 1/8, 2^-106.25; Q = 256; F_p^2 challenges). Review R2-4:
    /// the "95" in its name is D27's MVP target at the NAMED workload
    /// (Llama-3-8B T512); what a statement binds and a verifier's policy
    /// compares is the run's own DERIVED figure (93 bits at the R1 rung, 97
    /// at R2), never the name.
    pub(crate) const R1_MVP: Tier = Tier { name: "mvp-95-whole-run (D27)", opened_cols: 256, stage_log_n: 12, stage_inv_rate: 4, ep_log_n: 8, ep_inv_rate: 8, lookup_ext_degree: 2 };

    /// **THE REGISTERED TIERS (review TR-1).** A tier is one of these
    /// constants, name AND levers; a statement naming anything else is
    /// refused by name at the door, on both sides. A new tier is a new entry
    /// here (with its floors checked by the door like every other).
    pub(crate) const REGISTERED: [Tier; 1] = [Tier::R1_MVP];

    /// DESIGN B-1's floors, which every registered tier must meet or beat
    /// (review TR-1): stage commitments at row width >= 2^12 and at most
    /// 2^-103 per opening (2^12 rate 1/4 gives 2^-103.69); token endpoints at
    /// most 2^-106 per opening (2^8 rate 1/8 gives 2^-106.25)
    pub(crate) const B1_STAGE_LOG_N_MIN: usize = 12;
    pub(crate) const B1_STAGE_OPENING_LOG2_MAX: f64 = -103.0;
    pub(crate) const B1_ENDPOINT_OPENING_LOG2_MAX: f64 = -106.0;

    /// what this build can prove at; refused by name otherwise
    pub(crate) fn check(&self) -> Result<(), String> {
        if self.lookup_ext_degree != 2 {
            return Err(format!("token I/O tier {}: LogUp challenges in F_p^{} are not built (only F_p^2)", self.name, self.lookup_ext_degree));
        }
        for (what, log_n, rate) in [("stage", self.stage_log_n, self.stage_inv_rate), ("token endpoint", self.ep_log_n, self.ep_inv_rate)] {
            if !(2..=20).contains(&log_n) || !rate.is_power_of_two() || rate < 2 || log_n + rate.trailing_zeros() as usize > 24 {
                return Err(format!("token I/O tier {}: the {what} row geometry 2^{log_n} rate 1/{rate} is out of range", self.name));
            }
            if self.opened_cols == 0 || self.opened_cols > 1usize << log_n {
                return Err(format!("token I/O tier {}: Q = {} pads exceed the {what} row width 2^{log_n}", self.name, self.opened_cols));
            }
        }
        // the stage-23 invariant: the byte table lifts UP to the row width
        if self.stage_log_n < 8 {
            return Err(format!("token I/O tier {}: the stage row width is below the byte table's natural size", self.name));
        }
        // review TR-2: the column-check lever is closed until a run at
        // Q != MASK_Q is built and tested (the ZK pads of every new row and
        // the mask commitment's own columns are then sized independently)
        if self.opened_cols != crate::zk::MASK_Q {
            return Err(format!("token I/O tier {}: Q = {} column checks; only zk.rs's MASK_Q = {} is built (review TR-2)", self.name, self.opened_cols, crate::zk::MASK_Q));
        }
        // review TR-1: DESIGN B-1's floors
        let (ps, pe) = (self.per_opening_log2(self.stage_log_n, self.stage_inv_rate), self.per_opening_log2(self.ep_log_n, self.ep_inv_rate));
        if self.stage_log_n < Self::B1_STAGE_LOG_N_MIN {
            return Err(format!("token I/O tier {}: stage commitments at row width 2^{} are below DESIGN B-1's floor 2^{}", self.name, self.stage_log_n, Self::B1_STAGE_LOG_N_MIN));
        }
        if ps > Self::B1_STAGE_OPENING_LOG2_MAX {
            return Err(format!("token I/O tier {}: a stage opening at 2^{} rate 1/{} misses with 2^{} (rounded), above DESIGN B-1's floor 2^{}", self.name, self.stage_log_n, self.stage_inv_rate, ps.round() as i64, Self::B1_STAGE_OPENING_LOG2_MAX as i64));
        }
        if pe > Self::B1_ENDPOINT_OPENING_LOG2_MAX {
            return Err(format!("token I/O tier {}: a token endpoint opening at 2^{} rate 1/{} misses with 2^{} (rounded), above DESIGN B-1's floor 2^{}", self.name, self.ep_log_n, self.ep_inv_rate, pe.round() as i64, Self::B1_ENDPOINT_OPENING_LOG2_MAX as i64));
        }
        // review TR-1: a tier is a REGISTERED constant, name and levers
        if !Self::REGISTERED.contains(self) {
            return Err(match Self::REGISTERED.iter().find(|t| t.name == self.name) {
                Some(_) => format!("token I/O tier {}: these levers are not the registered tier's of that name ({})", self.name, self.describe()),
                None => format!("token I/O tier {}: not a registered tier ({})", self.name, self.describe()),
            });
        }
        Ok(())
    }
    pub(crate) fn stage_n(&self) -> usize {
        1 << self.stage_log_n
    }
    pub(crate) fn ep_n(&self) -> usize {
        1 << self.ep_log_n
    }
    pub(crate) fn stage_params(&self) -> PcsParams {
        PcsParams { log_cols: self.stage_log_n as u32, inv_rate: self.stage_inv_rate, num_col_checks: self.opened_cols }
    }
    /// the per-opening miss probability of a commitment at this tier
    /// (column test `(1 - delta/3)^Q`, ZK code `RS(n + Q, n inv_rate)`), log2.
    /// The tier's own stage and token-endpoint commitments are always counted
    /// under D15's delta/3 (`ColumnRegime::GeneralCode`); a run's BLOCK and
    /// boundary openings take the block profile's regime instead
    /// ([`regular_opening_log2`], W16R2 review F6).
    pub(crate) fn per_opening_log2(&self, log_n: usize, inv_rate: usize) -> f64 {
        hiding_opening_log2(log_n, inv_rate, self.opened_cols)
    }
    /// the transcript-bound text (integers only: no float formatting reaches
    /// a transcript)
    pub(crate) fn describe(&self) -> String {
        format!(
            "tier {}: Q={} stage-row 2^{} rate 1/{} token-endpoint-row 2^{} rate 1/{} lookup-field F_p^{}",
            self.name, self.opened_cols, self.stage_log_n, self.stage_inv_rate, self.ep_log_n, self.ep_inv_rate, self.lookup_ext_degree
        )
    }
}

/// The column test's miss probability for one opening of a code of message
/// length `msg` and block length `enc` with `q` opened columns,
/// `(1 - delta / 3)^q`, `delta = 1 - msg / enc` (MEMO_G02 section 2), log2.
pub(crate) fn column_log2(msg: usize, enc: usize, q: usize) -> f64 {
    let delta = 1.0 - msg as f64 / enc as f64;
    q as f64 * (1.0 - delta / 3.0).log2()
}

/// a hiding commitment at row width `2^log_n`, inverse rate `inv_rate` and
/// `q` column checks (= `q` ZK pads per row): `RS(n + q, n inv_rate)`
pub(crate) fn hiding_opening_log2(log_n: usize, inv_rate: usize, q: usize) -> f64 {
    let n = 1usize << log_n;
    column_log2(n + q, n * inv_rate, q)
}

/// the mask commitment `M` (`zk.rs`): `RS(MASK_VEC, MASK_DOM)` with
/// `MASK_Q` column checks, for every stage and block alike (2^-106.25)
pub(crate) fn mask_opening_log2() -> f64 {
    column_log2(MASK_VEC, MASK_DOM, crate::zk::MASK_Q)
}

/// **W16R2 review F6 (D59; lemma check §8 item 5): the column term of one
/// REGULAR hiding opening — a block's `A` / `H`, a boundary, an endpoint —
/// under the regime its block profile is counted at** (`Shape::column_regime`,
/// a profile fact; D27: a tier lever is a profile parameter). The code is
/// `RS(n + q_pad, n inv_rate)` with `q_pad` = `ZkOpts::standard`'s pad count
/// (equal to `q` by construction; the lemma's `K` is `n + q_pad`).
/// * `GeneralCode` (D15, every registered profile): EXACTLY
///   [`hiding_opening_log2`], the same float operations, so no registered
///   statement's whole-run floor (bound in its parameter line) can move.
/// * `UniqueDecoding` (D59, the W16R2 profiles only): BCIKS20 Thm 3.1,
///   `(1 - (e + 1)/N)^q`, `e = floor((N - K)/2)`, `K = n + q_pad`
///   (`shape::column_term_log2`); 2^-113.93 at `n = 2^14`, rate 1/2, `q = 280`.
///   Before F6 a W16R2 opening reached this counter only through the delta/3
///   formula, which prices it at about 2^-72 (wrong, though fail-closed).
/// `M` is never a regular opening here: it keeps [`mask_opening_log2`].
pub(crate) fn regular_opening_log2(regime: ColumnRegime, log_n: usize, inv_rate: usize, q: usize) -> f64 {
    let q_pad = crate::pcs::ZkOpts::standard(&PcsParams { log_cols: log_n as u32, inv_rate, num_col_checks: q }).q_pad;
    match regime {
        ColumnRegime::GeneralCode => hiding_opening_log2(log_n, inv_rate, q_pad),
        ColumnRegime::UniqueDecoding => {
            // the lemma's K = n + q_pad; its Q = q. They are one number
            // (`ZkOpts::standard`); a future split must be counted apart.
            assert_eq!(q_pad, q, "D59: a unique-decoding opening's pad count is not its column count");
            super::shape::column_term_log2(ColumnRegime::UniqueDecoding, log_n, inv_rate, q)
        }
    }
}

/// **W16R2 review F6: the PCS field term of one regular hiding opening,
/// log2, under its regime.** `GeneralCode`: the counters' carried per-opening
/// figure (`run::PCS_FIELD_PER_OPENING_LOG2`, MEMO_G02's 2^-113 at its largest
/// geometry), unchanged. `UniqueDecoding`: Thm 3.1's `N / |F_p^2|` plus the
/// carried PCS ceiling of 4096 (REVIEW_R14 A5; `ACCOUNTING.md`'s count), never
/// below the carried figure: `(N + 4096) / p^2` = 2^-112.83 at `N = 2^15`,
/// above 2^-113, so the carried constant alone would under-count it.
pub(crate) fn regular_opening_field_log2(regime: ColumnRegime, log_n: usize, inv_rate: usize) -> f64 {
    match regime {
        ColumnRegime::GeneralCode => run::PCS_FIELD_PER_OPENING_LOG2,
        ColumnRegime::UniqueDecoding => {
            let nn = ((1usize << log_n) * inv_rate) as f64;
            ((nn + 4096.0).log2() - 2.0 * (P as f64).log2()).max(run::PCS_FIELD_PER_OPENING_LOG2)
        }
    }
}

/// review R2-6: the run profiles whose receipts are the R1 / R2 evidence,
/// whose transcript texts are kept byte for byte
pub(crate) fn legacy_profile_text(run_profile: &str) -> bool {
    run_profile == super::run::RUN_PROFILE_TOKEN_IO_RUNG_TC || run_profile == super::run::RUN_PROFILE_TOKEN_IO_TINYLLAMA_T32
}

/// D25 T4 as amended (2026-10-17 20:21 UTC, option (b)): the head's per-row
/// integer multipliers `m_j` lie in `[1, 2^MULT_BITS]`
/// (`m_j = max(1, round(2^12 s_j / max s))`, fidelity REPORT section 2)
pub(crate) const MULT_BITS: u32 = 12;
/// the fourth LogUp table tag (DESIGN 2.2 (b)): `g_emb = gamma * TAG_EMB`. The
/// three existing tags are 133 (U8), 129 (exp), 134 (act); 135 is unused.
pub(crate) const TAG_EMB: u64 = 135;
/// the byte table's length
pub(crate) const U8_LEN: usize = 256;
/// isqrt limbs of the final norm (`D`, `a1`, `a2`, three bytes each)
pub(crate) const LIMBS_ISQRT: usize = 3;
/// the final norm's remainder limbs (window exactly 32 bits: C-6, no scaled top)
pub(crate) const NORM_LIMBS: usize = 4;
/// the declared classes of the token-I/O constants (DESIGN 4.1, D24 F-1 rule)
pub(crate) const V_MAX: usize = 1 << 17;
pub(crate) const CN_F_MAX: i64 = 1 << 20;
pub(crate) const CEPS_F_MAX: i64 = 1 << 40;
pub(crate) const TN_F_RANGE: std::ops::RangeInclusive<u32> = 1..=16;
/// the widest stage domain the layout admits (2^17 = V_MAX's padded cube)
pub(crate) const MAX_DOM_LOG: usize = 17;

fn clog2(v: usize) -> usize {
    assert!(v > 0, "clog2 of zero");
    v.next_power_of_two().trailing_zeros() as usize
}

fn isqrt_i128(v: i128) -> i128 {
    if v < 2 {
        return v;
    }
    let mut x = 1i128 << (128 - v.leading_zeros()).div_ceil(2);
    loop {
        let y = (x + v / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

fn bit_length(v: i128) -> u32 {
    128 - v.leading_zeros()
}

pub(crate) fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

// ---------------------------------------------------------------- the token profile

/// The selector variant (DESIGN 8, D26 C-a): bound into the run statement so
/// a receipt cannot be re-read under another variant. Only the public row is
/// built at R1; the other two exist so that a verifier configured for them is
/// a DIFFERENT statement (control 22).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelectorVariant {
    PublicRow,
    SealedInInput,
    SealedInOutput,
}

impl SelectorVariant {
    pub(crate) fn tag(self) -> &'static str {
        match self {
            SelectorVariant::PublicRow => "public-row",
            SelectorVariant::SealedInInput => "P-selector-sealed-in-input",
            SelectorVariant::SealedInOutput => "F-selector-sealed-in-output",
        }
    }
}

/// The final norm's constants (DESIGN 3.1 item 2): the block's norm relation
/// with a UNIFORM gain `g0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FinalNorm {
    pub g0: i64,
    pub cn: i64,
    pub tn: u32,
    pub ceps: i64,
}

/// Every public constant the two new stages read, validated at ONE door
/// ([`TokenProfile::new`]) on both sides (D24 F-1 rule: each exportable
/// constant has a declared class; the limb count is DERIVED, never exported).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TokenProfile {
    pub v: usize,
    pub v_pad: usize,
    /// `log2(V_pad)`: the key's shift `2^v`
    pub log_v: usize,
    pub d: usize,
    pub d_pad: usize,
    pub tokens: usize,
    pub t_pad: usize,
    pub bos: u64,
    pub norm: FinalNorm,
    pub wrho: u32,
    pub d_max: i128,
    /// the keyed difference's byte limbs, `ceil(window / 8)` (finding TF-1)
    pub limbs: usize,
    pub window_bits: u32,
    pub emb_digest: Digest,
    pub head_digest: Digest,
    pub variant: SelectorVariant,
    /// the head's per-row multiplier class `[1, 2^mult_bits]` (D25 T4 amended)
    pub mult_bits: u32,
    /// the security tier's levers (D27)
    pub tier: Tier,
}

impl TokenProfile {
    /// **THE TOKEN-I/O DOOR.** Refuses by name every constant outside its
    /// declared class (DESIGN 4.1, D24 F-1; CHECK2 N-2 for BOS; D25 T4 as
    /// amended for the head multipliers; D27 for the tier), on the prover's
    /// AND the verifier's side: both build their statement through here.
    pub(crate) fn new(sh: &Shape, tables: &TokenTables, bos: u64, norm: FinalNorm, variant: SelectorVariant, tier: Tier) -> Result<TokenProfile, String> {
        tier.check()?;
        let v = tables.v;
        if tables.d != sh.width {
            return Err(format!("token I/O: the tables are {} wide, the block width is {}", tables.d, sh.width));
        }
        if let Some((j, m)) = tables.mult.iter().enumerate().find(|(_, m)| !(1..=1i64 << MULT_BITS).contains(*m)) {
            return Err(format!("token I/O: head row {j}'s multiplier {m} is outside its declared class [1, 2^{MULT_BITS}] (D25 T4 as amended)"));
        }
        // review TR-5: the head-word class is DESIGN 3.1's clip, [-127, 127]
        // (the keyed window is derived with 127^2)
        if let Some(i) = tables.head.iter().position(|w| *w == i8::MIN) {
            return Err(format!("token I/O: head word {i} is -128, outside its declared class [-127, 127] (DESIGN 3.1; review TR-5)"));
        }
        let (emb_digest, head_digest) = (tables.emb_digest(), tables.head_digest());
        if !(2..=V_MAX).contains(&v) {
            return Err(format!("token I/O: V = {v} is outside its declared class 2..=2^17"));
        }
        if bos >= v as u64 {
            return Err(format!("token I/O: the BOS constant {bos} is outside its class [0, V) with V = {v} (CHECK2 N-2)"));
        }
        if !(1..=127).contains(&norm.g0) {
            return Err(format!("token I/O: the final norm's uniform gain g0 = {} is outside its class [1, 127]", norm.g0));
        }
        if !(1..=CN_F_MAX).contains(&norm.cn) {
            return Err(format!("token I/O: the final norm's Cn = {} is outside its class [1, 2^20]", norm.cn));
        }
        if !(1..=CEPS_F_MAX).contains(&norm.ceps) {
            return Err(format!("token I/O: the final norm's Ceps = {} is outside its class [1, 2^40]", norm.ceps));
        }
        if !TN_F_RANGE.contains(&norm.tn) {
            return Err(format!("token I/O: the final norm's tn = {} is outside its class 1..=16", norm.tn));
        }
        let (d, d_pad) = (sh.width, sh.d_pad);
        let d_max = isqrt_i128(i128::from(norm.ceps) + d as i128 * 32768 * 32768);
        if 2 * d_max >= 1i128 << (8 * LIMBS_ISQRT) {
            return Err(format!("token I/O: the final norm's D_max {d_max} (or a1 = 2 D_max) leaves the three isqrt byte limbs"));
        }
        let wrho = norm.tn + 1 + bit_length(d_max);
        if wrho != 8 * NORM_LIMBS as u32 {
            return Err(format!(
                "token I/O: the final norm's remainder window tn + 1 + bits(D_max) = {wrho} bits; this rung's plane list is pinned at exactly 32 (D24: tn is per profile, here {} at width {d})",
                31u32.saturating_sub(bit_length(d_max))
            ));
        }
        let v_pad = v.next_power_of_two();
        let log_v = clog2(v_pad);
        // the honest keyed difference over the WHOLE multiplier class:
        // 2^v (2 d 127^2 2^mult_bits) + (V - 1) (DESIGN 3.1, N-3; D25 T4 amended)
        let top = ((2 * d as i128 * 127 * 127 * (1i128 << MULT_BITS)) << log_v) + (v as i128 - 1);
        let window_bits = bit_length(top);
        let limbs = (window_bits as usize).div_ceil(8);
        // no-wrap (DESIGN 4.4 N-2 / N-3): delta in [0, 2^(8 limbs)) and the
        // identity's right side below 2^window, both with p's margin
        if (1u128 << (8 * limbs)) + (1u128 << window_bits) >= u128::from(P) {
            return Err("token I/O: the keyed difference's limbs and window wrap the field".into());
        }
        // THE STAGE LAYOUT (R2, multi-row planes): every stage domain at its
        // own log, its padded size lifted UP to the stage row width (P-3);
        // a domain wider than one row spans whole rows. The input token
        // endpoint's plane must fit the position domain `Ti` it is read on
        let lt = tier.stage_log_n;
        let ti_log = clog2(sh.t_pad).max(lt);
        if clog2(sh.t_pad.max(tier.ep_n())) > ti_log {
            return Err(format!("token I/O: the input token endpoint ({} words) is wider than the position domain 2^{ti_log}", sh.t_pad.max(tier.ep_n())));
        }
        if clog2(d_pad).max(lt) > MAX_DOM_LOG || log_v.max(lt) > MAX_DOM_LOG {
            return Err(format!("token I/O: a stage domain exceeds 2^{MAX_DOM_LOG} words (d_pad {d_pad}, V_pad {v_pad})"));
        }
        Ok(TokenProfile { v, v_pad, log_v, d, d_pad, tokens: sh.tokens, t_pad: sh.t_pad, bos, norm, wrho, d_max, limbs, window_bits, emb_digest, head_digest, variant, mult_bits: MULT_BITS, tier })
    }

    // ---- the stage domains (DESIGN 2.3 / 3.1, the counter's domains): each
    //      at its natural padded size lifted UP to the stage row width (the
    //      P-3 lift). At R1 every one is the row width (one row per plane);
    //      at TinyLlama `Voc` and `Vo` are 2^15 (eight rows per plane).
    /// stage IN's position domain `Ti` (`tok`, `h_q`)
    pub(crate) fn ti_log(&self) -> usize {
        clog2(self.t_pad).max(self.tier.stage_log_n)
    }
    /// stage IN's vocabulary domain `Voc` (`m`, `h_tab`, the table)
    pub(crate) fn voc_log(&self) -> usize {
        self.log_v.max(self.tier.stage_log_n)
    }
    /// stage OUT's isqrt limb domain `Lo` (nine sub-planes over `To`'s two entries)
    pub(crate) fn lo_log(&self) -> usize {
        clog2(2 * 3 * LIMBS_ISQRT).max(self.tier.stage_log_n)
    }
    /// stage OUT's channel domain `Do` (`x`, `y`, the norm limbs)
    pub(crate) fn do_log(&self) -> usize {
        clog2(self.d_pad).max(self.tier.stage_log_n)
    }
    /// stage OUT's vocabulary domain `Vo` (`e`, the keyed-difference limbs)
    pub(crate) fn vo_log(&self) -> usize {
        self.log_v.max(self.tier.stage_log_n)
    }
    /// stage OUT's byte-table domain `Tab`
    pub(crate) fn tab_log(&self) -> usize {
        clog2(U8_LEN).max(self.tier.stage_log_n)
    }

    /// the input token endpoint's plane: `tok` over `max(row width, T_pad)`
    /// words (public-row variant)
    pub(crate) fn in_ep_words(&self) -> usize {
        self.t_pad.max(self.tier.ep_n())
    }
    /// the output token endpoint's plane: one id in one row (mode i)
    pub(crate) fn out_ep_words(&self) -> usize {
        self.tier.ep_n()
    }

    /// the canonical text, absorbed through the run's parameter line and
    /// calibration identity. Review R2-6 / R2-4: the two profiles whose
    /// receipts are the R1 and R2 evidence keep their text byte for byte
    /// (it opens with the literal `token-io R1:`); every later profile opens
    /// with `token-io:` and says what the tier's name refers to.
    pub(crate) fn describe_under(&self, run_profile: &str) -> String {
        let legacy = legacy_profile_text(run_profile);
        let tail = if legacy { "" } else { " (the tier's name refers to the D27 named workload, Llama-3-8B T512; the binding figure is the run statement's derived whole-run figure)" };
        format!(
            "{} V={} V_pad={} d={} d_pad={} T={} BOS={} final-norm g0={} cn={} tn={} ceps={} wrho={} dmax={} head-words=[-127,127] head-multipliers=[1,2^{}] keyed-window={} byte-limbs={} no-pin embedding={} head={} variant={} mode=next-token {}{tail}",
            if legacy { "token-io R1:" } else { "token-io:" },
            self.v,
            self.v_pad,
            self.d,
            self.d_pad,
            self.tokens,
            self.bos,
            self.norm.g0,
            self.norm.cn,
            self.norm.tn,
            self.norm.ceps,
            self.wrho,
            self.d_max,
            self.mult_bits,
            self.window_bits,
            self.limbs,
            hex(&self.emb_digest),
            hex(&self.head_digest),
            self.variant.tag(),
            self.tier.describe()
        )
    }

    pub(crate) fn digest_under(&self, run_profile: &str) -> Digest {
        let mut h = blake3::Hasher::new();
        h.update(b"hashline/token-io/profile/v1");
        let s = self.describe_under(run_profile);
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        *h.finalize().as_bytes()
    }
}

// ---------------------------------------------------------------- the public tables

/// The public tables of the run: the int16 embedding (`V x d`, rotation and
/// `s_in` already applied, TOKEN_IO_SPEC), the int8 head `W'` (`V x d`) and
/// its per-row integer multipliers `m_j` (D25 T4 as amended): the logits are
/// `l_j = m_j (y . W'_j)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TokenTables {
    pub v: usize,
    pub d: usize,
    pub emb: Vec<i16>,
    pub head: Vec<i8>,
    pub mult: Vec<i64>,
}

impl TokenTables {
    pub(crate) fn new(v: usize, d: usize, emb: Vec<i16>, head: Vec<i8>, mult: Vec<i64>) -> Result<TokenTables, String> {
        if emb.len() != v * d || head.len() != v * d || mult.len() != v {
            return Err(format!("token I/O tables: the embedding has {} and the head {} words, the multipliers {}; V x d is {}", emb.len(), head.len(), mult.len(), v * d));
        }
        Ok(TokenTables { v, d, emb, head, mult })
    }

    pub(crate) fn emb_digest(&self) -> Digest {
        if crate::private_block::a30_b3par() {
            use crate::private_block::{a21_tree_digest, A21Piece, A21_LEAF};
            return a21_tree_digest(
                vec![
                    A21Piece::Borrowed(b"hashline/token-io/embedding-int16/v1"),
                    A21Piece::Bytes((self.v as u64).to_le_bytes().to_vec()),
                    A21Piece::Bytes((self.d as u64).to_le_bytes().to_vec()),
                    A21Piece::Words16Le(&self.emb),
                ],
                A21_LEAF,
            );
        }
        let mut h = blake3::Hasher::new();
        h.update(b"hashline/token-io/embedding-int16/v1");
        h.update(&(self.v as u64).to_le_bytes());
        h.update(&(self.d as u64).to_le_bytes());
        for w in &self.emb {
            h.update(&w.to_le_bytes());
        }
        *h.finalize().as_bytes()
    }

    pub(crate) fn head_digest(&self) -> Digest {
        if crate::private_block::a30_b3par() {
            use crate::private_block::{a21_tree_digest, A21Piece, A21_LEAF};
            return a21_tree_digest(
                vec![
                    A21Piece::Borrowed(b"hashline/token-io/head-int8-per-row-multipliers/v1"),
                    A21Piece::Bytes((self.v as u64).to_le_bytes().to_vec()),
                    A21Piece::Bytes((self.d as u64).to_le_bytes().to_vec()),
                    A21Piece::Words(&self.head),
                    A21Piece::Words64Le(&self.mult),
                ],
                A21_LEAF,
            );
        }
        let mut h = blake3::Hasher::new();
        h.update(b"hashline/token-io/head-int8-per-row-multipliers/v1");
        h.update(&(self.v as u64).to_le_bytes());
        h.update(&(self.d as u64).to_le_bytes());
        for w in &self.head {
            h.update(&[*w as u8]);
        }
        for m in &self.mult {
            h.update(&m.to_le_bytes());
        }
        *h.finalize().as_bytes()
    }

    /// `l_j = m_j sum_i y_i W'[j][i]` over the true vocabulary: the RAW
    /// integer accumulators times the row multiplier (no requantization)
    pub(crate) fn logits(&self, y: &[i64]) -> Vec<i64> {
        use rayon::prelude::*;
        (0..self.v).into_par_iter().map(|j| self.mult[j] * self.head_row(j).iter().zip(y.iter()).map(|(w, a)| i64::from(*w) * a).sum::<i64>()).collect()
    }

    pub(crate) fn emb_row(&self, tok: usize) -> &[i16] {
        &self.emb[tok * self.d..(tok + 1) * self.d]
    }

    pub(crate) fn head_row(&self, j: usize) -> &[i8] {
        &self.head[j * self.d..(j + 1) * self.d]
    }

    /// `E~(v, r)` for every true row: `sum_{i < d} eq(r)[i] E[v][i]` over the
    /// `d_pad` columns (pad columns zero). The verifier's `O(V d)` fold.
    /// R3: parallel over the embedding rows (525 M words at Llama-3-8B); the
    /// result is the serial fold's, entry for entry (field addition is exact)
    pub(crate) fn emb_fold(&self, r: &[Fp2]) -> Vec<Fp2> {
        use rayon::prelude::*;
        let e = eq_table_msb(r);
        (0..self.v)
            .into_par_iter()
            .map(|v| self.emb_row(v).iter().zip(e.iter()).fold(Fp2::ZERO, |a, (w, c)| if *w == 0 { a } else { a.add(c.mul_base(Fp::from_i64(i64::from(*w)))) }))
            .collect()
    }

    /// the serial embedding fold (R2's), kept as the reference of the
    /// parallel one
    #[cfg(test)]
    pub(crate) fn emb_fold_serial(&self, r: &[Fp2]) -> Vec<Fp2> {
        let e = eq_table_msb(r);
        (0..self.v)
            .map(|v| self.emb_row(v).iter().zip(e.iter()).fold(Fp2::ZERO, |a, (w, c)| if *w == 0 { a } else { a.add(c.mul_base(Fp::from_i64(i64::from(*w)))) }))
            .collect()
    }

    /// `Wf[i] = sum_{j < V} w[j] m_j W'[j][i]` over `d_pad` entries (pad
    /// columns zero): the public fold of the per-row-scaled head
    /// R3: parallel over the head rows, per-thread partial columns summed
    /// (exact field addition: the serial fold's result)
    pub(crate) fn head_fold(&self, w: &[Fp2], d_pad: usize) -> Vec<Fp2> {
        use rayon::prelude::*;
        (0..self.v)
            .into_par_iter()
            .fold(
                || vec![Fp2::ZERO; d_pad],
                |mut out, j| {
                    let wj = w[j].mul_base(Fp::from_i64(self.mult[j]));
                    for (i, x) in self.head_row(j).iter().enumerate() {
                        if *x != 0 {
                            out[i] = out[i].add(wj.mul_base(Fp::from_i64(i64::from(*x))));
                        }
                    }
                    out
                },
            )
            .reduce(|| vec![Fp2::ZERO; d_pad], |a, b| a.iter().zip(b.iter()).map(|(x, y)| x.add(*y)).collect())
    }

    /// the serial head fold (R2's), the reference of the parallel one
    #[cfg(test)]
    pub(crate) fn head_fold_serial(&self, w: &[Fp2], d_pad: usize) -> Vec<Fp2> {
        let mut out = vec![Fp2::ZERO; d_pad];
        for j in 0..self.v {
            let wj = w[j].mul_base(Fp::from_i64(self.mult[j]));
            for (i, x) in self.head_row(j).iter().enumerate() {
                if *x != 0 {
                    out[i] = out[i].add(wj.mul_base(Fp::from_i64(i64::from(*x))));
                }
            }
        }
        out
    }
}

// ---------------------------------------------------------------- the stage schedule

#[derive(Clone, Debug)]
pub(crate) struct SlotSpec {
    pub name: &'static str,
    pub main: usize,
    pub ext: usize,
    pub degree: usize,
    pub kind: SlotKind,
    pub a_sites: usize,
    pub h_sites: usize,
    /// claims on the two IO commitments of the stage (`Cm::In` / `Cm::Out`)
    pub io_sites: usize,
}

impl SlotSpec {
    pub(crate) fn terms(&self) -> usize {
        self.a_sites + self.h_sites + self.io_sites
    }
}

/// The declared schedule of one stage: its slots in transcript order, its
/// host groups, and the row width of each of its four commitment roles
/// (`[A, H, In, Out]`, the `Cm` order).
#[derive(Clone, Debug)]
pub(crate) struct StageSched {
    pub label: &'static str,
    pub slots: Vec<SlotSpec>,
    pub hosts: Vec<(usize, Vec<usize>)>,
    pub row_log: [usize; 4],
}

/// One stage's commitment layout: planes contiguous and row aligned, one
/// reserved pair per claim site in slot order, then the proximity pair
/// (exactly the block's rule, `layout.rs`).
#[derive(Clone, Debug)]
pub(crate) struct StageLayout {
    /// the stage commitments' PCS parameters (the tier's, D27)
    pub params: PcsParams,
    pub log_n: usize,
    pub n: usize,
    pub a_log: Vec<usize>,
    pub a_off: Vec<usize>,
    pub a_data_rows: usize,
    pub a_mask_base: usize,
    pub a_prox: usize,
    pub a_rows: usize,
    pub h_log: Vec<usize>,
    pub h_off: Vec<(usize, usize)>,
    pub h_data_rows: usize,
    pub h_mask_base: usize,
    pub h_prox: usize,
    pub h_rows: usize,
    /// the sign each H plane enters the value-0 LogUp sum with (table helpers -1)
    pub h_sign: Vec<i64>,
    /// the zero-sum pair `u`
    pub h_u: usize,
    a_prefix: Vec<usize>,
    h_prefix: Vec<usize>,
    pub sched: StageSched,
}

fn rows_of(log: usize, log_n: usize) -> usize {
    std::cmp::max(1, (1usize << log) >> log_n)
}

impl StageLayout {
    pub(crate) fn new(params: PcsParams, a_log: Vec<usize>, h_log: Vec<usize>, h_sign: Vec<i64>, h_u: usize, sched: StageSched) -> StageLayout {
        let log_n = params.log_cols as usize;
        let n = 1usize << log_n;
        let mut row = 0usize;
        let mut a_off = Vec::with_capacity(a_log.len());
        for l in &a_log {
            a_off.push(row * n);
            row += rows_of(*l, log_n);
        }
        let a_data_rows = row;
        let ns = sched.slots.len();
        let (mut a_prefix, mut h_prefix) = (vec![0usize; ns + 1], vec![0usize; ns + 1]);
        for (s, sp) in sched.slots.iter().enumerate() {
            a_prefix[s + 1] = a_prefix[s] + sp.a_sites;
            h_prefix[s + 1] = h_prefix[s] + sp.h_sites;
        }
        let a_mask_base = a_data_rows;
        let a_prox = a_mask_base + 2 * a_prefix[ns];
        let a_rows = a_prox + 2;
        let mut row = 0usize;
        let mut h_off = Vec::with_capacity(h_log.len());
        for l in &h_log {
            let r = rows_of(*l, log_n);
            h_off.push((row * n, (row + r) * n));
            row += 2 * r;
        }
        let h_data_rows = row;
        let h_mask_base = h_data_rows;
        let h_prox = h_mask_base + 2 * h_prefix[ns];
        let h_rows = h_prox + 2;
        StageLayout { params, log_n, n, a_log, a_off, a_data_rows, a_mask_base, a_prox, a_rows, h_log, h_off, h_data_rows, h_mask_base, h_prox, h_rows, h_sign, h_u, a_prefix, h_prefix, sched }
    }

    pub(crate) fn a_sites_total(&self) -> usize {
        self.a_prefix[self.sched.slots.len()]
    }
    pub(crate) fn h_sites_total(&self) -> usize {
        self.h_prefix[self.sched.slots.len()]
    }
    pub(crate) fn a_site(&self, slot: usize, k: usize) -> Result<usize, String> {
        if k >= self.sched.slots[slot].a_sites {
            return Err(format!("token I/O {}: undeclared A site {k} in slot {slot}", self.sched.label));
        }
        Ok(self.a_mask_base + 2 * (self.a_prefix[slot] + k))
    }
    pub(crate) fn h_site(&self, slot: usize, k: usize) -> Result<usize, String> {
        if k >= self.sched.slots[slot].h_sites {
            return Err(format!("token I/O {}: undeclared H site {k} in slot {slot}", self.sched.label));
        }
        Ok(self.h_mask_base + 2 * (self.h_prefix[slot] + k))
    }
    pub(crate) fn a_site_rows(&self) -> Vec<usize> {
        (self.a_mask_base..self.a_prox).collect()
    }
    pub(crate) fn h_site_rows(&self) -> Vec<usize> {
        (self.h_mask_base..self.h_prox).collect()
    }
    pub(crate) fn h_u_rows(&self) -> [usize; 2] {
        let (re, im) = self.h_off[self.h_u];
        [re / self.n, im / self.n]
    }
    pub(crate) fn m_rows(&self) -> usize {
        2 * self.sched.slots.len() + 4
    }
    pub(crate) fn mask_specs(&self) -> Vec<(usize, usize)> {
        self.sched.slots.iter().map(|s| (s.main + s.ext, s.degree)).collect()
    }
    /// committed elements `(A + H rows) * n` — the counter's "elements"
    pub(crate) fn elems(&self) -> usize {
        (self.a_rows + self.h_rows) * self.n
    }
    pub(crate) fn n_functionals(&self) -> usize {
        self.sched.slots.iter().map(|s| 1 + usize::from(s.kind == SlotKind::Standalone)).sum::<usize>() + self.sched.hosts.len()
    }

    /// The value-0 LogUp identity on `H`: every helper with its sign plus the
    /// zero-sum pair, as ONE pairless all-ones sum claim (`protocol::logup_sum_claim`).
    pub(crate) fn logup_sum_claim(&self) -> ZClaim {
        let mut parts = Vec::with_capacity(2 * self.h_log.len());
        for (p, (re, im)) in self.h_off.iter().enumerate() {
            let sign = Fp2::from_i64(self.h_sign[p]);
            let log_size = self.h_log[p] as u32;
            parts.push(ZPart { slice: Slice { offset: *re, log_size }, coef: sign, point: vec![] });
            parts.push(ZPart { slice: Slice { offset: *im, log_size }, coef: sign.mul(Fp2::U), point: vec![] });
        }
        ZClaim { parts, value: Fp2::ZERO }
    }

    pub(crate) fn describe(&self) -> Vec<String> {
        let mut out = vec![
            format!("{}: n={} inv_rate={} Q={}", self.sched.label, self.n, self.params.inv_rate, self.params.num_col_checks),
            format!("A rows={} data={} site-pairs={} prox-pair=({},{}) planes={:?}", self.a_rows, self.a_data_rows, self.a_sites_total(), self.a_prox, self.a_prox + 1, self.a_log),
            format!("H rows={} data={} site-pairs={} zero-sum-pair={:?} prox-pair=({},{}) planes={:?} signs={:?}", self.h_rows, self.h_data_rows, self.h_sites_total(), self.h_u_rows(), self.h_prox, self.h_prox + 1, self.h_log, self.h_sign),
            format!("M rows={} functionals={} row-logs={:?}", self.m_rows(), self.n_functionals(), self.sched.row_log),
        ];
        for (s, sp) in self.sched.slots.iter().enumerate() {
            out.push(format!("slot {s:02} [{}] main={} ext={} degree={} kind={:?} A-sites={} H-sites={} IO-sites={}", sp.name, sp.main, sp.ext, sp.degree, sp.kind, sp.a_sites, sp.h_sites, sp.io_sites));
        }
        for (host, hosted) in &self.sched.hosts {
            out.push(format!("host {host:02} <- {hosted:?}"));
        }
        out
    }
}

// ---------------------------------------------------------------- the slot runner

/// One slot's definition (as `argument::SlotDef`, schedule-driven).
pub(crate) struct StageSlotDef {
    pub slot: usize,
    pub tabs: Vec<Tab>,
    pub poly: Poly,
    pub hosted: Vec<(usize, Fp2)>,
}

pub(crate) fn rho(r: std::ops::Range<usize>) -> Vec<Coord> {
    r.map(Coord::Rho).collect()
}
pub(crate) fn fixed(p: &[Fp2]) -> Vec<Coord> {
    p.iter().map(|f| Coord::Fixed(*f)).collect()
}
pub(crate) fn k(v: i64) -> Fp2 {
    Fp2::from_i64(v)
}
pub(crate) fn nonzero(v: Vec<Fp2>) -> Result<Vec<Fp2>, String> {
    if v.iter().any(|x| x.is_zero()) {
        return Err("zero batching challenge; discard attempt".into());
    }
    Ok(v)
}
/// the MSB-first bits of `value` as `bits` fixed coordinates
pub(crate) fn fixed_bits(value: usize, bits: usize) -> Vec<Coord> {
    (0..bits).map(|b| Coord::Fixed(if (value >> (bits - 1 - b)) & 1 == 1 { Fp2::ONE } else { Fp2::ZERO })).collect()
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

/// the reserved pair's value at the claim's column tail (`argument::mask_eval`)
fn mask_eval(log_n: usize, p: &Priv, data: &[Fp], point: &[Fp2]) -> Fp2 {
    let n = 1usize << log_n;
    let logm = p.log.min(log_n);
    let c0 = if p.log < log_n { p.slices[0].0 % n } else { 0 };
    let eq = eq_table_msb(&point[p.log - logm..]);
    let row = |r: usize| data[r * n + c0..r * n + c0 + eq.len()].iter().zip(eq.iter()).fold(Fp2::ZERO, |a, (x, e)| a.add(e.mul_base(*x)));
    row(p.mask_row).add(Fp2::U.mul(row(p.mask_row + 1)))
}

/// `cd * plane~(point) + cm * (R_re + u R_im)(tail point)` (`argument::build_claim`)
fn build_claim(log_n: usize, p: &Priv, point: &[Fp2], cd: Fp2, cm: Fp2, value: Fp2) -> ZClaim {
    let n = 1usize << log_n;
    let logm = p.log.min(log_n);
    let c0 = if p.log < log_n { p.slices[0].0 % n } else { 0 };
    let tail = point[p.log - logm..].to_vec();
    let mut parts: Vec<ZPart> = p.slices.iter().map(|(off, coef)| ZPart { slice: Slice { offset: *off, log_size: p.log as u32 }, coef: coef.mul(cd), point: point.to_vec() }).collect();
    for (kk, u) in [Fp2::ONE, Fp2::U].into_iter().enumerate() {
        parts.push(ZPart { slice: Slice { offset: (p.mask_row + kk) * n + c0, log_size: logm as u32 }, coef: cm.mul(u), point: tail.clone() });
    }
    ZClaim { parts, value }
}

fn total(tables: &[Vec<Fp2>], poly: &Poly) -> Fp2 {
    let len = tables[0].len();
    let mut row = vec![Fp2::ZERO; tables.len()];
    let mut acc = Fp2::ZERO;
    for x in 0..len {
        for (r, t) in row.iter_mut().zip(tables.iter()) {
            *r = t[x];
        }
        acc = acc.add(poly(&row));
    }
    acc
}

/// **ONE SLOT OF A NEW STAGE, BOTH SIDES.** `argument::run_slot` line for
/// line, reading the stage's own schedule instead of the block's: absorb the
/// slot index -> draw `c` (zero: refuse) -> absorb the ONE published scalar ->
/// masked rounds -> one extension round per private factor family -> absorb
/// the masked terminals -> the claims and the M functionals.
pub(crate) fn run_stage_slot(side: &mut Side, acc: &mut Acc, def: StageSlotDef, sched: &StageSched, tr: &mut Transcript) -> Result<(), String> {
    run_stage_slot_inner(side, acc, def, sched, tr, None)
}

fn run_stage_slot_inner(side: &mut Side, acc: &mut Acc, mut def: StageSlotDef, sched: &StageSched, tr: &mut Transcript,
    mut joint: Option<(&mut super::joint_boundary::StageIo<'_, '_>, super::joint_boundary::Lane)>) -> Result<(), String> {
    use super::joint_boundary::io_lane;
    let selected = joint.as_ref().map(|(_, lane)| *lane);
    if let Some((io, lane)) = &joint {
        if io.is_prover() != matches!(side, Side::Prove { .. })
            || def.tabs.iter().filter(|t| matches!(t, Tab::Priv(p) if io_lane(p.cm) == Some(*lane))).count() != 1
            || def.tabs.iter().any(|t| matches!(t, Tab::Priv(p) if io_lane(p.cm).is_some_and(|l| l != *lane))) {
            return Err("joint boundary: unexpected classifier stage terminal layout".into());
        }
    }
    let s = def.slot;
    let sp = sched.slots.get(s).ok_or("token I/O: slot outside the schedule")?.clone();
    let (n, ext, degree, kind) = (sp.main, sp.ext, sp.degree, sp.kind);
    let n_priv = def.tabs.iter().filter(|t| matches!(t, Tab::Priv(_))).count();
    if s != acc.cs.len() || n_priv != sp.terms() || (kind == SlotKind::Host) == def.hosted.is_empty() {
        return Err(format!("token I/O {}: slot {s} differs from the declared schedule", sched.label));
    }
    if def.tabs.iter().any(|t| matches!(t, Tab::Priv(p) if p.ext_round >= ext || p.coords.len() != p.log)) {
        return Err(format!("token I/O {}: slot {s} table shape", sched.label));
    }
    if def.tabs.iter().any(|t| matches!(t, Tab::Pub(v) if v.len() != 1usize << n)) {
        return Err(format!("token I/O {}: slot {s} public table length", sched.label));
    }
    // TOKEN I/O (round 7; capture request 2.1(c)): the run capture's slot
    // checkpoint, exactly where `argument::run_slot` takes its own (verify
    // side only; `None` unless a recorder is attached)
    #[cfg(test)]
    let run_capture_before = if matches!(side, Side::Verify { .. }) { super::run_capture::checkpoint(tr) } else { None };
    tr.absorb_u64(b"pb-slot", s as u64);
    acc.order.push(format!("{} slot {s:02} begin", sched.label));
    let c = tr.challenge_fp2();
    if c.is_zero() {
        return Err("zero CFS mask challenge; discard attempt".into());
    }
    let (scalar, rho, es, terms, g_val) = match side {
        Side::Prove { pd, out } => {
            let mut tables: Vec<Vec<Fp2>> = build_tables_at(&mut def.tabs, n, pd, TABLES_PAR_MIN);
            if tables.iter().any(|t| t.len() != 1usize << n) {
                return Err(format!("token I/O {}: slot {s} table length", sched.label));
            }
            let mask = &pd.masks[s];
            let scalar = match kind {
                SlotKind::Private => total(&tables, &def.poly).add(c.mul(mask.total())),
                SlotKind::Standalone => c.mul(mask.total()),
                SlotKind::Host => def.hosted.iter().fold(c.mul(mask.total()), |g, (hs, coef)| g.sub(coef.mul(acc.cs[*hs]).mul(pd.masks[*hs].total()))),
            };
            tr.absorb_fp2(b"pb-scalar", &[scalar]);
            let poly = |v: &[Fp2]| (def.poly)(v);
            let unmasked_claim = if kind == SlotKind::Private { Some(scalar.sub(c.mul(mask.total()))) } else { None };
            let (mut rounds, rho, finals) = {
                let mut evaluator = sumcheck::ClosureRounds::new(&mut tables, degree, &poly).recover_one(unmasked_claim);
                crate::zk::masked_prove_rounds(&mut evaluator, mask, c, tr)
            };
            let mut cur = finals;
            let mut prev = rho.clone();
            for m in 0..ext {
                let exts: Vec<Fp2> = if let Some((io, lane)) = joint.as_mut() {
                    def.tabs.iter().map(|t| match t {
                        Tab::Priv(p) if p.ext_round == m && io_lane(p.cm) == Some(*lane) => io.take(*lane),
                        Tab::Priv(p) if p.ext_round == m => Ok(mask_eval(sched.row_log[p.cm as usize], p, pd.data[p.cm as usize], &claim_point(p, &rho))),
                        _ => Ok(Fp2::ZERO),
                    }).collect::<Result<_, String>>()?
                } else {
                    def.tabs.iter().map(|t| match t {
                        Tab::Priv(p) if p.ext_round == m => mask_eval(sched.row_log[p.cm as usize], p, pd.data[p.cm as usize], &claim_point(p, &rho)),
                        _ => Fp2::ZERO,
                    }).collect()
                };
                let e = extension(&cur, &exts, degree, &poly, mask, c, &prev, &mut rounds, tr);
                for (v, x) in cur.iter_mut().zip(exts.iter()) {
                    *v = masked_terminal(*v, *x, e);
                }
                prev.push(e);
            }
            let terms: Vec<Fp2> = def.tabs.iter().zip(cur.iter()).filter(|(t, _)| matches!(t, Tab::Priv(_))).map(|(_, v)| *v).collect();
            let g_val = mask.eval(&prev);
            let es = prev[n..].to_vec();
            out.push(SlotProof { scalar, sc: SumcheckProof { rounds }, terms: terms.clone() });
            (scalar, rho, es, terms, g_val)
        }
        Side::Verify { slots } => {
            let sp_ = slots.get(s).ok_or("token I/O: missing slot")?;
            if sp_.terms.len() != n_priv {
                return Err(format!("token I/O {}: slot {s} terminal count", sched.label));
            }
            tr.absorb_fp2(b"pb-scalar", &[sp_.scalar]);
            let claimed = def.hosted.iter().fold(sp_.scalar, |a, (hs, coef)| a.add(coef.mul(acc.scalars[*hs])));
            let (fin, rho_full) = sumcheck::verify(claimed, degree, n + ext, &sp_.sc, tr).map_err(|e| format!("{} slot {s:02} [{}]: {e}", sched.label, sp.name))?;
            let rho = rho_full[..n].to_vec();
            let es = rho_full[n..].to_vec();
            let sel = es.iter().fold(Fp2::ONE, |a, e| a.mul(Fp2::ONE.sub(*e)));
            let mut kk = 0usize;
            let vals: Vec<Fp2> = def
                .tabs
                .iter()
                .map(|t| match t {
                    Tab::Eq { point, start } => sel.mul(eq_point(point, &rho[*start..*start + point.len()])),
                    Tab::Pub(v) => sel.mul(eval_mle_ext(v, &rho)),
                    Tab::Priv(_) => {
                        kk += 1;
                        sp_.terms[kk - 1]
                    }
                })
                .collect();
            let g_val = fin.sub((def.poly)(&vals)).mul(c.inv());
            (sp_.scalar, rho, es, sp_.terms.clone(), g_val)
        }
    };
    acc.order.push(format!("{} slot {s:02} scalar+rounds", sched.label));
    if es.iter().any(|e| e.is_zero() || *e == Fp2::ONE) {
        return Err("degenerate terminal mask challenge; discard attempt".into());
    }
    tr.absorb_fp2(b"pb-term", &terms);
    acc.order.push(format!("{} slot {s:02} terminals", sched.label));
    let cd = es.iter().fold(Fp2::ONE, |a, e| a.mul(Fp2::ONE.sub(*e)));
    let mut kk = 0usize;
    for t in &def.tabs {
        if let Tab::Priv(p) = t {
            let cm = es[p.ext_round + 1..].iter().fold(es[p.ext_round], |a, e| a.mul(Fp2::ONE.sub(*e)));
            let point = claim_point(p, &rho);
            if selected.is_some_and(|lane| io_lane(p.cm) == Some(lane)) {
                let (io, lane) = joint.as_mut().ok_or("joint stage terminal state missing")?;
                io.record(*lane, &p.slices, p.log, point, cd, cm, terms[kk])?;
            } else {
                acc.claims[p.cm as usize].push(build_claim(sched.row_log[p.cm as usize], p, &point, cd, cm, terms[kk]));
            }
            kk += 1;
        }
    }
    let mut rho_full = rho;
    rho_full.extend_from_slice(&es);
    let sum_w = |slot: usize| {
        let x = &sched.slots[slot];
        CfsMask::sum_weights(x.main + x.ext, x.degree)
    };
    match kind {
        SlotKind::Standalone => acc.fs.push(MaskFunctional { terms: vec![(s, sum_w(s).iter().map(|w| w.mul(c)).collect())], value: scalar }),
        SlotKind::Host => {
            let mut fterms = vec![(s, sum_w(s).iter().map(|w| w.mul(c)).collect::<Vec<Fp2>>())];
            for (hs, coef) in &def.hosted {
                let kc = coef.mul(acc.cs[*hs]).neg();
                fterms.push((*hs, sum_w(*hs).iter().map(|w| w.mul(kc)).collect()));
            }
            acc.host_fs.push(MaskFunctional { terms: fterms, value: scalar });
        }
        SlotKind::Private => {}
    }
    acc.fs.push(MaskFunctional { terms: vec![(s, CfsMask::eval_weights(&rho_full, degree))], value: g_val });
    acc.cs.push(c);
    acc.scalars.push(scalar);
    // TOKEN I/O (round 7): the run capture records the slot, where
    // `argument::run_slot` records a block slot
    #[cfg(test)]
    if let Side::Verify { slots } = side {
        super::run_capture::stage_slot(&def, &sp, acc, &slots[s], &rho_full, c, g_val, run_capture_before, tr);
    }
    Ok(())
}

/// TOKEN I/O (round 7): the run capture's geometry of a new stage's `A`
/// commitment (the block's `"A"` Geom with the stage's own role and kind)
#[cfg(test)]
pub(crate) fn capture_a_geom(role: &'static str, kind: &'static str, lay: &StageLayout, root: Digest) -> super::run_capture::Geom {
    super::run_capture::Geom { role, commitment_kind: kind, params: lay.params, root, rows: lay.a_rows, data_rows: lay.a_data_rows, site_rows: lay.a_site_rows(), sum_rows: None, prox_row: lay.a_prox, boundary: None, claim_sources: vec![] }
}

/// TOKEN I/O (round 7): the same for a new stage's `H` (its zero-sum pair)
#[cfg(test)]
pub(crate) fn capture_h_geom(role: &'static str, kind: &'static str, lay: &StageLayout, root: Digest) -> super::run_capture::Geom {
    super::run_capture::Geom { role, commitment_kind: kind, params: lay.params, root, rows: lay.h_rows, data_rows: lay.h_data_rows, site_rows: lay.h_site_rows(), sum_rows: Some(lay.h_u_rows()), prox_row: lay.h_prox, boundary: None, claim_sources: vec![] }
}

/// TOKEN I/O (round 7): a token endpoint's geometry (one claim site, the
/// pair right after its data rows, then the proximity pair)
#[cfg(test)]
pub(crate) fn capture_ep_geom(role: &'static str, spec: &super::endpoint_g::EndpointSpecG, root: Digest, claim_sources: Vec<(usize, usize, usize)>) -> super::run_capture::Geom {
    let d = spec.data_rows();
    super::run_capture::Geom { role, commitment_kind: "token-endpoint", params: spec.params(), root, rows: spec.commitment_rows(), data_rows: d, site_rows: vec![d, d + 1], sum_rows: None, prox_row: d + 2, boundary: None, claim_sources }
}

/// The slot builder (as `argument::B`): counts the claim sites each slot
/// pushes against the declared schedule.
pub(crate) struct SB<'a> {
    lay: &'a StageLayout,
    slot: usize,
    tabs: Vec<Tab>,
    ak: usize,
    hk: usize,
    iok: usize,
}

impl<'a> SB<'a> {
    pub(crate) fn new(lay: &'a StageLayout, slot: usize) -> Self {
        SB { lay, slot, tabs: Vec::new(), ak: 0, hk: 0, iok: 0 }
    }
    pub(crate) fn push(&mut self, t: Tab) -> usize {
        self.tabs.push(t);
        self.tabs.len() - 1
    }
    pub(crate) fn eq(&mut self, point: &[Fp2], start: usize) -> usize {
        self.push(Tab::Eq { point: point.to_vec(), start })
    }
    pub(crate) fn tabs_len(&self) -> usize {
        self.tabs.len()
    }
    pub(crate) fn public(&mut self, v: Vec<Fp2>) -> usize {
        self.push(Tab::Pub(v))
    }
    /// an A slice at `off` of `2^log` words read at `coords`
    pub(crate) fn a_slice(&mut self, off: usize, log: usize, coords: Vec<Coord>) -> Result<usize, String> {
        let mask_row = self.lay.a_site(self.slot, self.ak)?;
        self.ak += 1;
        Ok(self.push(Tab::Priv(Priv { cm: Cm::A, slices: vec![(off, Fp2::ONE)], log, coords, mask_row, ext_round: 0 })))
    }
    /// A plane `plane` read at `coords`
    pub(crate) fn a_at(&mut self, plane: usize, coords: Vec<Coord>) -> Result<usize, String> {
        let (off, log) = (self.lay.a_off[plane], self.lay.a_log[plane]);
        self.a_slice(off, log, coords)
    }
    /// A plane on its own domain (the slot's cube)
    pub(crate) fn a(&mut self, plane: usize) -> Result<usize, String> {
        let log = self.lay.a_log[plane];
        self.a_at(plane, rho(0..log))
    }
    pub(crate) fn h(&mut self, plane: usize) -> Result<usize, String> {
        let mask_row = self.lay.h_site(self.slot, self.hk)?;
        self.hk += 1;
        let (re, im) = self.lay.h_off[plane];
        let log = self.lay.h_log[plane];
        Ok(self.push(Tab::Priv(Priv { cm: Cm::H, slices: vec![(re, Fp2::ONE), (im, Fp2::U)], log, coords: rho(0..log), mask_row, ext_round: 0 })))
    }
    /// a claim on one of the stage's two IO commitments, at the reserved pair
    /// `mask_row` the RUN schedule gives it
    pub(crate) fn io(&mut self, cm: Cm, log: usize, coords: Vec<Coord>, mask_row: usize) -> usize {
        self.iok += 1;
        self.push(Tab::Priv(Priv { cm, slices: vec![(0, Fp2::ONE)], log, coords, mask_row, ext_round: 0 }))
    }
    pub(crate) fn finish(self, poly: Poly, hosted: Vec<(usize, Fp2)>) -> Result<StageSlotDef, String> {
        let sp = &self.lay.sched.slots[self.slot];
        if self.ak != sp.a_sites || self.hk != sp.h_sites || self.iok != sp.io_sites {
            return Err(format!(
                "token I/O {}: slot {} uses {} A / {} H / {} IO sites, the schedule declares {} / {} / {}",
                self.lay.sched.label, self.slot, self.ak, self.hk, self.iok, sp.a_sites, sp.h_sites, sp.io_sites
            ));
        }
        Ok(StageSlotDef { slot: self.slot, tabs: self.tabs, poly, hosted })
    }
}

/// `sum_k mu_k * (helper relation k)` over lookups given as `(table index
/// terms, constant)`: helper k covers lookups (2k, 2k + 1), an odd count
/// leaves the last single (`argument::helper_sum`)
pub(crate) fn helper_sum(v: &[Fp2], lks: &[(Vec<(usize, Fp)>, Fp2)], h0: usize, alpha: Fp2, mu: &[Fp2]) -> Fp2 {
    let den = |l: &(Vec<(usize, Fp)>, Fp2)| alpha.sub(l.0.iter().fold(l.1, |a, (i, c)| a.add(v[*i].mul_base(*c))));
    let mut accum = Fp2::ZERO;
    for kk in 0..lks.len().div_ceil(2) {
        let h = v[h0 + kk];
        let d1 = den(&lks[2 * kk]);
        let rel = match lks.get(2 * kk + 1) {
            Some(l2) => {
                let d2 = den(l2);
                h.mul(d1).mul(d2).sub(d1.add(d2))
            }
            None => h.mul(d1).sub(Fp2::ONE),
        };
        accum = accum.add(mu[kk].mul(rel));
    }
    accum
}

/// `sum_j zeta^j plane_j`
pub(crate) fn zeta_fold(v: &[Fp2], planes: &[usize], zeta: Fp2) -> Fp2 {
    let mut p = Fp2::ONE;
    let mut accum = Fp2::ZERO;
    for t in planes {
        accum = accum.add(p.mul(v[*t]));
        p = p.mul(zeta);
    }
    accum
}

/// the stage's slots, then the functional list in the declared order
/// (`[Gamma_s if standalone] eval_s ...`, host Gammas last)
pub(crate) fn finish_functionals(mut acc: Acc, lay: &StageLayout) -> Result<Acc, String> {
    let hosts = std::mem::take(&mut acc.host_fs);
    acc.fs.extend(hosts);
    if acc.fs.len() != lay.n_functionals() {
        return Err(format!("token I/O {}: functional count differs from the declared schedule", lay.sched.label));
    }
    Ok(acc)
}

// ---------------------------------------------------------------- openings

fn part_rows(p: &ZPart, n: usize) -> std::ops::Range<usize> {
    let r0 = p.slice.offset / n;
    r0..r0 + (1usize << p.slice.log_size).div_ceil(n)
}

/// A one-site token endpoint's claim schedule (`protocol::check_endpoint_opening`
/// at the token endpoint's own geometry: `data` rows, the terminal pair at
/// `(data, data + 1)`, the proximity row at `data + 2`).
pub(crate) fn check_token_endpoint_opening(claims: &[ZClaim], data: usize, n: usize, tr: &Transcript) -> Result<(), String> {
    let rows = data + super::endpoint_g::MASK_ROWS;
    let ok = claims.len() == 1
        && claims[0].parts.len() == 3
        && part_rows(&claims[0].parts[0], n) == (0..data)
        && part_rows(&claims[0].parts[1], n) == (data..data + 1)
        && part_rows(&claims[0].parts[2], n) == (data + 1..data + 2)
        && claims[0].parts.iter().all(|p| !p.coef.is_zero());
    if !ok {
        return Err("token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)".into());
    }
    let mut replay = Transcript::clone_state(tr);
    super::protocol::check_opening_challenges(&[1], rows, data + 2, || replay.challenge_fp2())
}

// ---------------------------------------------------------------- wire

/// one hiding opening's transport dimensions (`wire::Dim`)
#[derive(Clone, Copy, Debug)]
pub(crate) struct Dim {
    pub checks: usize,
    pub vec: usize,
    pub enc_cols: usize,
    pub path: usize,
}

impl Dim {
    pub(crate) fn of(p: &PcsParams) -> Dim {
        let n = 1usize << p.log_cols;
        let enc_cols = n * p.inv_rate;
        Dim { checks: p.num_col_checks, vec: n + p.num_col_checks, enc_cols, path: enc_cols.next_power_of_two().trailing_zeros() as usize }
    }
    pub(crate) fn opening_len(&self, groups: usize, rows: usize) -> usize {
        (groups + 1) * self.vec * 16 + self.checks * (8 + rows * 8 + 32 + self.path * 32)
    }
    pub(crate) fn ok(&self, o: &OpeningZk, groups: usize, rows: usize) -> bool {
        o.group_vecs.len() == groups
            && o.group_vecs.iter().all(|v| v.len() == self.vec)
            && o.prox_vec.len() == self.vec
            && o.columns.len() == self.checks
            && o.columns.iter().all(|(j, c, _, p)| *j < self.enc_cols && c.len() == rows && p.len() == self.path)
    }
}

/// the mask commitment's transport dimensions, DERIVED from `zk.rs` (review
/// TR-2): `b` and `u` carry `2 * 2^MASK_LOG_MSG` coefficients, the code's
/// domain is `2^MASK_LOG_DOM`, the path that domain's depth
pub(crate) const MASK_VEC: usize = 2 << crate::zk::MASK_LOG_MSG;
pub(crate) const MASK_DOM: usize = 1 << crate::zk::MASK_LOG_DOM;
pub(crate) const MASK_PATH: usize = crate::zk::MASK_LOG_DOM as usize;

/// The bytes of one NEW stage (IN or OUT): what it commits, its slots, its M
/// opening, its A and H openings, and the openings of the external / boundary
/// commitments it closes, in transcript order.
pub(crate) struct StageSegment {
    pub b_root: Option<Digest>,
    pub a_root: Digest,
    pub h_root: Digest,
    pub mask_root: Digest,
    pub slots: Vec<SlotProof>,
    pub mask_open: MaskOpening,
    pub a_open: OpeningZk,
    pub h_open: OpeningZk,
    pub closes: Vec<OpeningZk>,
}

/// The geometry of a stage segment: every number from the verifier's own
/// statement, none from a frame.
pub(crate) struct StageSegGeom<'a> {
    pub magic: &'static [u8; 8],
    pub lay: &'a StageLayout,
    pub has_b_root: bool,
    pub a_groups: usize,
    pub h_groups: usize,
    /// `(dims, groups, rows)` of each closing opening, in order
    pub closes: Vec<(Dim, usize, usize)>,
    pub total: usize,
    pub index: usize,
}

pub(crate) const SEG_HEADER: usize = 8 + 32 + 8 + 8 + 32;
pub(crate) const SEG_TRAILER: usize = 32;

impl StageSegGeom<'_> {
    /// the column checks of this stage's mask opening: `zk.rs`'s `MASK_Q`,
    /// whatever the stage's own Q (review TR-2: `zk::mask_open` opens
    /// `MASK_Q` columns for every stage and block alike)
    pub(crate) fn mask_checks(&self) -> usize {
        crate::zk::MASK_Q
    }

    /// the counted byte length of the mask opening
    pub(crate) fn mask_len(&self) -> usize {
        2 * MASK_VEC * 16 + self.mask_checks() * (8 + self.lay.m_rows() * 8 + 32 + MASK_PATH * 32)
    }

    pub(crate) fn len(&self) -> usize {
        let bd = Dim::of(&self.lay.params);
        let slots: usize = self.lay.sched.slots.iter().map(|s| (1 + (s.main + s.ext) * (s.degree + 1) + s.terms()) * 16).sum();
        let mask = self.mask_len();
        SEG_HEADER
            + usize::from(self.has_b_root) * 32
            + 3 * 32
            + slots
            + mask
            + bd.opening_len(self.a_groups, self.lay.a_rows)
            + bd.opening_len(self.h_groups, self.lay.h_rows)
            + self.closes.iter().map(|(d, g, r)| d.opening_len(*g, *r)).sum::<usize>()
            + SEG_TRAILER
    }

    fn validate(&self, s: &StageSegment) -> Result<(), String> {
        let bd = Dim::of(&self.lay.params);
        let lay = self.lay;
        if s.slots.len() != lay.sched.slots.len() {
            return Err("token I/O wire: slot count".into());
        }
        for (i, sp) in s.slots.iter().enumerate() {
            let x = &lay.sched.slots[i];
            if sp.sc.rounds.len() != x.main + x.ext || sp.sc.rounds.iter().any(|r| r.len() != x.degree + 1) || sp.terms.len() != x.terms() {
                return Err("token I/O wire: argument shape".into());
            }
        }
        if s.b_root.is_some() != self.has_b_root || s.closes.len() != self.closes.len() {
            return Err("token I/O wire: this segment's parts are not the run schedule's".into());
        }
        let m = &s.mask_open;
        if m.q.len() != MASK_VEC
            || m.prox.len() != MASK_VEC
            || m.columns.len() != self.mask_checks()
            || m.columns.iter().any(|(j, c, _, p)| *j >= MASK_DOM || c.len() != lay.m_rows() || p.len() != MASK_PATH)
            || !bd.ok(&s.a_open, self.a_groups, lay.a_rows)
            || !bd.ok(&s.h_open, self.h_groups, lay.h_rows)
            || s.closes.iter().zip(self.closes.iter()).any(|(o, (d, g, r))| !d.ok(o, *g, *r))
        {
            return Err("token I/O wire: opening shape".into());
        }
        Ok(())
    }

    pub(crate) fn encode(&self, s: &StageSegment, binding: &Digest, start_tag: &[u8; 32], end_tag: &[u8; 32]) -> Result<Vec<u8>, String> {
        self.validate(s)?;
        let len = self.len();
        let mut out = Vec::with_capacity(len);
        out.extend_from_slice(self.magic);
        out.extend_from_slice(binding);
        out.extend_from_slice(&(self.total as u64).to_le_bytes());
        out.extend_from_slice(&(self.index as u64).to_le_bytes());
        out.extend_from_slice(start_tag);
        if let Some(r) = &s.b_root {
            out.extend_from_slice(r);
        }
        for root in [&s.a_root, &s.h_root, &s.mask_root] {
            out.extend_from_slice(root);
        }
        for sp in &s.slots {
            out.extend_from_slice(&sp.scalar.to_bytes());
            sp.sc.write_bytes(&mut out);
            for t in &sp.terms {
                out.extend_from_slice(&t.to_bytes());
            }
        }
        s.mask_open.write_bytes(&mut out);
        s.a_open.write_bytes(&mut out);
        s.h_open.write_bytes(&mut out);
        for o in &s.closes {
            o.write_bytes(&mut out);
        }
        out.extend_from_slice(end_tag);
        if out.len() != len {
            return Err(format!("token I/O wire: segment {} is {} B, the counted length is {len}", self.index, out.len()));
        }
        Ok(out)
    }

    pub(crate) fn decode(&self, bytes: &[u8], binding: &Digest, start_tag: &[u8; 32]) -> Result<(StageSegment, [u8; 32]), String> {
        let len = self.len();
        if bytes.len() != len {
            return Err(format!("token I/O wire: segment {} is {} B, the counted length is {len}", self.index, bytes.len()));
        }
        let bd = Dim::of(&self.lay.params);
        let mut r = Reader { bytes, pos: 0 };
        if &r.take::<8>()? != self.magic {
            return Err(format!("token I/O wire: segment {} is not a {} segment", self.index, String::from_utf8_lossy(self.magic)));
        }
        if &r.take::<32>()? != binding {
            return Err("token I/O wire: this segment belongs to another run".into());
        }
        if u64::from_le_bytes(r.take::<8>()?) != self.total as u64 || u64::from_le_bytes(r.take::<8>()?) != self.index as u64 {
            return Err(format!("token I/O wire: segment {} is not this run's segment {} of {}", self.index, self.index, self.total));
        }
        if &r.take::<32>()? != start_tag {
            return Err(format!("token I/O wire: segment {}'s header is not the verifier's own transcript position", self.index));
        }
        let b_root = if self.has_b_root { Some(r.take::<32>()?) } else { None };
        let (a_root, h_root, mask_root) = (r.take::<32>()?, r.take::<32>()?, r.take::<32>()?);
        let mut slots = Vec::with_capacity(self.lay.sched.slots.len());
        for x in &self.lay.sched.slots {
            let scalar = r.fp2()?;
            let rounds = (0..x.main + x.ext).map(|_| r.fp2_vec(x.degree + 1)).collect::<Result<Vec<_>, String>>()?;
            let terms = r.fp2_vec(x.terms())?;
            slots.push(SlotProof { scalar, sc: SumcheckProof { rounds }, terms });
        }
        let q = r.fp2_vec(MASK_VEC)?;
        let prox = r.fp2_vec(MASK_VEC)?;
        let columns = (0..self.mask_checks()).map(|_| r.column(self.lay.m_rows(), MASK_DOM, MASK_PATH)).collect::<Result<Vec<_>, String>>()?;
        let mask_open = MaskOpening { q, prox, columns };
        let a_open = r.hiding(bd, self.a_groups, self.lay.a_rows)?;
        let h_open = r.hiding(bd, self.h_groups, self.lay.h_rows)?;
        let closes = self.closes.iter().map(|(d, g, rw)| r.hiding(*d, *g, *rw)).collect::<Result<Vec<_>, String>>()?;
        let end_tag = r.take::<32>()?;
        if r.pos != bytes.len() {
            return Err("token I/O wire: trailing bytes".into());
        }
        let seg = StageSegment { b_root, a_root, h_root, mask_root, slots, mask_open, a_open, h_open, closes };
        self.validate(&seg)?;
        Ok((seg, end_tag))
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Reader<'_> {
    fn take<const K: usize>(&mut self) -> Result<[u8; K], String> {
        let end = self.pos.checked_add(K).filter(|e| *e <= self.bytes.len()).ok_or("token I/O wire: truncated segment")?;
        let out: [u8; K] = self.bytes[self.pos..end].try_into().map_err(|_| "token I/O wire: truncated segment")?;
        self.pos = end;
        Ok(out)
    }
    fn fp(&mut self) -> Result<Fp, String> {
        let v = u64::from_le_bytes(self.take()?);
        if v >= P {
            return Err("token I/O wire: noncanonical field word".into());
        }
        Ok(Fp(v))
    }
    fn fp2(&mut self) -> Result<Fp2, String> {
        Ok(Fp2::new(self.fp()?, self.fp()?))
    }
    fn fp2_vec(&mut self, n: usize) -> Result<Vec<Fp2>, String> {
        (0..n).map(|_| self.fp2()).collect()
    }
    fn column(&mut self, rows: usize, bound: usize, path: usize) -> Result<(usize, Vec<Fp>, [u8; 32], Vec<Digest>), String> {
        let j = u64::from_le_bytes(self.take()?);
        if j >= bound as u64 {
            return Err("token I/O wire: column index".into());
        }
        let col = (0..rows).map(|_| self.fp()).collect::<Result<Vec<Fp>, String>>()?;
        let salt = self.take::<32>()?;
        let path = (0..path).map(|_| self.take::<32>()).collect::<Result<Vec<Digest>, String>>()?;
        Ok((j as usize, col, salt, path))
    }
    fn hiding(&mut self, d: Dim, groups: usize, rows: usize) -> Result<OpeningZk, String> {
        let group_vecs = (0..groups).map(|_| self.fp2_vec(d.vec)).collect::<Result<Vec<_>, String>>()?;
        let prox_vec = self.fp2_vec(d.vec)?;
        let columns = (0..d.checks).map(|_| self.column(rows, d.enc_cols, d.path)).collect::<Result<Vec<_>, String>>()?;
        Ok(OpeningZk { group_vecs, prox_vec, columns })
    }
}

// ---------------------------------------------------------------- the owner check

/// What the prover hands an endpoint's OWNER over a private channel (DESIGN
/// 3.4, D25 T5, C-5): every committed row, each row's 256 pad coefficients and
/// every Merkle leaf salt. A private artifact: never in a published bundle (D21).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Decommitment {
    pub data: Vec<Fp>,
    pub pads: Vec<Fp>,
    pub salts: Vec<[u8; 32]>,
}

impl Decommitment {
    /// the decommitment of a sealed endpoint (what both stages hand over)
    pub(crate) fn of(ep: &crate::pcs::CommittedZk) -> Decommitment {
        Decommitment { data: ep.data.clone(), pads: ep.pads.clone(), salts: ep.salts.clone() }
    }

    /// the file form (the CLI's owner-private directory): a magic, the three
    /// counts, the words (LE) and the salts
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(8 + 24 + 8 * (self.data.len() + self.pads.len()) + 32 * self.salts.len());
        b.extend_from_slice(DECOMMITMENT_MAGIC);
        for n in [self.data.len(), self.pads.len(), self.salts.len()] {
            b.extend_from_slice(&(n as u64).to_le_bytes());
        }
        for w in self.data.iter().chain(self.pads.iter()) {
            b.extend_from_slice(&w.0.to_le_bytes());
        }
        for s in &self.salts {
            b.extend_from_slice(s);
        }
        b
    }

    /// the inverse of [`Decommitment::to_bytes`]: exact length, canonical
    /// words (the owner check re-checks every word anyway)
    pub(crate) fn from_bytes(b: &[u8]) -> Result<Decommitment, String> {
        let bad = || "decommitment: not a token-endpoint decommitment file".to_string();
        if b.len() < 32 || &b[..8] != DECOMMITMENT_MAGIC {
            return Err(bad());
        }
        let n = |i: usize| -> Result<usize, String> { usize::try_from(u64::from_le_bytes(b[8 + 8 * i..16 + 8 * i].try_into().map_err(|_| bad())?)).map_err(|_| bad()) };
        let (nd, np, ns) = (n(0)?, n(1)?, n(2)?);
        let words = nd.checked_add(np).ok_or_else(bad)?;
        let want = words.checked_mul(8).and_then(|x| x.checked_add(32usize.checked_mul(ns)?)).and_then(|x| x.checked_add(32)).ok_or_else(bad)?;
        if b.len() != want {
            return Err(format!("decommitment: {} bytes, its counts say {want}", b.len()));
        }
        let mut at = 32;
        let mut word = || {
            let v = u64::from_le_bytes(b[at..at + 8].try_into().expect("eight bytes"));
            at += 8;
            v
        };
        let mut data = Vec::with_capacity(nd);
        for _ in 0..nd {
            let v = word();
            if v >= P {
                return Err("decommitment: a noncanonical word".into());
            }
            data.push(Fp::new(v));
        }
        let mut pads = Vec::with_capacity(np);
        for _ in 0..np {
            let v = word();
            if v >= P {
                return Err("decommitment: a noncanonical word".into());
            }
            pads.push(Fp::new(v));
        }
        let salts = b[32 + 8 * words..].chunks_exact(32).map(|c| c.try_into().expect("32 bytes")).collect();
        Ok(Decommitment { data, pads, salts })
    }
}

/// the decommitment file's magic
pub(crate) const DECOMMITMENT_MAGIC: &[u8; 8] = b"HLPTKDC1";

/// **`owner_check` (DESIGN 3.4; R0's `owner_check_*` semantics on the real
/// commitment).** Re-encodes the decommitted rows at the token endpoint's
/// derived geometry (row width 2^8, rate 1/8, `data + 5` rows, 256 pads per
/// row), rebuilds the root under the profile's hash tag and compares it with
/// the root of the accepted receipt. Refuses any decommitment of another
/// shape. Returns the plane words on success. No proof work.
pub(crate) fn owner_rebuild_root(spec: &super::endpoint_g::EndpointSpecG, root: &Digest, dec: &Decommitment, tag: &zkp_core::hashtag::HashTag) -> Result<Vec<Fp>, String> {
    let params = spec.params();
    let n = 1usize << params.log_cols;
    let nn = n * params.inv_rate;
    let rows = spec.commitment_rows();
    let q = params.num_col_checks;
    if dec.data.len() != rows * n || dec.pads.len() != rows * q || dec.salts.len() != nn {
        return Err(format!("owner check: the decommitment is not of the endpoint's derived geometry ({rows} rows of {n} words, {q} pads per row, {nn} salts)"));
    }
    if dec.data.iter().chain(dec.pads.iter()).any(|x| x.0 >= P) {
        return Err("owner check: a noncanonical word in the decommitment".into());
    }
    let ntt = crate::ntt::NttTables::new(spec.enc_log());
    let pows = zkp_core::pcs::coset_powers(Fp::new(7), nn);
    let mut encoded = vec![Fp::ZERO; rows * nn];
    for r in 0..rows {
        zkp_core::pcs::encode_row_zk(&ntt, &dec.data[r * n..(r + 1) * n], &dec.pads[r * q..(r + 1) * q], &pows, &mut encoded[r * nn..(r + 1) * nn]);
    }
    let salted: Vec<Digest> = match tag.leaf_rule() {
        zkp_core::hashtag::LeafRule::TwoStep => {
            let leaves = zkp_core::pcs::hash_columns_keyed(&encoded, rows, nn, tag.column_key());
            leaves.iter().zip(dec.salts.iter()).map(|(l, s)| zkp_core::pcs::salt_leaf_keyed(l, s, tag.leaf_key())).collect()
        }
        zkp_core::hashtag::LeafRule::SaltedColumn => {
            let key = tag.leaf_key().ok_or_else(|| "owner check: SaltedColumn requires a keyed hash tag".to_string())?;
            zkp_core::pcs::hash_columns_salted_keyed(&encoded, rows, nn, &dec.salts, Some(key))
        }
    };
    let tree = crate::merkle::MerkleTree::build_keyed(salted, tag.node_key());
    if tree.root() != *root {
        return Err("owner check: the decommitment does not rebuild the receipt's root".into());
    }
    Ok(dec.data[..spec.len()].to_vec())
}

mod compact_wire;
