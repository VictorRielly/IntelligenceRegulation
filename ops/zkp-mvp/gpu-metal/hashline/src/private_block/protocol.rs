//! The component transcript: header -> A root -> M root -> (beta, gamma,
//! alpha) -> H root -> the twenty-three slots -> ONE M opening -> ONE opening
//! per hiding commitment (A, H, input endpoint, output endpoint), in that order.
//!
//! Every private owner (the OS randomness stream, A, H, M, both endpoint
//! planes) is created or consumed inside ONE `prove_inner` call and dropped
//! before it returns, on success and on failure. There is no seed, no
//! prepared-commitment handle and no second opening of anything.

use super::argument::{argument, table_values_act, table_values_exp, table_values_u8, Ctx, ProverData, Side};
use super::layout::*;
use super::shape::Shape;
// STAGE 11: the phase clock. `ph` is WRITE-ONLY here — every call below pushes
// a duration, a row count and a memory reading and returns `()`, and no branch
// of this file reads the recorder back. With `HL_PB_TIMING` unset each call
// returns on its first line.
use super::timing::{self, Half};
use super::witness::Witness;
use super::{BlockPublic, Endpoints, ExpectedIo, ProveStats, Receipt};
use crate::field::{batch_inverse2_checked, Fp, Fp2};
use crate::ntt::NttTables;
use crate::pcs::{self, Commitment, PcsParams, Slice, ZClaim, ZPart, ZkOpts};
use crate::tables_attn::{TAG_ACT, TAG_EXP, TAG_U8};
use crate::transcript::Transcript;
use crate::zk::{self, ZkRng};

/// **STAGE 9, THE 125M TABLE.** This was the constant `NTT_LOG = 12`, and 125M needs
/// `2^16` for its `A` / `H` encoding (`log_cols 14` at rate 1/4). It is a
/// FUNCTION OF THE SHAPE now, and never smaller than the mask commitment's
/// own fixed `2^12` domain (`zk::MASK_LOG_DOM`, which no shape moves).
///
/// Why this is safe for the frozen toy, by construction and not by argument:
/// at the toy the maximum is `max(8 + 3, 12) = 12`, so the table it is handed
/// is `NttTables::new(12)` exactly as before, and the same holds at both rung
/// profiles (`max(10 + 2, 12) = 12`). Only 125M gets a different table. (The
/// two endpoint commitments never see this table at all: `prepare_endpoints`
/// builds one per construction — `new(12)` for the frozen seam, which demands
/// that size exactly, and `new(enc_log)` for the generalised endpoint —
/// finding S11b-F3.)
pub(super) fn ntt_log_at(sh: &Shape) -> u32 {
    if super::block_compact::enabled(sh) { return 21; }
    ((sh.log_cols + log2_exact(sh.inv_rate)) as u32).max(zk::MASK_LOG_DOM)
}

/// A bounded prototype ceiling, not a soundness bound. `2^20` is 16x the 125M
/// shape's `2^16` and well inside the field's two-adic range; it exists so
/// that a malformed shape cannot ask for an unbounded table.
const NTT_LOG_MAX: u32 = 20;

fn log2_exact(v: usize) -> usize {
    debug_assert!(v.is_power_of_two(), "a power of two");
    v.trailing_zeros() as usize
}

/// The shapes this module can prove at today. A refusal here is a capability
/// statement, not a soundness one. Since stage 9 the table follows the shape,
/// so what is left to refuse is a shape past the prototype ceiling — and the
/// ENDPOINT's own encoding domain, which is built by a different table and
/// whose two constructions have their own, different ceilings.
pub(crate) fn fits_the_ntt_tables(sh: &Shape) -> Result<(), String> {
    let need = [ntt_log_at(sh) as usize, sh.endpoint_log_n + log2_exact(sh.endpoint_inv_rate)];
    let cap = if super::block_compact::enabled(sh) {21} else {NTT_LOG_MAX};
    if need.iter().any(|k| *k > cap as usize) {
        return Err(format!("private block: this shape's evaluation domain (2^{}) exceeds the module's ceiling (2^{NTT_LOG_MAX})", need.iter().max().expect("two entries")));
    }
    Ok(())
}

/// **STEP C part 2 / S10.** The PCS parameters of a shape: at the toy
/// `log_cols 8`, rate 1/8, `Q = 256`; at the development rung `log_cols 10`,
/// rate 1/4, `Q = 256`. The pad count and the number of opened columns move
/// together — both are `sh.opened_cols` — because `ZkOpts::standard` takes its
/// `q_pad` from `num_col_checks`.
pub(crate) fn pcs_params_at(sh: &Shape) -> PcsParams {
    PcsParams { log_cols: sh.log_cols as u32, inv_rate: sh.inv_rate, num_col_checks: sh.opened_cols }
}

/// the toy profile's PCS parameters (the signature `native_capture.rs` calls)
pub(crate) fn pcs_params() -> PcsParams {
    pcs_params_at(&Shape::toy())
}

/// The PCS parameters of this shape's ENDPOINT geometry — the two external
/// endpoints and (by construction, `run::RunStatement::boundary_spec`) every
/// internal boundary. The same three fields were written out at three call
/// sites; they are one function now so that the T-4 path-length check and the
/// verifiers it guards cannot be reading two different geometries.
pub(crate) fn endpoint_pcs_params(sh: &Shape) -> PcsParams {
    PcsParams { log_cols: sh.endpoint_log_n as u32, inv_rate: sh.endpoint_inv_rate, num_col_checks: sh.opened_cols }
}

/// **STAGE 17, ruling T-1.** A transcript constructed under this profile's
/// hash tag: `Transcript::new` for a legacy-rule profile (the byte-frozen toy
/// and the frozen-seam rung), `Transcript::new_tagged` under its Fiat–Shamir
/// key for every other. [`Shape::hash_tag`] is the one place that choice is
/// made, and every transcript on this path — a block's, a run's, and the run
/// capture's independent rebuild — is built here.
pub(crate) fn tagged_transcript(sh: &Shape, domain: &[u8]) -> Transcript {
    match sh.hash_tag().transcript_key() {
        None => Transcript::new(domain),
        Some(k) => Transcript::new_tagged(domain, *k),
    }
}

/// Header, public statement, endpoint policy and calibration first; no
/// challenge precedes them. The order is T1 section D steps 1-6: PROFILE,
/// `"expected-IO"`, `"public-statement"` (ONE digest over the attention AND
/// feed-forward words), `"parameters"`, `"calibration"`, `"schedule"`.
///
/// **STEP C part 2.** The profile string and the parameter line are the
/// LAYOUT'S OWN SHAPE's, not the toy's (D17: a new shape is a new profile, and
/// it separates its transcript). At `Shape::toy()` the formatted line is the
/// frozen literal byte for byte — `the_toy_parameter_line_is_the_frozen_literal`
/// pins it — so no toy byte moves.
pub(crate) fn transcript(public: &BlockPublic, expected: &ExpectedIo, lay: &Layout) -> Transcript {
    let sh = lay.shape();
    // R2-4 / review finding F-2, defence in depth: the single-block
    // transcript absorbs the synthetic calibration literal below, so it is
    // never built at a trained-calibration shape (both callers refuse first)
    assert!(single_block_profile_allowed(sh).is_ok(), "private block: the single-block transcript at a trained-calibration shape");
    let mut tr = tagged_transcript(sh, sh.profile.as_bytes());
    tr.absorb(b"expected-IO", &expected.to_bytes());
    tr.absorb(b"public-statement", &public.digest());
    tr.absorb(b"parameters", parameter_line(sh).as_bytes());
    // D12 item 5: a receipt cannot be replayed under another approved calibration
    tr.absorb(b"calibration", &super::calibration_identity());
    tr.absorb(b"schedule", &lay.schedule_digest());
    tr
}

/// The `"parameters"` word of the transcript, as a function of the shape. The
/// three feed-forward shifts are calibration constants of the profile family,
/// not shape fields, so they stay literal.
pub(crate) fn parameter_line(sh: &Shape) -> String {
    let base = format!(
        "T{}/d{}/f{}/H{}/KV{}/dh{}/log_cols{}/inv_rate{}/Q{}/P1/sh-g{}-u0-h{}-z{}/two-private-endpoints/one-proof-one-transcript",
        sh.tokens, sh.width, sh.hidden, sh.q_heads, sh.kv_heads, sh.head_dim, sh.log_cols, sh.inv_rate, sh.opened_cols, sh.sh_g, sh.sh_h, sh.sh_z
    );
    if sh.is_frozen_toy() {
        // D17: the toy's line is a frozen literal and gains nothing, ever.
        return base;
    }
    // **THE SECURITY OWNER'S RULING ON STAGE 8's FINDING S11b-F4 (2026-09-20).**
    // The endpoint's commitment parameters reached the transcript only through
    // the endpoint DIGEST, which is a hash the reader of a receipt cannot
    // unfold. In every NEW profile they are stated outright as well, so that
    // the four numbers a verifier's endpoint geometry depends on — the
    // commitment's row width, its inverse rate, its pad count and its row
    // count — are bound to the transcript in a form a human can read. The
    // digest still binds them; this is a second, explicit binding and not a
    // replacement. The toy's bytes do not move; the two development rung
    // profiles' receipts change value (not length), which ruling P-7 allows.
    format!("{base}/endpoint-log_n{}-rate{}-pad{}-rows{}", sh.endpoint_log_n, sh.endpoint_inv_rate, sh.opened_cols, sh.endpoint_rows)
}

pub(super) fn absorb_root(tr: &mut Transcript, label: &[u8], root: &[u8; 32], rows: usize, log_cols: usize) {
    tr.absorb(label, root);
    tr.absorb_u64(b"rows", rows as u64);
    tr.absorb_u64(b"log-cols", log_cols as u64);
}

pub(super) fn commitment(root: [u8; 32], rows: usize, log_cols: usize) -> Commitment {
    Commitment { root, rows, log_cols: log_cols as u32 }
}

/// The value-0 LogUp identity: every witness helper minus the two table helpers plus the
/// zero-sum pair `u`, as ONE all-ones sum claim. No helper sum is ever published.
///
/// `pub(crate)` for ONE reason (step S4): the B-3 acceptance test rebuilds
/// this claim at the development rung's geometry, and it has to be able to
/// show that its reconstruction agrees with THIS function at the toy before
/// anything it says about the rung means anything.
pub(crate) fn logup_sum_claim(lay: &Layout) -> ZClaim {
    let (sh, hids) = (lay.shape(), lay.hids());
    let mut parts = Vec::with_capacity(2 * hids.n_h());
    // (test builds: the lapse of D30 condition 3 leaves the dictionary's two
    // LogUp columns out of the single sum claim)
    let out_of_sum = sh.dd_cap > 0 && super::argument::dd_lapse(super::argument::DD_LAPSE_OUT_OF_SUM);
    for p in lay.h_planes() {
        if out_of_sum && (p == hids.stuple() || p == hids.gdd()) {
            continue;
        }
        let sign = if hids.is_table(p) { Fp2::ONE.neg() } else { Fp2::ONE };
        let (re, im) = lay.h_off[p];
        let log_size = sh.log(hids.dom(p)) as u32;
        parts.push(ZPart { slice: Slice { offset: re, log_size }, coef: sign, point: vec![] });
        parts.push(ZPart { slice: Slice { offset: im, log_size }, coef: sign.mul(Fp2::U), point: vec![] });
    }
    ZClaim { parts, value: Fp2::ZERO }
}

// ---------------------------------------------------------------- opening refusals

pub(crate) type PartKey = (Vec<Fp2>, usize, usize);

/// the PCS column-weight key of a part (zkp_core::pcs::zpart_weights' rule) at
/// a row width of `1 << log_n`
pub(crate) fn part_key_at(p: &ZPart, log_n: usize) -> PartKey {
    let n = 1usize << log_n;
    let ls = p.slice.log_size as usize;
    let (c0, len) = if ls >= log_n { (0, n) } else { (p.slice.offset % n, 1usize << ls) };
    let tail = if p.point.is_empty() { vec![] } else { p.point[ls.saturating_sub(log_n)..].to_vec() };
    (tail, c0, len)
}

/// The column-weight groups a set of claims raises at a row width of
/// `1 << log_n`, in FIRST-OCCURRENCE order — the grouping the PCS itself
/// forms. A single claim whose own parts disagree on a key cannot be opened at
/// all (`zkp-core/src/pcs.rs` asserts), so it is refused here first. Taking
/// `log_n` as a parameter is what lets the row-width bug B-3 be reproduced as
/// a test at a geometry this module cannot yet be instantiated at.
pub(crate) fn opening_groups_at(claims: &[ZClaim], log_n: usize) -> Result<Vec<(PartKey, usize)>, String> {
    let mut groups: Vec<(PartKey, usize)> = Vec::new();
    for claim in claims {
        let key = part_key_at(&claim.parts[0], log_n);
        if claim.parts.iter().any(|p| part_key_at(p, log_n) != key) {
            return Err("private block: claim parts with different column weights".into());
        }
        match groups.iter_mut().find(|(k, _)| *k == key) {
            Some((_, count)) => *count += 1,
            None => groups.push((key, 1)),
        }
    }
    Ok(groups)
}

fn part_rows(p: &ZPart, n: usize) -> std::ops::Range<usize> {
    let r0 = p.slice.offset / n;
    r0..r0 + (1usize << p.slice.log_size).div_ceil(n)
}

/// THE SCHEDULE AUDIT (whole commitment, not one site): every reserved pair row is
/// touched by exactly ONE claim with a nonzero coefficient; every evaluation claim
/// touches exactly one pair (its own, two adjacent rows); only the sum claim may be
/// pairless, and it must cover the zero-sum rows; nothing but the proximity
/// combination touches the proximity pair. With that, the map from (one pair per
/// group, the proximity pair) to (group vectors, proximity vector) is block
/// triangular with invertible diagonal, so the opened vectors are jointly uniform
/// whatever the data is. PREMISE, not proven here: independence from the sampled
/// columns, the salted paths and the CFS channel (the joint-view gate of the
/// construction section 7 is still owed on captured receipts).
///
/// **D63 L4 finding 3.** "Invertible diagonal" needs each pair's two row weights to
/// be linearly independent over the BASE field (the mask rows are base-field rows),
/// which a nonzero coefficient alone does not give. The audit therefore computes the
/// weights the claim actually induces on its pair (`pcs::zpart_row_weight`, its point
/// included) and refuses a zero determinant, for every evaluation claim and for the
/// sum claim's zero-sum pair. A nonzero member coefficient `c` of the opening's group
/// keeps the pair independent (`det(c a, c b) = N(c) det(a, b)`, and `N(c) != 0` since
/// 7 is a non-residue), so the per-claim check suffices.
pub(crate) fn audit_claims(claims: &[ZClaim], n: usize, rows: usize, site_rows: &[usize], sum_rows: Option<[usize; 2]>, prox: usize) -> Result<(), String> {
    let fail = |what: &str| Err(format!("private block: mask schedule audit: {what}"));
    if prox + 2 != rows || site_rows.len() % 2 != 0 {
        return fail("proximity pair placement");
    }
    if !n.is_power_of_two() {
        return fail("the row width is not a power of two");
    }
    let log_n = n.trailing_zeros() as usize;
    let mut uses = vec![0usize; rows];
    let is_site = |r: usize| site_rows.binary_search(&r).is_ok();
    for (ci, claim) in claims.iter().enumerate() {
        let mut touched: Vec<usize> = Vec::new();
        for part in &claim.parts {
            let pr = part_rows(part, n);
            if pr.end > prox {
                return fail("a claim reaches the proximity pair or leaves the commitment");
            }
            for r in pr.filter(|r| is_site(*r)) {
                if part.coef.is_zero() {
                    return fail("zero terminal mask coefficient; discard attempt");
                }
                touched.push(r);
            }
        }
        let is_sum = claim.parts.iter().all(|p| p.point.is_empty());
        let weight = |row: usize| claim.parts.iter().fold(Fp2::ZERO, |acc, p| acc.add(pcs::zpart_row_weight(p, log_n, row)));
        match (is_sum, sum_rows) {
            (true, Some(u)) if ci + 1 == claims.len() => {
                let covered = |row: usize| claim.parts.iter().any(|p| part_rows(p, n).contains(&row) && !p.coef.is_zero());
                if !touched.is_empty() || !covered(u[0]) || !covered(u[1]) {
                    return fail("the sum claim is not masked by the zero-sum pair alone");
                }
                if determinant(weight(u[0]), weight(u[1])).is_zero() {
                    return fail("the zero-sum pair's weights are dependent over the base field");
                }
            }
            (false, _) => {
                if touched.len() != 2 || touched[1] != touched[0] + 1 || (touched[0] - site_rows[0]) % 2 != 0 {
                    return fail("a claim does not carry exactly its own reserved pair");
                }
                if determinant(weight(touched[0]), weight(touched[1])).is_zero() {
                    return fail("a claim's reserved pair weights are dependent over the base field");
                }
            }
            _ => return fail("unexpected sum claim"),
        }
        for r in touched {
            uses[r] += 1;
        }
    }
    if site_rows.iter().any(|r| uses[*r] != 1) {
        return fail("a reserved pair is unused or shared between claims");
    }
    Ok(())
}

fn determinant(a: Fp2, b: Fp2) -> Fp {
    a.c0.mul(b.c1).sub(a.c1.mul(b.c0))
}

/// Refusal logic with an injectable draw (deterministic negative controls); the live
/// caller draws once from a CLONED PCS challenge prefix and never resamples.
pub(crate) fn check_opening_challenges(groups: &[usize], rows: usize, prox: usize, mut draw: impl FnMut() -> Fp2) -> Result<(), String> {
    for &count in groups {
        if (0..count).map(|_| draw()).any(|c| c.is_zero()) {
            return Err("zero group member coefficient; discard attempt".into());
        }
    }
    let rho: Vec<Fp2> = (0..rows).map(|_| draw()).collect();
    if prox + 1 >= rows || determinant(rho[prox], rho[prox + 1]).is_zero() {
        return Err("dependent proximity mask coefficients; discard attempt".into());
    }
    Ok(())
}

/// Audit, exact group count, and the challenge refusals of ONE opening. Public inputs only.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_opening(claims: &[ZClaim], log_n: usize, rows: usize, site_rows: &[usize], sum_rows: Option<[usize; 2]>, prox: usize, want_groups: usize, tr: &Transcript) -> Result<(), String> {
    audit_claims(claims, 1usize << log_n, rows, site_rows, sum_rows, prox)?;
    // first-occurrence grouping, as the PCS forms it
    let groups = opening_groups_at(claims, log_n)?;
    if groups.len() != want_groups {
        return Err(format!("private block: {} opening groups, the schedule declares {want_groups}", groups.len()));
    }
    let counts: Vec<usize> = groups.iter().map(|(_, c)| *c).collect();
    let mut replay = Transcript::clone_state(tr);
    check_opening_challenges(&counts, rows, prox, || replay.challenge_fp2())
}

/// (claims of A, H, input endpoint, output endpoint), H closed by the LogUp sum claim
fn finish_claims(claims: [Vec<ZClaim>; 4], lay: &Layout) -> [Vec<ZClaim>; 4] {
    let [a, mut h, i, o] = claims;
    h.push(logup_sum_claim(lay));
    [a, h, i, o]
}

pub(crate) const ENDPOINT_ROWS: usize = 7;
const ENDPOINT_PROX: usize = 4;
/// `private_seam::MASK_ROWS`: the terminal pair and three proximity rows that
/// sit above a seam commitment's data rows, at every shape the seam accepts.
const ENDPOINT_MASK_ROWS: usize = 5;

/// The endpoint geometry of a shape: `(rows, data rows, proximity row)`. The
/// toy's is the frozen `(7, 2, 4)`.
///
/// **S11a.** A `private_seam` commitment is `data` rows, the terminal pair at
/// `(data, data + 1)` and three proximity rows from `data + 2`, so
/// `rows = data + MASK_ROWS` with `MASK_ROWS = 5` and the geometry is
/// `(rows, rows - 5, rows - 3)` at every shape the frozen seam accepts. At
/// the rung that is 21 rows: the PADDED `(32, 128)` endpoint is 4,096 words,
/// exactly the seam's ceiling, and `4096 / 256 = 16` data rows. **S11b is
/// still owed**: 125M's endpoint plane is 393,216 words (`log_len` 19 against
/// `MAX_LOG_LEN` 12) and the frozen seam cannot carry it at all, so a
/// generalised endpoint must be built BESIDE `private_seam.rs` and the rung
/// re-run with it before anything runs at 125M.
pub(super) fn endpoint_geometry(sh: &Shape) -> Result<(usize, usize, usize), String> {
    let rows = sh.endpoint_rows;
    if rows <= ENDPOINT_MASK_ROWS {
        return Err(format!("private block: endpoint geometry of {rows} rows has no data rows"));
    }
    let g = (rows, rows - ENDPOINT_MASK_ROWS, rows - ENDPOINT_MASK_ROWS + 2);
    // **FINDING F-1's sweep.** This was a `debug_assert!`, which the release
    // profile — the only one anything is proved in — compiles out. It costs
    // two comparisons to make it a refusal, and what it pins is the FROZEN
    // toy's endpoint geometry, so it is a real check now.
    if rows == ENDPOINT_ROWS && g != (ENDPOINT_ROWS, 2, ENDPOINT_PROX) {
        return Err("private block: the toy's frozen endpoint geometry moved".into());
    }
    Ok(g)
}

// The endpoint planes are `private_seam` commitments: 2 data rows, the terminal pair
// (2, 3) and three proximity rows from row 4. The seven-row geometry does not end in
// its proximity pair, so the one claim's shape is checked directly; the challenge
// refusals require rows (4, 5) independent, exactly as the repaired FFN IO profile.
pub(super) fn check_endpoint_opening(claims: &[ZClaim], sh: &Shape, tr: &Transcript) -> Result<(), String> {
    let (rows, data, prox) = endpoint_geometry(sh)?;
    let n = 1usize << sh.endpoint_log_n;
    let ok = claims.len() == 1
        && claims[0].parts.len() == 3
        && part_rows(&claims[0].parts[0], n) == (0..data)
        && part_rows(&claims[0].parts[1], n) == (data..data + 1)
        && part_rows(&claims[0].parts[2], n) == (data + 1..data + 2)
        && claims[0].parts.iter().all(|p| !p.coef.is_zero());
    if !ok {
        return Err("private block: endpoint claim differs from the declared schedule".into());
    }
    let mut replay = Transcript::clone_state(tr);
    check_opening_challenges(&[1], rows, prox, || replay.challenge_fp2())
}

// ---------------------------------------------------------------- prover

/// integer lookup values per lookup of a domain, over the domain's PADDED
/// extent at this layout's shape (`Dom::len()` is the toy's)
pub(super) fn lookup_values(lay: &Layout, wit: &Witness, dom: Dom) -> Vec<Vec<i64>> {
    lookup_values_at(lay, wit, dom, LOOKUP_PAR_MIN)
}

/// **STAGE 29 (finding S28-R1).** The word count above which the looked
/// columns of a domain are built in parallel, as stage 28 chose it: a constant
/// of the PRODUCTION call and an ARGUMENT of [`lookup_values_at`].
pub(super) const LOOKUP_PAR_MIN: usize = 1 << 17;

pub(super) fn lookup_values_at(lay: &Layout, wit: &Witness, dom: Dom, par_min: usize) -> Vec<Vec<i64>> {
    let len = lay.shape().size(dom);
    let lks = lay.lookups(dom);
    let col = |l: &Lk| -> Vec<i64> { (0..len).map(|x| l.terms.iter().fold(l.cst, |a, (p, c)| a.wrapping_add(c.wrapping_mul(wit.planes[*p][x])))).collect() };
    // **STAGE 28.** Each column is an independent per-index map of wrapping
    // integer arithmetic. The parallel iterator is INDEXED, so the columns
    // come back in their own order with their own words; small domains stay
    // on one thread.
    if lks.len() > 1 && lks.len() * len >= par_min {
        use rayon::prelude::*;
        return lks.par_iter().map(&col).collect();
    }
    lks.iter().map(col).collect()
}

/// **STAGE 29 (finding S28-R1).** The word count above which the byte
/// histogram is summed in chunks, as stage 28 chose it: a constant of the
/// PRODUCTION call and an ARGUMENT of [`byte_histogram_at`].
pub(super) const HISTOGRAM_PAR_MIN: u64 = 1 << 17;

/// **STAGE 28, extracted in STAGE 29.** The `U8_LEN` byte multiplicities of
/// every looked column of every lookup domain.
///
/// A histogram is a sum of integers: partitioning the words changes no bin,
/// and the bins are added back in a fixed order, so the chunked form is the
/// serial form's vector. The serial form stays for small shapes. (A value
/// outside the table counts into entry 0, exactly as before: only the LogUp
/// identity can catch it.) `lookup_words` is the PUBLIC word count of the
/// shape, which is what chooses the branch — never a witness value.
/// **RULING CS-3** (ported from the 125M lane, stage 40). How many looked
/// words are outside the byte table — the words [`byte_histogram_at`] files
/// in entry 0. A count of public-length columns, parallel above the same
/// public threshold as the histogram.
fn u8_misses_of(looked: &[(Dom, Vec<Vec<i64>>)], lookup_words: u64) -> usize {
    let miss = |c: &Vec<i64>| c.iter().filter(|v| !(0..U8_LEN as i64).contains(*v)).count();
    if lookup_words >= HISTOGRAM_PAR_MIN {
        use rayon::prelude::*;
        let cols: Vec<&Vec<i64>> = looked.iter().flat_map(|(_, cols)| cols.iter()).collect();
        return cols.par_iter().map(|c| miss(c)).sum();
    }
    looked.iter().flat_map(|(_, cols)| cols.iter()).map(miss).sum()
}

/// **RULING CS-3's name.**
pub(super) const LOOKUP_MISS_REFUSAL: &str = "private block: ruling CS-3 — the witness looks up a value that is not a row of its table";

/// **RULING CS-3: the ONE refusal of a lookup miss** (text per errata K-1
/// and K-2: what precedes the refusal, and the CLASS of the miss only, never
/// a count). A CHEATING prover does not run this check, and the soundness
/// tests play one: under `#[cfg(test)]` a thread-local switch
/// ([`CheatingProver`]) makes it return `Ok`. A release build has no switch.
fn refuse_lookup_misses(u8: usize, exp: usize, act: usize) -> Result<(), String> {
    #[cfg(test)]
    if CHEATING_PROVER.with(|c| c.get()) {
        return Ok(());
    }
    if u8 + exp + act == 0 {
        return Ok(());
    }
    let families: Vec<&str> = [(u8, "the byte table"), (exp, "the exp table"), (act, "the activation table")].iter().filter(|(n, _)| *n > 0).map(|(_, f)| *f).collect();
    Err(format!(
        "{LOOKUP_MISS_REFUSAL}; the table family that missed: {} (the class of the miss only, never a count — ruling K-2). It is refused before this block's A mask rows are drawn, its A commitment is made or any challenge of it is drawn. What precedes the refusal: in a single block, the transcript header's absorbs; inside a run, the run header, every earlier stage, this stage's header absorbs and, below the last block, the boundary B_k to the next block, drawn from the run's stream, committed and absorbed (ruling M-9).",
        families.join(", ")
    ))
}

/// The exp lookups' histogram over the table's `U8_LEN` entries and the
/// count of looked pairs that are not a row of the table (ruling CS-3;
/// a miss is filed in entry 0, exactly as before). Shared by `prove_core`
/// and [`check_lookup_misses`].
fn exp_histogram(deltas: &[i64], e_plane: &[i64], exp: &[i64]) -> (Vec<u64>, usize) {
    // [ZK60-METAL M15] long columns counted over 64 Ki chunks in parallel and
    // summed (integer counts: the sequential loop's totals)
    if deltas.len() >= 1 << 17 {
        use rayon::prelude::*;
        const CH: usize = 1 << 16;
        return deltas
            .par_chunks(CH)
            .enumerate()
            .map(|(ci, ds)| {
                let mut m = vec![0u64; U8_LEN];
                let mut missed = 0usize;
                for (k, d) in ds.iter().enumerate() {
                    let hit = (0..U8_LEN as i64).contains(d) && exp[*d as usize] == e_plane[ci * CH + k];
                    missed += usize::from(!hit);
                    m[if hit { *d as usize } else { 0 }] += 1;
                }
                (m, missed)
            })
            .reduce(
                || (vec![0u64; U8_LEN], 0usize),
                |(mut x, mx), (y, my)| {
                    for (a, b) in x.iter_mut().zip(y) {
                        *a += b;
                    }
                    (x, mx + my)
                },
            );
    }
    let mut m = vec![0u64; U8_LEN];
    let mut missed = 0usize;
    for (x, d) in deltas.iter().enumerate() {
        let hit = (0..U8_LEN as i64).contains(d) && exp[*d as usize] == e_plane[x];
        missed += usize::from(!hit);
        m[if hit { *d as usize } else { 0 }] += 1;
    }
    (m, missed)
}

/// The activation lookups' histogram and miss count (ruling CS-3), as
/// [`exp_histogram`].
fn act_histogram(idx: &[i64], a16_plane: &[i64], act: &[i16]) -> (Vec<u64>, usize) {
    let mut m = vec![0u64; U8_LEN];
    let mut missed = 0usize;
    for (x, i) in idx.iter().enumerate() {
        let hit = (0..U8_LEN as i64).contains(i) && i64::from(act[*i as usize]) == a16_plane[x];
        missed += usize::from(!hit);
        m[if hit { *i as usize } else { 0 }] += 1;
    }
    (m, missed)
}

/// **NATIVE R9 (D30): the dictionary's tuples as the prover sees them.**
/// `(queries, table)`: per `Dom::S` position the score entry's compressed
/// tuple `gamma TAG_DD + Sum + beta (mask E) + beta^2 P`, and per `Dom::Dd`
/// slot the dictionary's `gamma TAG_DD + Sum + beta e + beta^2 P_dict`, with
/// `Sum` read at the position's `(h, t)` row (B-4) and `mask` the public
/// causal support. Shared by the prover's helper columns and (through the
/// integer form [`dd_misses`]) by the CS-3 check.
pub(crate) fn dd_tuples(lay: &Layout, wit: &Witness, ecol: &[i64], beta: Fp2, g_dd: Fp2) -> (Vec<Fp2>, Vec<Fp2>) {
    let (sh, ids) = (lay.shape(), lay.ids());
    let (tp, cap) = (sh.t_pad, sh.dd_cap);
    let beta2 = beta.mul(beta);
    let sum = &wit.planes[ids.at(A_SUM)];
    let (e, p) = (&wit.planes[ids.at(A_E)], &wit.planes[ids.at(A_P)]);
    // (test builds: the D-4 lapse drops the key on both sides)
    let keyed = !super::argument::dd_lapse(super::argument::DD_LAPSE_DROP_KEY);
    let tup = |s: i64, e: i64, p: i64| g_dd.add(if keyed { Fp2::from_i64(s) } else { Fp2::ZERO }).add(beta.mul(Fp2::from_i64(e))).add(beta2.mul(Fp2::from_i64(p)));
    let q: Vec<Fp2> = (0..sh.size(Dom::S))
        .map(|x| {
            let (ht, j) = (x / tp, x % tp);
            let me = if j <= ht % tp { e[x] } else { 0 };
            tup(sum[ht], me, p[x])
        })
        .collect();
    let pd = &wit.planes[ids.pdict()];
    let t: Vec<Fp2> = (0..sh.size(Dom::Dd)).map(|x| tup(sum[x / cap], ecol[x % cap], pd[x])).collect();
    (q, t)
}

/// **NATIVE R9 (D30, CHECK.md B-8): the defensive dictionary-miss count** —
/// how many score entries' integer tuples `(Sum, mask E, P)` are no tuple of
/// their own row's dictionary. Zero for any witness the builder admits.
pub(crate) fn dd_misses(lay: &Layout, wit: &Witness, ecol: &[i64]) -> usize {
    let (sh, ids) = (lay.shape(), lay.ids());
    let (tp, cap) = (sh.t_pad, sh.dd_cap);
    let (e, p, pd) = (&wit.planes[ids.at(A_E)], &wit.planes[ids.at(A_P)], &wit.planes[ids.pdict()]);
    (0..sh.size(Dom::S))
        .filter(|&x| {
            let (ht, j) = (x / tp, x % tp);
            let me = if j <= ht % tp { e[x] } else { 0 };
            !(0..cap).any(|k| ecol[k] == me && pd[ht * cap + k] == p[x])
        })
        .count()
}

/// **NATIVE R9: ruling CS-3's refusal for the dictionary family** (the class
/// of the miss only, never a count — K-2; a cheating prover skips it in test
/// builds exactly as [`refuse_lookup_misses`])
fn refuse_dictionary_misses(missed: usize) -> Result<(), String> {
    #[cfg(test)]
    if CHEATING_PROVER.with(|c| c.get()) {
        return Ok(());
    }
    if missed == 0 {
        return Ok(());
    }
    Err(format!("{LOOKUP_MISS_REFUSAL}; the table family that missed: the division dictionary (the class of the miss only, never a count — ruling K-2). It is refused before this block's A mask rows are drawn, its A commitment is made or any challenge of it is drawn."))
}

// CHECK.md D-8, TEST BUILDS ONLY: the multiplicities a cheating prover uses
// in the dictionary's table helper after alpha, against the honest `A` plane
#[cfg(test)]
thread_local! {
    static DD_MOVED_MULTIPLICITY: std::cell::Cell<Option<(usize, usize)>> = const { std::cell::Cell::new(None) };
}

/// TEST ONLY: while set, the prover moves one dictionary count from slot
/// position `from` to `to` in the TABLE HELPER only (the committed `M_dd`
/// stays honest) — the CHECK.md D-8 attack on a construction that commits
/// the multiplicities in `A`
#[cfg(test)]
pub(crate) fn set_dd_moved_multiplicity(v: Option<(usize, usize)>) {
    DD_MOVED_MULTIPLICITY.with(|c| c.set(v));
}

#[cfg(test)]
fn dd_moved_multiplicity() -> Option<(usize, usize)> {
    DD_MOVED_MULTIPLICITY.with(|c| c.get())
}

/// [HOST-FAST-W2 W2-2] Parallel row-wise fused exp histogram directly over
/// `(A_S8, A_MX, A_E)` without allocating `deltas: Vec<i64>` or dividing per word.
/// Returns exact integer counts and miss count identical to
/// `exp_histogram(&exp_deltas(lay, wit), &wit.planes[ids.at(A_E)], &public.exp)`.
#[cold]
#[inline(never)]
fn exp_histogram_direct(lay: &Layout, wit: &Witness, public: &super::AttentionPublic) -> (Vec<u64>, usize) {
    let (sh, ids) = (lay.shape(), lay.ids());
    let tp = sh.t_pad;
    let n_rows = sh.h_pad * tp;
    let total = n_rows * tp;
    let s8 = &wit.planes[ids.at(A_S8)][..total];
    let mx = &wit.planes[ids.at(A_MX)][..n_rows];
    let e_plane = &wit.planes[ids.at(A_E)][..total];
    let exp = &public.exp;
    let count_head = |h: usize, m: &mut [u64; U8_LEN], missed: &mut usize| {
        let h_row = h * tp;
        for t in 0..tp {
            let ht = h_row + t;
            let base = ht * tp;
            let m_ht = mx[ht];
            let s_row = &s8[base..base + tp];
            let e_row = &e_plane[base..base + tp];
            for j in 0..=t {
                let d = m_ht.wrapping_sub(s_row[j]);
                if (0..U8_LEN as i64).contains(&d) && exp[d as usize] == e_row[j] {
                    m[d as usize] += 1;
                } else {
                    *missed += 1;
                    m[0] += 1;
                }
            }
            if t + 1 < tp {
                let d_mask = m_ht.wrapping_sub(MASK_SCORE);
                if (0..U8_LEN as i64).contains(&d_mask) {
                    let bucket = d_mask as usize;
                    let want_e = exp[bucket];
                    let mut hits = 0u64;
                    let mut misses = 0usize;
                    for &ev in &e_row[t + 1..tp] {
                        if ev == want_e {
                            hits += 1;
                        } else {
                            misses += 1;
                        }
                    }
                    m[bucket] += hits;
                    m[0] += misses as u64;
                    *missed += misses;
                } else {
                    let tail = tp - 1 - t;
                    m[0] += tail as u64;
                    *missed += tail;
                }
            }
        }
    };
    if total >= 1 << 17 && sh.h_pad > 1 {
        use rayon::prelude::*;
        let (m, missed) = (0..sh.h_pad)
            .into_par_iter()
            .fold(
                || ([0u64; U8_LEN], 0usize),
                |(mut m, mut missed), h| {
                    count_head(h, &mut m, &mut missed);
                    (m, missed)
                },
            )
            .reduce(
                || ([0u64; U8_LEN], 0usize),
                |(mut x, mx), (y, my)| {
                    for i in 0..U8_LEN {
                        x[i] += y[i];
                    }
                    (x, mx + my)
                },
            );
        (m.to_vec(), missed)
    } else {
        let mut m = [0u64; U8_LEN];
        let mut missed = 0usize;
        for h in 0..sh.h_pad {
            count_head(h, &mut m, &mut missed);
        }
        (m.to_vec(), missed)
    }
}

/// **NATIVE R6 (review r5 note N-r5-a): ruling CS-3's lookup-miss refusal,
/// run on a witness BEFORE any proof exists.** The trained stack's sealing
/// pass calls it on every sealed witness, so "every refusal of an
/// inadmissible chain happens before the run header" (ruling H-1) is a
/// fact of the code rather than an argument about the witness builder's
/// range checks. The same counts `prove_core` computes (the looked byte
/// columns, the exp and activation pairs) and the same named refusal (the
/// class of the miss only, never a count; a cheating prover skips it in
/// test builds exactly as in `prove_core`).
pub(crate) fn check_lookup_misses(sh: &Shape, lay: &Layout, blk: &BlockPublic, wit: &Witness) -> Result<(), String> {
    lay.check_is_for_shape(sh)?;
    blk.check_for_shape(sh)?;
    scan_lookup_misses(sh, lay, blk, wit, false).map(|_| ())
}

/// [A33] [`check_lookup_misses`] without `blk.check_for_shape(sh)`: the layout check, then the
/// miss scan. **Precondition (the caller's to hold):** the block's public check
/// (`BlockPublic::check_for_shape`, which at a non-Legacy shape is `check_accuracy_for_shape`)
/// has already passed for THIS shape, on THIS block, with no change to either since. Today's
/// one caller is `trained_block::seal_chain`, whose witness build (`witness::build_for_block`) has
/// just run that check on the same `&BlockPublic`, and only when the shape the build checked equals
/// the shape handed here (see the comment at the call). Every other caller uses
/// [`check_lookup_misses`].
pub(crate) fn check_lookup_misses_after_public_check(sh: &Shape, lay: &Layout, blk: &BlockPublic, wit: &Witness) -> Result<(), String> {
    lay.check_is_for_shape(sh)?;
    scan_lookup_misses(sh, lay, blk, wit, false).map(|_| ())
}

/// **[HOST-FAST-W2 W2-2]** Exact same CS-3 miss checks and refusal strings as
/// [`check_lookup_misses`] (or [`check_lookup_misses_after_public_check`] when
/// `public_checked` is true), taking ownership of `wit` and binding the computed
/// `(m_u8, m_rng, m_exp, m_act)` histograms privately inside a [`SealedWitness`]
/// so no caller can mutate `wit` or pair its histograms with a different witness.
#[cold]
#[inline(never)]
pub(crate) fn check_lookup_misses_sealed(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    wit: Witness,
    public_checked: bool,
) -> Result<SealedWitness, String> {
    lay.check_is_for_shape(sh)?;
    if !public_checked {
        blk.check_for_shape(sh)?;
    }
    let hists = scan_lookup_misses(sh, lay, blk, &wit, true)?;
    Ok(SealedWitness { wit, hists })
}

fn scan_lookup_misses(sh: &Shape, lay: &Layout, blk: &BlockPublic, wit: &Witness, collect: bool) -> Result<Option<Box<SealedHistograms>>, String> {
    let ids = lay.ids();
    if wit.planes.len() != ids.n_a() {
        return Err("private block: witness shape".into());
    }
    // [A17] at a W16 profile, the one-term columns read from their planes (the
    // same counts; `HL_A17_LOOKED=0` builds every column, as before)
    let views_on = sh.range16() && looked_cols_on();
    let looked: Vec<(Dom, Vec<Vec<i64>>)> = if views_on { Vec::new() } else { lay.lookup_doms().iter().map(|d| (*d, lookup_values(lay, wit, *d))).collect() };
    let lookup_words: u64 = looked.iter().map(|(d, cols)| (cols.len() * sh.size(*d)) as u64).sum();
    let w2_on = crate::zk::host_fast_w2_on();
    let (m_exp, exp_missed) = if w2_on {
        exp_histogram_direct(lay, wit, blk.attention())
    } else {
        exp_histogram(&exp_deltas(lay, wit), &wit.planes[ids.at(A_E)], &blk.attention().exp)
    };
    let (m_act, act_missed) = match blk.accuracy() {
        Some(data) => super::accuracy_act::histogram(sh, data, &wit.planes[ids.at(A_G8)], &wit.planes[ids.at(A_A16)])?,
        None => act_histogram(&act_indices(lay, wit), &wit.planes[ids.at(A_A16)], &blk.feed_forward().act),
    };
    let (m_u8, m_rng, u8_or_range_missed) = if views_on {
        if w2_on {
            w16_histograms_w2_from_wit(lay, wit)
        } else {
            let built: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, looked_built(lay, wit, *d))).collect();
            let views: Vec<(Dom, Vec<LookedCol<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols(lay, wit, *d, b))).collect();
            w16_histograms_cols(lay, &views)
        }
    } else if sh.range16() {
        w16_histograms(lay, &looked)
    } else {
        let missed = u8_misses_of(&looked, lookup_words);
        let m_u8 = if collect { byte_histogram_at(&looked, lookup_words, HISTOGRAM_PAR_MIN) } else { Vec::new() };
        (m_u8, Vec::new(), missed)
    };
    refuse_lookup_misses(u8_or_range_missed, exp_missed, act_missed)?;
    // NATIVE R9 (D30, CHECK.md B-8): the dictionary family, in the sealing
    // pass too, before `A` and before the header
    if sh.dd_cap > 0 {
        refuse_dictionary_misses(dd_misses(lay, wit, &blk.attention().dd_e_column(sh.dd_cap)?))?;
    }
    if !collect {
        return Ok(None);
    }
    Ok(Some(Box::new(SealedHistograms {
        sh: sh.clone(),
        blk_digest: blk.lookup_tables_digest(),
        m_u8,
        m_rng,
        m_exp,
        m_act,
        zero_misses: u8_or_range_missed == 0 && exp_missed == 0 && act_missed == 0,
    })))
}

// **RULING CS-3's test-only switch: the soundness tests' CHEATING PROVER.**
#[cfg(test)]
thread_local! {
    static CHEATING_PROVER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While alive, this thread's prover skips ruling CS-3's refusal, and the run
/// prover ruling CS-6's comparison of the blocks it is handed with the ones
/// its statement names (test only).
#[cfg(test)]
pub(crate) struct CheatingProver {
    was: bool,
}

/// Whether a [`CheatingProver`] guard lives on this thread (test only).
#[cfg(test)]
pub(crate) fn cheating_prover_is_on() -> bool {
    CHEATING_PROVER.with(|c| c.get())
}

#[cfg(test)]
impl CheatingProver {
    pub(crate) fn on() -> CheatingProver {
        CheatingProver { was: CHEATING_PROVER.with(|c| c.replace(true)) }
    }
}

#[cfg(test)]
impl Drop for CheatingProver {
    fn drop(&mut self) {
        CHEATING_PROVER.with(|c| c.set(self.was));
    }
}

/// **D55 REVIEW F5 (2026-11-01), TEST BUILDS ONLY: every thread-local test
/// switch that `prove_core` / `verify_core` (and what they call) read, as one
/// value that can cross a thread boundary.** Each switch is a `thread_local`
/// so that tests running in parallel never see each other's; the price is
/// that a prover or verifier on a WORKER thread (the D55 fork pool) sees none
/// of the calling test's switches, so a ported tamper test would silently run
/// the honest fork body. A test path that spawns workers captures this on the
/// calling thread and installs it in each worker ([`ThreadHooks::install`]).
///
/// Carried: the CS-3 / CS-6 cheating-prover switch, the moved-multiplicity
/// hooks (D-8 and F-4), the W16 misfiled range, the D30 lapse bits
/// (`argument.rs`), the W16 collapsed range tags (`range16.rs`), the forced
/// legacy hash rule (`shape.rs`) and the timing override (`timing.rs`). Not
/// carried: the witness builder's hooks (`witness.rs`' dictionary cheat and
/// `review_d24_tests`' forged softmax), which act where a witness is BUILT,
/// and a run source builds every witness on the calling thread.
///
/// A release build has none of this: the struct, its methods, the guard and
/// every getter it reads are `#[cfg(test)]`.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ThreadHooks {
    pub cheating_prover: bool,
    pub dd_moved_multiplicity: Option<(usize, usize)>,
    pub moved_multiplicity: Option<(usize, usize, usize)>,
    pub misfiled_range: Option<(u32, u32)>,
    pub dd_lapse: u8,
    pub collapsed_range_tags: bool,
    pub force_legacy_hash_rule: bool,
    pub timing_force: Option<bool>,
}

#[cfg(test)]
impl ThreadHooks {
    /// this thread's switches, as they stand
    pub(crate) fn capture() -> ThreadHooks {
        ThreadHooks {
            cheating_prover: CHEATING_PROVER.with(|c| c.get()),
            dd_moved_multiplicity: DD_MOVED_MULTIPLICITY.with(|c| c.get()),
            moved_multiplicity: MOVED_MULTIPLICITY.with(|c| c.get()),
            misfiled_range: MISFILED_RANGE.with(|c| c.get()),
            dd_lapse: super::argument::dd_lapse_bits(),
            collapsed_range_tags: super::range16::collapsed_range_tags(),
            force_legacy_hash_rule: super::shape::forced_legacy_hash_rule(),
            timing_force: super::timing::forced(),
        }
    }

    /// Install these switches on THIS thread; the guard puts back what the
    /// thread held before, on every path.
    pub(crate) fn install(self) -> ThreadHooksGuard {
        let was = ThreadHooks::capture();
        self.set();
        ThreadHooksGuard { was }
    }

    fn set(&self) {
        CHEATING_PROVER.with(|c| c.set(self.cheating_prover));
        DD_MOVED_MULTIPLICITY.with(|c| c.set(self.dd_moved_multiplicity));
        MOVED_MULTIPLICITY.with(|c| c.set(self.moved_multiplicity));
        MISFILED_RANGE.with(|c| c.set(self.misfiled_range));
        super::argument::set_dd_lapse(self.dd_lapse);
        super::range16::set_collapsed_range_tags(self.collapsed_range_tags);
        super::shape::set_force_legacy_hash_rule(self.force_legacy_hash_rule);
        super::timing::force(self.timing_force);
    }
}

/// what [`ThreadHooks::install`] returns: dropping it restores the thread's
/// own switches (test only)
#[cfg(test)]
pub(crate) struct ThreadHooksGuard {
    was: ThreadHooks,
}

#[cfg(test)]
impl Drop for ThreadHooksGuard {
    fn drop(&mut self) {
        self.was.set();
    }
}

pub(super) fn byte_histogram_at(looked: &[(Dom, Vec<Vec<i64>>)], lookup_words: u64, par_min: u64) -> Vec<u64> {
    let bin = |v: &i64| -> usize {
        if (0..U8_LEN as i64).contains(v) {
            *v as usize
        } else {
            0
        }
    };
    if lookup_words >= par_min {
        use rayon::prelude::*;
        let cols: Vec<&Vec<i64>> = looked.iter().flat_map(|(_, cols)| cols.iter()).collect();
        return cols
            .par_iter()
            .flat_map(|c| c.par_chunks(1 << 16))
            .map(|chunk| {
                let mut b = vec![0u64; U8_LEN];
                for v in chunk {
                    b[bin(v)] += 1;
                }
                b
            })
            .reduce(
                || vec![0u64; U8_LEN],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b.iter()) {
                        *x += *y;
                    }
                    a
                },
            );
    }
    let mut m_u8 = vec![0u64; U8_LEN];
    for (_, cols) in looked {
        for v in cols.iter().flatten() {
            m_u8[bin(v)] += 1;
        }
    }
    m_u8
}

// ---------------------------------------------------------------- W16 (D54)

/// **W16: the byte histogram, one histogram per range family, and how many
/// looked words lie outside their OWN family's table** (the miss count ruling
/// CS-3 refuses on). Each column is binned by its lookup's tag. The bins are
/// integer sums, so the parallel reduction's order changes no bin. A byte miss
/// files in entry 0 as the byte histogram always has; a range miss files
/// nowhere. Either way the honest prover refuses before `A`'s masks.
pub(super) fn w16_histograms(lay: &Layout, looked: &[(Dom, Vec<Vec<i64>>)]) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    use rayon::prelude::*;
    let widths: Vec<u32> = lay.shape().range_families().iter().map(|f| f.width).collect();
    let mut chunks: Vec<(&[i64], LkTag)> = Vec::new();
    for (dom, cols) in looked {
        for (c, l) in cols.iter().zip(lay.lookups(*dom)) {
            chunks.extend(c.chunks(1 << 16).map(|ch| (ch, l.tag)));
        }
    }
    let fresh = || (vec![0u64; U8_LEN], widths.iter().map(|w| vec![0u64; 1usize << w]).collect::<Vec<_>>(), 0usize);
    chunks
        .par_iter()
        .fold(fresh, |mut acc, &(ch, tag)| {
            match tag {
                LkTag::U8 => {
                    for v in ch {
                        if (0..U8_LEN as i64).contains(v) {
                            acc.0[*v as usize] += 1;
                        } else {
                            acc.0[0] += 1;
                            acc.2 += 1;
                        }
                    }
                }
                LkTag::Range(w) => {
                    let f = widths.iter().position(|x| *x == w).expect("a W16 lookup's width is one of the shape's range families");
                    let n = 1i64 << w;
                    for v in ch {
                        if (0..n).contains(v) {
                            acc.1[f][*v as usize] += 1;
                        } else {
                            acc.2 += 1;
                        }
                    }
                }
            }
            acc
        })
        .reduce(fresh, |mut a, b| {
            for (x, y) in a.0.iter_mut().zip(&b.0) {
                *x += *y;
            }
            for (fa, fb) in a.1.iter_mut().zip(&b.1) {
                for (x, y) in fa.iter_mut().zip(fb) {
                    *x += *y;
                }
            }
            a.2 += b.2;
            a
        })
}

/// W16: one looked column with its family's fold constant and inverse table
pub(super) struct TaggedColumn<'a> {
    pub(super) vals: &'a [i64],
    pub(super) g: Fp2,
    pub(super) tbl: &'a [Option<Fp2>],
}

/// W16: one helper column to write, at `H`'s (real, imaginary) offsets
pub(super) struct HelperJobW16<'a> {
    pub(super) off: (usize, usize),
    pub(super) a: TaggedColumn<'a>,
    pub(super) b: Option<TaggedColumn<'a>>,
}

/// W16: a looked column with its tag's fold constant and inverse table (the
/// byte table's, or its range family's from `tabs`: `(width, g, inverses)`)
fn tagged_column<'c>(vals: &'c [i64], tag: LkTag, g_u8: Fp2, u8_inv: &'c [Option<Fp2>], tabs: &'c [(u32, Fp2, Vec<Option<Fp2>>)]) -> Result<TaggedColumn<'c>, String> {
    match tag {
        LkTag::U8 => Ok(TaggedColumn { vals, g: g_u8, tbl: u8_inv }),
        LkTag::Range(w) => {
            let t = tabs.iter().find(|t| t.0 == w).ok_or("W16: a lookup width outside the shape's range families")?;
            Ok(TaggedColumn { vals, g: t.1, tbl: &t.2 })
        }
    }
}

/// `1 / (alpha - (v + g))`: the table entry for a value inside the table, the
/// arithmetic otherwise (the same refusal as [`helper_one`])
fn helper_one_any(v: i64, alpha: Fp2, g: Fp2, tbl: &[Option<Fp2>]) -> Result<Fp2, String> {
    match usize::try_from(v) {
        Ok(k) if k < tbl.len() => tbl[k].ok_or_else(|| ZERO_DENOMINATOR.to_string()),
        _ => {
            let d = alpha.sub(Fp2::from_i64(v).add(g));
            if d.is_zero() {
                Err(ZERO_DENOMINATOR.to_string())
            } else {
                Ok(d.inv())
            }
        }
    }
}

/// **W16: every helper column in ONE parallel region** ([`write_helpers_u8`]'s
/// carving, with each looked column's own family). The layout builds only
/// well-formed, disjoint jobs; anything else is refused rather than written.
pub(super) fn write_helpers_w16(h: &mut [Fp], jobs: &[HelperJobW16<'_>], alpha: Fp2) -> Result<(), String> {
    let mut ranges: Vec<(usize, usize, usize, bool)> = Vec::with_capacity(2 * jobs.len());
    for (i, j) in jobs.iter().enumerate() {
        let len = j.a.vals.len();
        if j.b.as_ref().is_some_and(|b| b.vals.len() != len) || (j.off.0 + len > j.off.1 && j.off.1 + len > j.off.0) {
            return Err("private block: a W16 helper job is malformed".into());
        }
        if len > 0 {
            ranges.push((j.off.0, len, i, false));
            ranges.push((j.off.1, len, i, true));
        }
    }
    ranges.sort_unstable();
    if !(ranges.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0) && ranges.last().is_none_or(|r| r.0 + r.1 <= h.len())) {
        return Err("private block: W16 helper columns overlap or leave H".into());
    }
    let mut parts: Vec<[Option<&mut [Fp]>; 2]> = (0..jobs.len()).map(|_| [None, None]).collect();
    let mut rest: &mut [Fp] = h;
    let mut at = 0usize;
    for &(start, len, i, im) in &ranges {
        let tail = std::mem::take(&mut rest).split_at_mut(start - at).1;
        let (mine, tail) = tail.split_at_mut(len);
        parts[i][im as usize] = Some(mine);
        rest = tail;
        at = start + len;
    }
    type Item<'s, 'c> = (&'s mut [Fp], &'s mut [Fp], usize, &'c HelperJobW16<'c>);
    let mut items: Vec<Item<'_, '_>> = Vec::new();
    for (j, [re, im]) in jobs.iter().zip(parts.iter_mut()) {
        let (Some(re), Some(im)) = (re.take(), im.take()) else { continue };
        for (c, (r, m)) in re.chunks_mut(HELPER_CHUNK).zip(im.chunks_mut(HELPER_CHUNK)).enumerate() {
            items.push((r, m, c * HELPER_CHUNK, j));
        }
    }
    let fill = |(r, m, s, j): Item<'_, '_>| -> bool {
        for i in 0..r.len() {
            let Ok(mut v) = helper_one_any(j.a.vals[s + i], alpha, j.a.g, j.a.tbl) else { return false };
            if let Some(b) = &j.b {
                let Ok(y) = helper_one_any(b.vals[s + i], alpha, b.g, b.tbl) else { return false };
                v = v.add(y);
            }
            r[i] = v.c0;
            m[i] = v.c1;
        }
        true
    };
    use rayon::prelude::*;
    if items.into_par_iter().map(fill).reduce(|| true, |x, y| x && y) {
        Ok(())
    } else {
        Err(ZERO_DENOMINATOR.to_string())
    }
}

/// the activation lookup's index column `g8 + 128` over the `Dom::F` cube
pub(super) fn act_indices(lay: &Layout, wit: &Witness) -> Vec<i64> {
    wit.planes[lay.ids().at(A_G8)].iter().map(|g| g + 128).collect()
}

/// max - masked score per `(h, t, j)`, over `Dom::S`'s cube
/// `(h * t_pad + t) * t_pad + j` (`witness.rs:193`)
pub(super) fn exp_deltas(lay: &Layout, wit: &Witness) -> Vec<i64> {
    let (sh, ids) = (lay.shape(), lay.ids());
    let (tp, s8, mx) = (sh.t_pad, ids.at(A_S8), ids.at(A_MX));
    (0..sh.h_pad * tp * tp)
        .map(|x| {
            let (ht, j) = (x / tp, x % tp);
            let masked = if j <= ht % tp { wit.planes[s8][x] } else { MASK_SCORE };
            wit.planes[mx][ht].wrapping_sub(masked)
        })
        .collect()
}

pub(super) fn inverses(mut den: Vec<Fp2>) -> Result<Vec<Fp2>, String> {
    // [ZK60-METAL M4h] a long column is inverted in rayon chunks, one batch
    // inversion (and one field inversion) per chunk. An inverse is the unique
    // field element, so every word is the same; a zero anywhere refuses with
    // the same string (each chunk checks before it inverts, and a refused
    // vector is dropped). The exp and activation helpers alone are 2.6 M
    // extension elements at the T128 rungs, inverted on one thread before.
    if den.len() >= 2 * INV_CHUNK {
        use rayon::prelude::*;
        den.par_chunks_mut(INV_CHUNK).try_for_each(batch_inverse2_checked).map_err(|_| ZERO_DENOMINATOR.to_string())?;
        return Ok(den);
    }
    batch_inverse2_checked(&mut den).map_err(|_| "zero LogUp denominator; discard attempt".to_string())?;
    Ok(den)
}

/// [M4h] the chunk of [`inverses`]' parallel form, and the column length from
/// which [`write_h`] writes in parallel
pub(super) const INV_CHUNK: usize = 1 << 14;
pub(super) const WRITE_H_PAR_MIN: usize = 1 << 16;

/// [M4i] the word count from which [`write_planes`] runs in parallel
pub(super) const PLANES_PAR_MIN: usize = 1 << 16;

/// **[ZK60-METAL M4i]** `A`'s witness planes into their rows: `dst[off + i] =
/// Fp::from_i64(plane[i])` for every `(off, plane)` job. When every range is in
/// bounds and the ranges are pairwise disjoint (the layout's planes always are),
/// the ranges are carved in address order and written in one rayon region of
/// fixed chunks; the words and their places are the loop's. Anything else runs
/// the jobs in order exactly as the loop did (a later job overwrites an earlier
/// one where they overlap; an out-of-range write panics where it did).
pub(super) fn write_planes(dst: &mut [Fp], jobs: &[(usize, &[i64])]) {
    let total: usize = jobs.iter().map(|j| j.1.len()).sum();
    let mut order: Vec<usize> = (0..jobs.len()).collect();
    order.sort_by_key(|&k| jobs[k].0);
    let in_bounds = jobs.iter().all(|(o, p)| o.checked_add(p.len()).is_some_and(|e| e <= dst.len()));
    let disjoint = in_bounds && order.windows(2).all(|w| jobs[w[0]].0 + jobs[w[0]].1.len() <= jobs[w[1]].0);
    if total < PLANES_PAR_MIN || !in_bounds || !disjoint {
        for (off, plane) in jobs {
            for (i, v) in plane.iter().enumerate() {
                dst[off + i] = Fp::from_i64(*v);
            }
        }
        return;
    }
    use rayon::prelude::*;
    let mut items: Vec<(&mut [Fp], &[i64])> = Vec::with_capacity(total / HELPER_CHUNK + jobs.len());
    let (mut rest, mut base) = (dst, 0usize);
    for &k in &order {
        let (off, plane) = jobs[k];
        let (_, tail) = std::mem::take(&mut rest).split_at_mut(off - base);
        let (mine, after) = tail.split_at_mut(plane.len());
        items.extend(mine.chunks_mut(HELPER_CHUNK).zip(plane.chunks(HELPER_CHUNK)));
        rest = after;
        base = off + plane.len();
    }
    items.into_par_iter().for_each(|(d, p)| {
        for (x, v) in d.iter_mut().zip(p.iter()) {
            *x = Fp::from_i64(*v);
        }
    });
}

/// The one refusal string every LogUp denominator shares. It was written out
/// twice before stage 28 and is written out once now, so the table path below
/// cannot drift from [`inverses`].
const ZERO_DENOMINATOR: &str = "zero LogUp denominator; discard attempt";

/// the largest dictionary quotient `P` this check admits: every builder refuses `P > 2^F_P`
/// (`witness.rs`'s and `witness_accuracy.rs`'s "dictionary quotient/remainder"), and
/// `F_P = f_p = 9` in every profile today, so `P <= 512`
pub(crate) const DD_P_MAX: u64 = 1 << 16;

/// the largest softmax row total `Sum` a dictionary tuple can carry: `t_pad` entries of the
/// public exp table at most (saturating)
pub(crate) fn dd_sum_bound(t_pad: usize, exp: &[i64]) -> u64 {
    let top = exp.iter().copied().max().unwrap_or(0).max(0) as u64;
    (t_pad as u64).saturating_mul(top)
}

/// **D66(3) (L4 finding 2): the dictionary's LogUp refusal, made challenge-only.**
///
/// A dictionary tuple is `g_dd + Sum + β·e + β²·P`, with `e` from the public column
/// and `Sum`, `P` private non-negative integers. Refusing only when `α` hits a tuple
/// actually used made the refusal a function of the hidden data, about `2^-111` per
/// block (`formal/ZK60Formal/HidingRefusal.lean`, `logup_attempt_prob_le`).
///
/// This refuses whenever `α` equals ANY tuple with `e` in `ecol`, `Sum <= s_max` and
/// `P <= p_max`. Write `c = α − g_dd − β·e = Sum + β²·P`. Since `Sum` and `P` are base
/// field values and `β² = b0 + b1·u`, this is `c1 = P·b1` and `c0 = Sum + P·b0`: at
/// most one `(Sum, P)` per `e`, read off directly, so the check costs a few
/// multiplications per column entry.
///
/// The rule is a function of `(α, β, γ)` and public data alone (class (C)), so a
/// simulator applies it identically. It refuses whenever the old rule did, so once it
/// passes no dictionary denominator is zero. With these bounds (`P <= 2^16`, `Sum` about
/// 2^24 at T128) it refuses with probability about `cap·2^-88` per attempt, and an
/// attempt that refuses is redrawn.
pub(crate) fn dd_challenge_refusal(alpha: Fp2, beta: Fp2, g_dd: Fp2, ecol: &[i64], s_max: u64, p_max: u64) -> Result<(), String> {
    let b2 = beta.mul(beta);
    if b2.c1.is_zero() {
        // then many (Sum, P) could match: refuse; a challenge-only event of probability ~1/p
        return Err(ZERO_DENOMINATOR.to_string());
    }
    let inv_b1 = b2.c1.inv();
    for &e in ecol {
        let c = alpha.sub(g_dd).sub(beta.mul(Fp2::from_i64(e)));
        let p = c.c1.mul(inv_b1);
        if Fp::new(p.0).0 > p_max {
            continue;
        }
        let s = c.c0.sub(p.mul(b2.c0));
        if Fp::new(s.0).0 <= s_max {
            return Err(ZERO_DENOMINATOR.to_string());
        }
    }
    Ok(())
}

/// **STAGE 28 (performance, no byte moves).** The `U8_LEN` denominators
/// `alpha - (v + g_u8)` of the BYTE TABLE, inverted once per proof.
///
/// Every value a looked column carries is looked up in the same 256-entry
/// byte table, so at most 256 distinct denominators exist over the whole of
/// `H`'s helper half — at the 125M shape 98,598,912 entries share them. Entry
/// `v` is `None` exactly when its denominator is zero, which at most one `v`
/// can be (`v -> Fp2::from_i64(v) + g_u8` is injective on `0..U8_LEN`).
///
/// The batch inversion is over the NONZERO denominators alone, so this
/// function never refuses: whether a zero denominator refuses THIS attempt is
/// decided by [`helper_inverses_u8`], value by value, exactly as the
/// element-wise batch inversion decided it before.
pub(super) fn u8_denominator_inverses(alpha: Fp2, g_u8: Fp2) -> Vec<Option<Fp2>> {
    let den: Vec<Fp2> = (0..U8_LEN).map(|v| alpha.sub(Fp2::from_i64(v as i64).add(g_u8))).collect();
    let mut nonzero: Vec<Fp2> = den.iter().copied().filter(|d| !d.is_zero()).collect();
    crate::field::batch_inverse2(&mut nonzero);
    let mut k = 0usize;
    den.iter()
        .map(|d| {
            if d.is_zero() {
                None
            } else {
                k += 1;
                Some(nonzero[k - 1])
            }
        })
        .collect()
}

/// **STAGE 28.** One looked column's LogUp helper values,
/// `1 / (alpha - (v + g_u8))` entry by entry.
///
/// **What it must not change, and does not.** The old line built the whole
/// column of denominators and handed it to `batch_inverse2_checked`, which
/// refuses iff SOME ENTRY OF THAT COLUMN is zero — that is, iff a zero
/// denominator sits at a value the witness ACTUALLY CARRIES. This keeps that
/// rule exactly: a byte value whose table entry is `None` refuses here, and a
/// value the column does not carry cannot. (Whether a zero denominator at an
/// ABSENT table value refuses anyway, later, through the three table helpers,
/// is finding S28-F1 — it does, and this function is deliberately not the
/// place where that changes.)
///
/// A value outside `0..U8_LEN` is only ever a dishonest or tampered witness
/// (the soundness tests build them). It takes the old arithmetic, one
/// inversion at a time: the field inverse is unique and every representation
/// is canonical, so the word written is the batch inversion's word.
///
/// The parallel form is the crate's (`rayon`, as `pcs.rs` and `zk.rs` use it)
/// and is INDEXED, so the output vector is the same whatever the thread count
/// is; no randomness is drawn here, so no draw order can move.
#[cfg_attr(not(test), allow(dead_code))] // the reference form; production writes through `write_helper_u8`
pub(super) fn helper_inverses_u8(col: &[i64], alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>]) -> Result<Vec<Fp2>, String> {
    helper_inverses_u8_at(col, alpha, g_u8, tbl, HELPER_PAR_MIN)
}

/// **STAGE 29 (finding S28-R1).** The column length above which a helper
/// column is built in parallel, as stage 28 chose it: a constant of the
/// PRODUCTION calls and an ARGUMENT of the two `_at` forms below. Small
/// columns stay on one thread, where a rayon region costs more than the work
/// (the house style of `sumcheck::prove`'s own `small` branch).
pub(super) const HELPER_PAR_MIN: usize = 1 << 14;

/// one word of a helper column: the table entry when the value is a byte, the
/// old arithmetic otherwise. Written once and called by both forms, which is
/// why the single and the paired helper cannot drift apart.
fn helper_one(v: i64, alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>]) -> Result<Fp2, String> {
    match usize::try_from(v) {
        Ok(k) if k < U8_LEN => tbl[k].ok_or_else(|| ZERO_DENOMINATOR.to_string()),
        _ => {
            let d = alpha.sub(Fp2::from_i64(v).add(g_u8));
            if d.is_zero() {
                Err(ZERO_DENOMINATOR.to_string())
            } else {
                Ok(d.inv())
            }
        }
    }
}

/// **STAGE 29.** [`helper_inverses_u8`] with the threshold as an argument, so
/// a test can drive BOTH branches on the same column. The production wrapper
/// passes [`HELPER_PAR_MIN`], so the production call path is the one stage 28
/// measured.
pub(super) fn helper_inverses_u8_at(col: &[i64], alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>], par_min: usize) -> Result<Vec<Fp2>, String> {
    let one = |v: &i64| helper_one(*v, alpha, g_u8, tbl);
    if col.len() < par_min {
        return col.iter().map(one).collect();
    }
    use rayon::prelude::*;
    col.par_iter().map(one).collect()
}

/// **STAGE 28.** The helper column of a PAIR of looked columns:
/// `1/(alpha - (a + g_u8)) + 1/(alpha - (b + g_u8))`, in one indexed pass.
///
/// It is exactly what the two separate columns plus the element-wise `add`
/// produced — the inverses are the same words and the sum of two field
/// elements does not depend on where they were stored. The refusal is
/// [`helper_inverses_u8`]'s, unchanged: the first column is asked before the
/// second at every index, and both must answer.
#[cfg_attr(not(test), allow(dead_code))] // the reference form; production writes through `write_helper_u8`
pub(super) fn helper_pair_inverses_u8(a: &[i64], b: &[i64], alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>]) -> Result<Vec<Fp2>, String> {
    helper_pair_inverses_u8_at(a, b, alpha, g_u8, tbl, HELPER_PAR_MIN)
}

/// **STAGE 29.** The paired form with the threshold as an argument; the
/// production wrapper passes [`HELPER_PAR_MIN`].
pub(super) fn helper_pair_inverses_u8_at(a: &[i64], b: &[i64], alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>], par_min: usize) -> Result<Vec<Fp2>, String> {
    if a.len() != b.len() {
        return Err("private block: paired lookup columns of different lengths".into());
    }
    let pair = |(x, y): (&i64, &i64)| -> Result<Fp2, String> { Ok(helper_one(*x, alpha, g_u8, tbl)?.add(helper_one(*y, alpha, g_u8, tbl)?)) };
    if a.len() < par_min {
        return a.iter().zip(b.iter()).map(pair).collect();
    }
    use rayon::prelude::*;
    a.par_iter().zip(b.par_iter()).map(pair).collect()
}

// **FINDING F-4 OF THE INDEPENDENT REVIEW: THE ONE TEST-ONLY PROVER HOOK.**
//
// `Dom::Tab`'s pad-zero term is the single arm of ruling P-1 that NO witness
// edit can reach, because its six planes — three histograms and three table
// helpers — are DERIVED here from the witness rather than carried by it. It
// is also the arm the P-3 lift's safety rests on. The hook moves ONE count
// of one histogram from a true table row to the PADDED COPY of that same row
// (the lift builds padded entry `i` from `i % 256`, so the two rows carry the
// same value), and writes the table helper that position now needs. Every
// other relation of `SC_TAB` and the whole value-0 LogUp identity still hold
// — same total multiplicity, same value, consistent helper — so the pad-zero
// term is the ONLY thing left that can catch it. It closes the
// moved-multiplicity family at the same time.
//
// It is `#[cfg(test)]` throughout: the state, the setter and both injection
// points vanish from a release build, and no public API of this crate names
// them. `(which histogram 0/1/2, true row < 256, padded position >= 256)`.
// W16 review F3 (c) extends `which`: `3 + j` is range sub-plane `j` (in
// `AccuracyIds::range_planes` order) of a NARROW family, the true row below
// its support `2^w` and the padded position a copy `>= 2^w` of that row.
#[cfg(test)]
thread_local! {
    static MOVED_MULTIPLICITY: std::cell::Cell<Option<(usize, usize, usize)>> = const { std::cell::Cell::new(None) };
}

/// set or clear the hook above; a test MUST clear it before it returns
#[cfg(test)]
pub(crate) fn set_moved_multiplicity(v: Option<(usize, usize, usize)>) {
    MOVED_MULTIPLICITY.with(|c| c.set(v));
}

#[cfg(test)]
fn moved_multiplicity() -> Option<(usize, usize, usize)> {
    MOVED_MULTIPLICITY.with(|c| c.get())
}

// W16 review F3 (a), TEST BUILDS ONLY: a cheating prover that files each
// width-`from` query MISSING its own table in the histogram of the width-`to`
// range family, whose table holds the value. The query keeps its own tag and
// the count sits under the other family's, so with every relation true the
// tag fold `gamma tag(w)` is the only term left that can tell the two apart.
// `(from, to)`; read on the proving thread, never inside a rayon region.
#[cfg(test)]
thread_local! {
    static MISFILED_RANGE: std::cell::Cell<Option<(u32, u32)>> = const { std::cell::Cell::new(None) };
}

/// set or clear the hook above; a test MUST clear it before it returns
#[cfg(test)]
pub(crate) fn set_misfiled_range(v: Option<(u32, u32)>) {
    MISFILED_RANGE.with(|c| c.set(v));
}

/// the range histograms with the hook above applied (returned unchanged
/// while it is clear)
#[cfg(test)]
fn misfile_range_misses(lay: &Layout, looked: &[(Dom, Vec<Vec<i64>>)], mut m_rng: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    let Some((from, to)) = MISFILED_RANGE.with(|c| c.get()) else { return m_rng };
    let widths: Vec<u32> = lay.shape().range_families().iter().map(|f| f.width).collect();
    let t = widths.iter().position(|w| *w == to).expect("the hook files into one of the shape's range families");
    for (dom, cols) in looked {
        for (c, l) in cols.iter().zip(lay.lookups(*dom)) {
            if matches!(l.tag, LkTag::Range(w) if w == from) {
                for v in c.iter().filter(|v| !(0..1i64 << from).contains(*v) && (0..1i64 << to).contains(*v)) {
                    m_rng[t][*v as usize] += 1;
                }
            }
        }
    }
    m_rng
}

/// [ZK60-METAL M4c] one LogUp helper column written straight into `h`: word `i`
/// is `helper_one(a[i]) (+ helper_one(b[i]))`, its real part at `off.0 + i` and
/// its imaginary part at `off.1 + i` — exactly what `write_h` of
/// `helper_pair_inverses_u8` / `helper_inverses_u8` stores. Parallel above
/// [`HELPER_PAR_MIN`] like those two; a zero denominator is the same refusal.
pub(super) fn write_helper_u8(h: &mut [Fp], off: (usize, usize), a: &[i64], b: Option<&[i64]>, alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>]) -> Result<(), String> {
    let len = a.len();
    if b.is_some_and(|b| b.len() != len) {
        return Err("private block: paired lookup columns of different lengths".into());
    }
    if off.0 + len > off.1 && off.1 + len > off.0 {
        return Err("private block: a helper's real and imaginary rows overlap".into());
    }
    let (re, im): (&mut [Fp], &mut [Fp]) = if off.0 < off.1 {
        let (lo, hi) = h.split_at_mut(off.1);
        (&mut lo[off.0..off.0 + len], &mut hi[..len])
    } else {
        let (lo, hi) = h.split_at_mut(off.0);
        (&mut hi[..len], &mut lo[off.1..off.1 + len])
    };
    let word = |i: usize| -> Result<Fp2, String> {
        let x = helper_one(a[i], alpha, g_u8, tbl)?;
        match b {
            Some(b) => Ok(x.add(helper_one(b[i], alpha, g_u8, tbl)?)),
            None => Ok(x),
        }
    };
    if len < HELPER_PAR_MIN {
        for (i, (r, m)) in re.iter_mut().zip(im.iter_mut()).enumerate() {
            let v = word(i)?;
            *r = v.c0;
            *m = v.c1;
        }
        return Ok(());
    }
    use rayon::prelude::*;
    re.par_iter_mut().zip(im.par_iter_mut()).enumerate().try_for_each(|(i, (r, m))| {
        let v = word(i)?;
        *r = v.c0;
        *m = v.c1;
        Ok(())
    })
}

/// [ZK60-METAL M4d] one LogUp helper column to write: `H`'s (real, imaginary)
/// offsets and its one or two looked columns (see [`write_helper_u8`])
pub(super) struct HelperJob<'a> {
    pub(super) off: (usize, usize),
    pub(super) a: &'a [i64],
    pub(super) b: Option<&'a [i64]>,
}

/// [ZK60-METAL M4d] words per task of [`write_helpers_u8`]
const HELPER_CHUNK: usize = 1 << 14;

/// [ZK60-METAL M4d] Every job's [`write_helper_u8`] in ONE parallel region:
/// the same words in the same places and the same result. On this Mac a rayon
/// region costs about half a millisecond to start, and the Shieldstral block's
/// 47 helper columns of 2^14..2^21 words each paid it once per column (and a
/// per-word `try_for_each`), 0.13 s in all; chunks of all of them in one region
/// take a few milliseconds.
///
/// **The same result.** The fast path runs only when every job is well formed
/// (paired columns of equal length, real and imaginary rows apart) and all the
/// target ranges are disjoint and inside `h`, so each word has one writer; the
/// only error left is a zero denominator, which the job-by-job loop also
/// returns (as the same string) exactly when some job meets one. Anything else
/// takes that loop itself, so its refusal and its order are unchanged.
pub(super) fn write_helpers_u8(h: &mut [Fp], jobs: &[HelperJob<'_>], alpha: Fp2, g_u8: Fp2, tbl: &[Option<Fp2>]) -> Result<(), String> {
    let well_formed = jobs.iter().all(|j| {
        let len = j.a.len();
        j.b.is_none_or(|b| b.len() == len) && !(j.off.0 + len > j.off.1 && j.off.1 + len > j.off.0)
    });
    // (start, length, job, imaginary?) of every nonempty target range
    let mut ranges: Vec<(usize, usize, usize, bool)> = Vec::with_capacity(2 * jobs.len());
    for (i, j) in jobs.iter().enumerate() {
        if !j.a.is_empty() {
            ranges.push((j.off.0, j.a.len(), i, false));
            ranges.push((j.off.1, j.a.len(), i, true));
        }
    }
    ranges.sort_unstable();
    let disjoint = ranges.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0) && ranges.last().is_none_or(|r| r.0 + r.1 <= h.len());
    if !(well_formed && disjoint) {
        for j in jobs {
            write_helper_u8(h, j.off, j.a, j.b, alpha, g_u8, tbl)?;
        }
        return Ok(());
    }
    // carve the disjoint ranges out of `h`, in address order
    let mut parts: Vec<[Option<&mut [Fp]>; 2]> = (0..jobs.len()).map(|_| [None, None]).collect();
    let mut rest: &mut [Fp] = h;
    let mut at = 0usize;
    for &(start, len, i, im) in &ranges {
        let tail = std::mem::take(&mut rest).split_at_mut(start - at).1;
        let (mine, tail) = tail.split_at_mut(len);
        parts[i][im as usize] = Some(mine);
        rest = tail;
        at = start + len;
    }
    type Item<'s> = (&'s mut [Fp], &'s mut [Fp], &'s [i64], Option<&'s [i64]>);
    let mut items: Vec<Item<'_>> = Vec::new();
    let mut words = 0usize;
    for (j, [re, im]) in jobs.iter().zip(parts.iter_mut()) {
        let (Some(re), Some(im)) = (re.take(), im.take()) else { continue };
        words += re.len();
        for (c, (r, m)) in re.chunks_mut(HELPER_CHUNK).zip(im.chunks_mut(HELPER_CHUNK)).enumerate() {
            let (s, e) = (c * HELPER_CHUNK, c * HELPER_CHUNK + r.len());
            items.push((r, m, &j.a[s..e], j.b.map(|b| &b[s..e])));
        }
    }
    // one chunk; false at a zero denominator
    let fill = |(r, m, a, b): Item<'_>| -> bool {
        match b {
            Some(b) => {
                for i in 0..r.len() {
                    let (Ok(x), Ok(y)) = (helper_one(a[i], alpha, g_u8, tbl), helper_one(b[i], alpha, g_u8, tbl)) else { return false };
                    let v = x.add(y);
                    r[i] = v.c0;
                    m[i] = v.c1;
                }
            }
            None => {
                for i in 0..r.len() {
                    let Ok(v) = helper_one(a[i], alpha, g_u8, tbl) else { return false };
                    r[i] = v.c0;
                    m[i] = v.c1;
                }
            }
        }
        true
    };
    let ok = if words < HELPER_PAR_MIN {
        items.into_iter().map(fill).fold(true, |x, y| x && y)
    } else {
        use rayon::prelude::*;
        items.into_par_iter().map(fill).reduce(|| true, |x, y| x && y)
    };
    if ok {
        Ok(())
    } else {
        Err(ZERO_DENOMINATOR.to_string())
    }
}

pub(super) fn write_h(h: &mut [Fp], off: (usize, usize), col: &[Fp2]) {
    // [M4h] a long column in parallel when its re and im ranges are disjoint
    // and in bounds (they always are); the same words in the same places.
    // Anything else takes the loop below, which panics where it did.
    let n = col.len();
    if n >= WRITE_H_PAR_MIN {
        let (lo, hi) = (off.0.min(off.1), off.0.max(off.1));
        if lo + n <= hi && hi + n <= h.len() {
            use rayon::prelude::*;
            let (head, tail) = h.split_at_mut(hi);
            let (first, second) = (&mut head[lo..lo + n], &mut tail[..n]);
            let (re, im) = if off.0 <= off.1 { (first, second) } else { (second, first) };
            re.par_chunks_mut(HELPER_CHUNK).zip(im.par_chunks_mut(HELPER_CHUNK)).zip(col.par_chunks(HELPER_CHUNK)).for_each(|((r, i), c)| {
                for ((r, i), v) in r.iter_mut().zip(i.iter_mut()).zip(c.iter()) {
                    *r = v.c0;
                    *i = v.c1;
                }
            });
            return;
        }
    }
    for (i, v) in col.iter().enumerate() {
        h[off.0 + i] = v.c0;
        h[off.1 + i] = v.c1;
    }
}

// ---------------------------------------------------------------- [A17] the forks' host work
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A17;
// `results/zk60_effplan_20261105/a17/README.md`.) Byte-preserving: each form
// writes the words the code before it wrote, in the same places, and refuses
// where it refused. Each sits behind a switch that restores that code:
// * `HL_A17_LOOKED` ([`LookedCol`]): at a W16 profile, a one-term lookup's
//   looked column is read straight from its witness plane instead of being
//   copied out first;
// * `HL_A17_CHECKED` ([`CheckedPublic`]): in the D55 fork run, the preflight's
//   record that THIS block object passed its public checks at THIS shape
//   stands in for the fork's own re-check.
// Each variable: `0` the code before A17, `1` the A17 form, unset the default.
// No branch below reads a hidden value: what is borrowed or checked is decided
// by the layout, the shape and the block's address. (A third form, each fork
// worker keeping its `A` and `H` from block to block, was measured and lost:
// the results' README, section 4.)

/// [A17] a process-wide switch: `0` unread, `1` off, `2` on
fn a17_switch(cell: &std::sync::atomic::AtomicU8, var: &str, default_on: bool) -> bool {
    use std::sync::atomic::Ordering::Relaxed;
    match cell.load(Relaxed) {
        0 => {
            let on = match std::env::var(var).as_deref() {
                Ok("0") => false,
                Ok("1") => true,
                _ => default_on,
            };
            cell.store(if on { 2 } else { 1 }, Relaxed);
            on
        }
        m => m == 2,
    }
}

static A17_LOOKED: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
static A17_CHECKED: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// [A17] the defaults of the two forms when their variable is unset
const A17_LOOKED_DEFAULT: bool = true;
const A17_CHECKED_DEFAULT: bool = true;

/// [A17] `HL_A17_LOOKED`: one-term looked columns read from their planes (W16)
fn looked_cols_on() -> bool {
    a17_switch(&A17_LOOKED, "HL_A17_LOOKED", A17_LOOKED_DEFAULT)
}

/// [A17] `HL_A17_CHECKED`: the fork run's preflight record stands in for the fork's re-check
fn checked_record_on() -> bool {
    a17_switch(&A17_CHECKED, "HL_A17_CHECKED", A17_CHECKED_DEFAULT)
}

/// TEST ONLY ([A17] A/B and byte tests): `(looked, checked)`, each on, off or
/// (`None`) as the environment says. Process-wide; changes no byte.
#[cfg(test)]
pub(crate) fn set_a17_for_test(looked: Option<bool>, checked: Option<bool>) {
    use std::sync::atomic::Ordering::Relaxed;
    let v = |o: Option<bool>| match o {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    A17_LOOKED.store(v(looked), Relaxed);
    A17_CHECKED.store(v(checked), Relaxed);
}

/// **[A17] One looked column, as the histograms and the helpers read it.** A
/// ONE-TERM lookup `cst + c * plane[x]` (every W16 lookup but `word24`'s low
/// limb) is read straight from its witness plane; any other is the column
/// [`lookup_values_at`] builds. Word `x` of a `Term` is
/// `cst.wrapping_add(c.wrapping_mul(plane[x]))`, which is that function's fold
/// over its one term, so every word is the built column's.
#[derive(Clone, Copy)]
pub(super) enum LookedCol<'a> {
    Words(&'a [i64]),
    Term { plane: &'a [i64], c: i64, cst: i64 },
}

impl LookedCol<'_> {
    pub(super) fn len(&self) -> usize {
        match self {
            LookedCol::Words(w) => w.len(),
            LookedCol::Term { plane, .. } => plane.len(),
        }
    }

    /// words `[s, s + out.len())` into `out`
    #[inline]
    pub(super) fn fill(&self, s: usize, out: &mut [i64]) {
        let e = s + out.len();
        match *self {
            LookedCol::Words(w) => out.copy_from_slice(&w[s..e]),
            LookedCol::Term { plane, c: 1, cst } => out.iter_mut().zip(&plane[s..e]).for_each(|(o, v)| *o = cst.wrapping_add(*v)),
            LookedCol::Term { plane, c, cst } => out.iter_mut().zip(&plane[s..e]).for_each(|(o, v)| *o = cst.wrapping_add(c.wrapping_mul(*v))),
        }
    }

    /// the whole column, built (test builds: the cheating hooks' form)
    #[cfg(test)]
    pub(super) fn to_vec(&self) -> Vec<i64> {
        let mut v = vec![0i64; self.len()];
        self.fill(0, &mut v);
        v
    }
}

/// [A17] the words of one sub-block a reader holds at once (an L1-resident buffer)
const LOOKED_BLOCK: usize = 1 << 10;

/// [A17] the columns of a domain that are NOT one term, built as
/// [`lookup_values_at`] builds them (in parallel over the column's words above
/// [`LOOKUP_PAR_MIN`]: an indexed map, so the same vector), in lookup order;
/// `None` for a one-term column
pub(super) fn looked_built(lay: &Layout, wit: &Witness, dom: Dom) -> Vec<Option<Vec<i64>>> {
    let len = lay.shape().size(dom);
    lay.lookups(dom)
        .iter()
        .map(|l| {
            if l.terms.len() == 1 {
                return None;
            }
            let word = |x: usize| l.terms.iter().fold(l.cst, |a, (p, c)| a.wrapping_add(c.wrapping_mul(wit.planes[*p][x])));
            if len >= LOOKUP_PAR_MIN {
                use rayon::prelude::*;
                Some((0..len).into_par_iter().map(word).collect())
            } else {
                Some((0..len).map(word).collect())
            }
        })
        .collect()
}

/// [A17] a domain's looked columns: each one-term lookup borrowed from its
/// witness plane over the domain's padded extent (what [`lookup_values_at`]
/// reads), each other one from `built` ([`looked_built`] of the same domain)
pub(super) fn looked_cols<'a>(lay: &Layout, wit: &'a Witness, dom: Dom, built: &'a [Option<Vec<i64>>]) -> Vec<LookedCol<'a>> {
    let len = lay.shape().size(dom);
    lay.lookups(dom)
        .iter()
        .zip(built)
        .map(|(l, b)| match (b, l.terms.as_slice()) {
            (Some(v), _) => LookedCol::Words(v),
            (None, [(p, c)]) => LookedCol::Term { plane: &wit.planes[*p][..len], c: *c, cst: l.cst },
            (None, _) => unreachable!("looked_built builds every column that is not one term"),
        })
        .collect()
}

trait W16BinWord: Copy + Send + Sync {
    const ZERO: Self;
    fn inc(&mut self);
    fn to_u64(self) -> u64;
}

impl W16BinWord for u32 {
    const ZERO: Self = 0;
    #[inline(always)]
    fn inc(&mut self) {
        *self += 1;
    }
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self as u64
    }
}

impl W16BinWord for u64 {
    const ZERO: Self = 0;
    #[inline(always)]
    fn inc(&mut self) {
        *self += 1;
    }
    #[inline(always)]
    fn to_u64(self) -> u64 {
        self
    }
}

struct W16LocalHist<'a, T: W16BinWord> {
    bins: Vec<T>,
    missed: usize,
    pool: &'a std::sync::Mutex<Vec<(Vec<T>, usize)>>,
}

impl<T: W16BinWord> Drop for W16LocalHist<'_, T> {
    fn drop(&mut self) {
        let bins = std::mem::take(&mut self.bins);
        if !bins.is_empty() {
            if let Ok(mut p) = self.pool.lock() {
                p.push((bins, self.missed));
            }
        }
    }
}

#[inline(always)]
fn w16_bin_chunk<T: W16BinWord, const IS_U8: bool>(col: LookedCol<'_>, s: usize, e: usize, slice: &mut [T], missed: &mut usize) {
    let lim = slice.len() as u64;
    let mut miss = 0usize;
    macro_rules! step {
        ($v:expr) => {{
            let u = ($v) as u64;
            if u < lim {
                slice[u as usize].inc();
            } else {
                if IS_U8 {
                    slice[0].inc();
                }
                miss += 1;
            }
        }};
    }
    match col {
        LookedCol::Words(w) => {
            for &v in &w[s..e] {
                step!(v);
            }
        }
        LookedCol::Term { plane, c: 1, cst: 0 } => {
            for &v in &plane[s..e] {
                step!(v);
            }
        }
        LookedCol::Term { plane, c: 1, cst } => {
            for &v in &plane[s..e] {
                step!(cst.wrapping_add(v));
            }
        }
        LookedCol::Term { plane, c, cst } => {
            for &v in &plane[s..e] {
                step!(cst.wrapping_add(c.wrapping_mul(v)));
            }
        }
    }
    *missed += miss;
}

fn w16_histograms_cols_flat<T: W16BinWord>(
    chunks: &[(LookedCol<'_>, usize, usize, usize, usize, bool)],
    total_bins: usize,
    widths: &[u32],
    fam_off: &[usize],
) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    use rayon::prelude::*;
    let pool: std::sync::Mutex<Vec<(Vec<T>, usize)>> = std::sync::Mutex::new(Vec::new());
    chunks.par_iter().for_each_init(
        || {
            let (bins, missed) = pool.lock().ok().and_then(|mut p| p.pop()).unwrap_or_else(|| (vec![T::ZERO; total_bins], 0));
            W16LocalHist { bins, missed, pool: &pool }
        },
        |local, &(col, s, e, base_off, bin_len, is_u8)| {
            let slice = &mut local.bins[base_off..base_off + bin_len];
            if is_u8 {
                w16_bin_chunk::<T, true>(col, s, e, slice, &mut local.missed);
            } else {
                w16_bin_chunk::<T, false>(col, s, e, slice, &mut local.missed);
            }
        },
    );
    let mut m_u8 = vec![0u64; U8_LEN];
    let mut m_rng: Vec<Vec<u64>> = widths.iter().map(|w| vec![0u64; 1usize << w]).collect();
    let mut missed = 0usize;
    let locals = pool.into_inner().expect("w16 histogram pool poisoned");
    for (bins, m) in locals {
        missed += m;
        for (dst, &src) in m_u8.iter_mut().zip(&bins[..U8_LEN]) {
            *dst += src.to_u64();
        }
        for ((dst_f, &off), &w) in m_rng.iter_mut().zip(fam_off).zip(widths) {
            let len = 1usize << w;
            for (dst, &src) in dst_f.iter_mut().zip(&bins[off..off + len]) {
                *dst += src.to_u64();
            }
        }
    }
    (m_u8, m_rng, missed)
}

/// **[A17 / Quick C3] [`w16_histograms`] over [`LookedCol`]s**: flat per-worker
/// `u32` bins (falling back to `u64` if `total_words > u32::MAX`) reused across
/// Rayon splits via `for_each_init` + direct `LookedCol` iteration (zero
/// sub-block copy); the bins and miss count are exact integer sums, identical
/// to [`w16_histograms`].
pub(super) fn w16_histograms_cols(lay: &Layout, looked: &[(Dom, Vec<LookedCol<'_>>)]) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    let widths: Vec<u32> = lay.shape().range_families().iter().map(|f| f.width).collect();
    let mut fam_off: Vec<usize> = Vec::with_capacity(widths.len());
    let mut total_bins = U8_LEN;
    for &w in &widths {
        fam_off.push(total_bins);
        total_bins += 1usize << w;
    }
    let mut chunks: Vec<(LookedCol<'_>, usize, usize, usize, usize, bool)> = Vec::new();
    let mut total_words: u64 = 0;
    for (dom, cols) in looked {
        for (c, l) in cols.iter().zip(lay.lookups(*dom)) {
            let (base_off, bin_len, is_u8) = match l.tag {
                LkTag::U8 => (0usize, U8_LEN, true),
                LkTag::Range(w) => {
                    let f = widths.iter().position(|x| *x == w).expect("a W16 lookup's width is one of the shape's range families");
                    (fam_off[f], 1usize << w, false)
                }
            };
            let n = c.len();
            total_words = total_words.saturating_add(n as u64);
            chunks.extend((0..n).step_by(1 << 16).map(|s| (*c, s, (s + (1 << 16)).min(n), base_off, bin_len, is_u8)));
        }
    }
    if total_words <= u32::MAX as u64 {
        w16_histograms_cols_flat::<u32>(&chunks, total_bins, &widths, &fam_off)
    } else {
        w16_histograms_cols_flat::<u64>(&chunks, total_bins, &widths, &fam_off)
    }
}

/// [A17] the cheating prover's misfiled range counts (test builds) over
/// [`LookedCol`]s: the columns built, then [`misfile_range_misses`]
#[cfg(test)]
fn misfile_range_misses_cols(lay: &Layout, looked: &[(Dom, Vec<LookedCol<'_>>)], m_rng: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    if MISFILED_RANGE.with(|c| c.get()).is_none() {
        return m_rng;
    }
    let built: Vec<(Dom, Vec<Vec<i64>>)> = looked.iter().map(|(d, cols)| (*d, cols.iter().map(|c| c.to_vec()).collect())).collect();
    misfile_range_misses(lay, &built, m_rng)
}

/// [A17] [`TaggedColumn`] over a [`LookedCol`]
pub(super) struct TaggedCol<'a> {
    pub(super) col: LookedCol<'a>,
    pub(super) g: Fp2,
    pub(super) tbl: &'a [Option<Fp2>],
}

/// [A17] [`HelperJobW16`] over [`LookedCol`]s
pub(super) struct HelperJobCols<'a> {
    pub(super) off: (usize, usize),
    pub(super) a: TaggedCol<'a>,
    pub(super) b: Option<TaggedCol<'a>>,
}

/// [A17] [`tagged_column`] over a [`LookedCol`]
fn tagged_col<'c>(col: LookedCol<'c>, tag: LkTag, g_u8: Fp2, u8_inv: &'c [Option<Fp2>], tabs: &'c [(u32, Fp2, Vec<Option<Fp2>>)]) -> Result<TaggedCol<'c>, String> {
    match tag {
        LkTag::U8 => Ok(TaggedCol { col, g: g_u8, tbl: u8_inv }),
        LkTag::Range(w) => {
            let t = tabs.iter().find(|t| t.0 == w).ok_or("W16: a lookup width outside the shape's range families")?;
            Ok(TaggedCol { col, g: t.1, tbl: &t.2 })
        }
    }
}

/// **[A17] [`write_helpers_w16`] over [`LookedCol`]s**, with the same checks,
/// the same carving, the same chunks and the same refusal; each chunk reads its
/// looked words a sub-block at a time
pub(super) fn write_helpers_w16_cols(h: &mut [Fp], jobs: &[HelperJobCols<'_>], alpha: Fp2) -> Result<(), String> {
    let mut ranges: Vec<(usize, usize, usize, bool)> = Vec::with_capacity(2 * jobs.len());
    for (i, j) in jobs.iter().enumerate() {
        let len = j.a.col.len();
        if j.b.as_ref().is_some_and(|b| b.col.len() != len) || (j.off.0 + len > j.off.1 && j.off.1 + len > j.off.0) {
            return Err("private block: a W16 helper job is malformed".into());
        }
        if len > 0 {
            ranges.push((j.off.0, len, i, false));
            ranges.push((j.off.1, len, i, true));
        }
    }
    ranges.sort_unstable();
    if !(ranges.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0) && ranges.last().is_none_or(|r| r.0 + r.1 <= h.len())) {
        return Err("private block: W16 helper columns overlap or leave H".into());
    }
    let mut parts: Vec<[Option<&mut [Fp]>; 2]> = (0..jobs.len()).map(|_| [None, None]).collect();
    let mut rest: &mut [Fp] = h;
    let mut at = 0usize;
    for &(start, len, i, im) in &ranges {
        let tail = std::mem::take(&mut rest).split_at_mut(start - at).1;
        let (mine, tail) = tail.split_at_mut(len);
        parts[i][im as usize] = Some(mine);
        rest = tail;
        at = start + len;
    }
    type Item<'s, 'c> = (&'s mut [Fp], &'s mut [Fp], usize, &'c HelperJobCols<'c>);
    let mut items: Vec<Item<'_, '_>> = Vec::new();
    for (j, [re, im]) in jobs.iter().zip(parts.iter_mut()) {
        let (Some(re), Some(im)) = (re.take(), im.take()) else { continue };
        for (c, (r, m)) in re.chunks_mut(HELPER_CHUNK).zip(im.chunks_mut(HELPER_CHUNK)).enumerate() {
            items.push((r, m, c * HELPER_CHUNK, j));
        }
    }
    let fill = |(r, m, s, j): Item<'_, '_>| -> bool {
        let (mut va, mut vb) = ([0i64; LOOKED_BLOCK], [0i64; LOOKED_BLOCK]);
        let mut i0 = 0usize;
        while i0 < r.len() {
            let k = (r.len() - i0).min(LOOKED_BLOCK);
            j.a.col.fill(s + i0, &mut va[..k]);
            if let Some(b) = &j.b {
                b.col.fill(s + i0, &mut vb[..k]);
            }
            for i in 0..k {
                let Ok(mut v) = helper_one_any(va[i], alpha, j.a.g, j.a.tbl) else { return false };
                if let Some(b) = &j.b {
                    let Ok(y) = helper_one_any(vb[i], alpha, b.g, b.tbl) else { return false };
                    v = v.add(y);
                }
                r[i0 + i] = v.c0;
                m[i0 + i] = v.c1;
            }
            i0 += k;
        }
        true
    };
    use rayon::prelude::*;
    if items.into_par_iter().map(fill).reduce(|| true, |x, y| x && y) {
        Ok(())
    } else {
        Err(ZERO_DENOMINATOR.to_string())
    }
}

/// [HOST-FAST-W2 W2-2/W2-3] Out-of-line looked-column view with zero-alloc
/// `TwoTerm` support (kept completely separate from 40-byte [`LookedCol`] so
/// the `HL_HOST_FAST_W2` unset path has zero struct widening or extra match arms).
#[derive(Clone, Copy)]
enum LookedColW2<'a> {
    Words(&'a [i64]),
    Term { plane: &'a [i64], c: i64, cst: i64 },
    TwoTerm { p0: &'a [i64], c0: i64, p1: &'a [i64], c1: i64, cst: i64 },
}

impl LookedColW2<'_> {
    #[inline(always)]
    fn len(&self) -> usize {
        match self {
            LookedColW2::Words(w) => w.len(),
            LookedColW2::Term { plane, .. } => plane.len(),
            LookedColW2::TwoTerm { p0, .. } => p0.len(),
        }
    }

    #[cfg(test)]
    fn to_vec(&self) -> Vec<i64> {
        let len = self.len();
        let mut out = vec![0i64; len];
        match *self {
            LookedColW2::Words(w) => out.copy_from_slice(w),
            LookedColW2::Term { plane, c: 1, cst } => out.iter_mut().zip(plane).for_each(|(o, v)| *o = cst.wrapping_add(*v)),
            LookedColW2::Term { plane, c, cst } => out.iter_mut().zip(plane).for_each(|(o, v)| *o = cst.wrapping_add(c.wrapping_mul(*v))),
            LookedColW2::TwoTerm { p0, c0: 1, p1, c1, cst: 0 } => {
                for ((o, &v0), &v1) in out.iter_mut().zip(p0).zip(p1) {
                    *o = v0.wrapping_add(c1.wrapping_mul(v1));
                }
            }
            LookedColW2::TwoTerm { p0, c0, p1, c1, cst } => {
                for ((o, &v0), &v1) in out.iter_mut().zip(p0).zip(p1) {
                    *o = cst.wrapping_add(c0.wrapping_mul(v0)).wrapping_add(c1.wrapping_mul(v1));
                }
            }
        }
        out
    }
}

#[cold]
#[inline(never)]
fn looked_built_w2(lay: &Layout, wit: &Witness, dom: Dom) -> Vec<Option<Vec<i64>>> {
    let len = lay.shape().size(dom);
    let mut twoterm_used = false;
    let out = lay
        .lookups(dom)
        .iter()
        .map(|l| {
            if l.terms.len() == 1 {
                return None;
            }
            if l.terms.len() == 2 {
                twoterm_used = true;
                return None;
            }
            let word = |x: usize| l.terms.iter().fold(l.cst, |a, (p, c)| a.wrapping_add(c.wrapping_mul(wit.planes[*p][x])));
            if len >= LOOKUP_PAR_MIN {
                use rayon::prelude::*;
                Some((0..len).into_par_iter().map(word).collect())
            } else {
                Some((0..len).map(word).collect())
            }
        })
        .collect();
    if twoterm_used {
        crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_TWOTERM_EXP);
    }
    out
}

#[cold]
#[inline(never)]
fn looked_cols_w2<'a>(lay: &Layout, wit: &'a Witness, dom: Dom, built: &'a [Option<Vec<i64>>]) -> Vec<LookedColW2<'a>> {
    let len = lay.shape().size(dom);
    lay.lookups(dom)
        .iter()
        .zip(built)
        .map(|(l, b)| match (b, l.terms.as_slice()) {
            (Some(v), _) => LookedColW2::Words(v),
            (None, [(p, c)]) => LookedColW2::Term { plane: &wit.planes[*p][..len], c: *c, cst: l.cst },
            (None, [(p0, c0), (p1, c1)]) => LookedColW2::TwoTerm {
                p0: &wit.planes[*p0][..len],
                c0: *c0,
                p1: &wit.planes[*p1][..len],
                c1: *c1,
                cst: l.cst,
            },
            (None, _) => unreachable!("looked_built_w2 builds every column that is not one or two terms"),
        })
        .collect()
}

/// [HOST-FAST-W2] Materialize any deferred 2-term `None` slots in `built` before
/// falling back to base 40-byte `looked_cols` / `write_helpers_w16_cols`.
#[cold]
#[inline(never)]
fn ensure_twoterm_built(lay: &Layout, wit: &Witness, built: &mut [(Dom, Vec<Option<Vec<i64>>>)]) {
    for (dom, cols) in built.iter_mut() {
        let len = lay.shape().size(*dom);
        for (l, slot) in lay.lookups(*dom).iter().zip(cols.iter_mut()) {
            if slot.is_none() && l.terms.len() != 1 {
                let word = |x: usize| l.terms.iter().fold(l.cst, |a, (p, c)| a.wrapping_add(c.wrapping_mul(wit.planes[*p][x])));
                *slot = if len >= LOOKUP_PAR_MIN {
                    use rayon::prelude::*;
                    Some((0..len).into_par_iter().map(word).collect())
                } else {
                    Some((0..len).map(word).collect())
                };
            }
        }
    }
}

#[inline(always)]
fn w16_bin_chunk_w2<T: W16BinWord, const IS_U8: bool>(col: LookedColW2<'_>, s: usize, e: usize, slice: &mut [T], missed: &mut usize) {
    let lim = slice.len() as u64;
    let mut miss = 0usize;
    macro_rules! step {
        ($v:expr) => {{
            let u = ($v) as u64;
            if u < lim {
                slice[u as usize].inc();
            } else {
                if IS_U8 {
                    slice[0].inc();
                }
                miss += 1;
            }
        }};
    }
    match col {
        LookedColW2::Words(w) => {
            for &v in &w[s..e] {
                step!(v);
            }
        }
        LookedColW2::Term { plane, c: 1, cst: 0 } => {
            for &v in &plane[s..e] {
                step!(v);
            }
        }
        LookedColW2::Term { plane, c: 1, cst } => {
            for &v in &plane[s..e] {
                step!(cst.wrapping_add(v));
            }
        }
        LookedColW2::Term { plane, c, cst } => {
            for &v in &plane[s..e] {
                step!(cst.wrapping_add(c.wrapping_mul(v)));
            }
        }
        LookedColW2::TwoTerm { p0, c0: 1, p1, c1, cst: 0 } => {
            for (&v0, &v1) in p0[s..e].iter().zip(&p1[s..e]) {
                step!(v0.wrapping_add(c1.wrapping_mul(v1)));
            }
        }
        LookedColW2::TwoTerm { p0, c0, p1, c1, cst } => {
            for (&v0, &v1) in p0[s..e].iter().zip(&p1[s..e]) {
                step!(cst.wrapping_add(c0.wrapping_mul(v0)).wrapping_add(c1.wrapping_mul(v1)));
            }
        }
    }
    *missed += miss;
}

#[cold]
#[inline(never)]
fn w16_histograms_cols_flat_w2<T: W16BinWord>(
    chunks: &[(LookedColW2<'_>, usize, usize, usize, usize, bool)],
    total_bins: usize,
    widths: &[u32],
    fam_off: &[usize],
) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    use rayon::prelude::*;
    let pool: std::sync::Mutex<Vec<(Vec<T>, usize)>> = std::sync::Mutex::new(Vec::new());
    chunks.par_iter().for_each_init(
        || {
            let (bins, missed) = pool.lock().ok().and_then(|mut p| p.pop()).unwrap_or_else(|| (vec![T::ZERO; total_bins], 0));
            W16LocalHist { bins, missed, pool: &pool }
        },
        |local, &(col, s, e, base_off, bin_len, is_u8)| {
            let slice = &mut local.bins[base_off..base_off + bin_len];
            if is_u8 {
                w16_bin_chunk_w2::<T, true>(col, s, e, slice, &mut local.missed);
            } else {
                w16_bin_chunk_w2::<T, false>(col, s, e, slice, &mut local.missed);
            }
        },
    );
    let mut m_u8 = vec![0u64; U8_LEN];
    let mut m_rng: Vec<Vec<u64>> = widths.iter().map(|w| vec![0u64; 1usize << w]).collect();
    let mut missed = 0usize;
    let locals = pool.into_inner().expect("w16 histogram pool poisoned");
    for (bins, m) in locals {
        missed += m;
        for (dst, &src) in m_u8.iter_mut().zip(&bins[..U8_LEN]) {
            *dst += src.to_u64();
        }
        for ((dst_f, &off), &w) in m_rng.iter_mut().zip(fam_off).zip(widths) {
            let len = 1usize << w;
            for (dst, &src) in dst_f.iter_mut().zip(&bins[off..off + len]) {
                *dst += src.to_u64();
            }
        }
    }
    (m_u8, m_rng, missed)
}

#[cold]
#[inline(never)]
fn w16_histograms_cols_w2(lay: &Layout, looked: &[(Dom, Vec<LookedColW2<'_>>)]) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    let widths: Vec<u32> = lay.shape().range_families().iter().map(|f| f.width).collect();
    let mut fam_off: Vec<usize> = Vec::with_capacity(widths.len());
    let mut total_bins = U8_LEN;
    for &w in &widths {
        fam_off.push(total_bins);
        total_bins += 1usize << w;
    }
    let mut chunks: Vec<(LookedColW2<'_>, usize, usize, usize, usize, bool)> = Vec::new();
    let mut total_words: u64 = 0;
    for (dom, cols) in looked {
        for (c, l) in cols.iter().zip(lay.lookups(*dom)) {
            let (base_off, bin_len, is_u8) = match l.tag {
                LkTag::U8 => (0usize, U8_LEN, true),
                LkTag::Range(w) => {
                    let f = widths.iter().position(|x| *x == w).expect("a W16 lookup's width is one of the shape's range families");
                    (fam_off[f], 1usize << w, false)
                }
            };
            let n = c.len();
            total_words = total_words.saturating_add(n as u64);
            chunks.extend((0..n).step_by(1 << 16).map(|s| (*c, s, (s + (1 << 16)).min(n), base_off, bin_len, is_u8)));
        }
    }
    if total_words <= u32::MAX as u64 {
        w16_histograms_cols_flat_w2::<u32>(&chunks, total_bins, &widths, &fam_off)
    } else {
        w16_histograms_cols_flat_w2::<u64>(&chunks, total_bins, &widths, &fam_off)
    }
}

#[cold]
#[inline(never)]
fn w16_histograms_w2_from_wit(lay: &Layout, wit: &Witness) -> (Vec<u64>, Vec<Vec<u64>>, usize) {
    let built: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, looked_built_w2(lay, wit, *d))).collect();
    let views: Vec<(Dom, Vec<LookedColW2<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols_w2(lay, wit, *d, b))).collect();
    w16_histograms_cols_w2(lay, &views)
}

#[cfg(test)]
#[cold]
#[inline(never)]
fn misfile_range_misses_cols_w2(lay: &Layout, looked: &[(Dom, Vec<LookedColW2<'_>>)], m_rng: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    if MISFILED_RANGE.with(|c| c.get()).is_none() {
        return m_rng;
    }
    let built: Vec<(Dom, Vec<Vec<i64>>)> = looked.iter().map(|(d, cols)| (*d, cols.iter().map(|c| c.to_vec()).collect())).collect();
    misfile_range_misses(lay, &built, m_rng)
}

/// [HOST-FAST-W2 W2-3] Flat `&[Fp2]` lookup column for zero-copy W16 helper fill.
struct FlatTaggedCol<'a> {
    col: LookedColW2<'a>,
    tbl: &'a [Fp2],
}

/// [HOST-FAST-W2 W2-3] Flat helper job for [`write_helpers_w16_cols_flat`].
struct FlatHelperJobCols<'a> {
    off: (usize, usize),
    a: FlatTaggedCol<'a>,
    b: Option<FlatTaggedCol<'a>>,
}

fn flat_tagged_col<'c>(col: LookedColW2<'c>, tag: LkTag, u8_inv: &'c [Fp2], tabs: &'c [(u32, Fp2, Vec<Fp2>)]) -> Result<FlatTaggedCol<'c>, String> {
    match tag {
        LkTag::U8 => Ok(FlatTaggedCol { col, tbl: u8_inv }),
        LkTag::Range(w) => {
            let t = tabs.iter().find(|t| t.0 == w).ok_or("W16: a lookup width outside the shape's range families")?;
            Ok(FlatTaggedCol { col, tbl: &t.2 })
        }
    }
}

#[inline(always)]
fn write_col_flat<const ADD: bool>(col: LookedColW2<'_>, tbl: &[Fp2], s: usize, r: &mut [Fp], m: &mut [Fp]) -> bool {
    let len = r.len();
    let e = s + len;
    let tlen = tbl.len() as u64;
    macro_rules! emit {
        ($i:expr, $val:expr) => {{
            let u = ($val) as u64;
            if u >= tlen {
                return false;
            }
            let v = tbl[u as usize];
            if ADD {
                r[$i] = r[$i].add(v.c0);
                m[$i] = m[$i].add(v.c1);
            } else {
                r[$i] = v.c0;
                m[$i] = v.c1;
            }
        }};
    }
    match col {
        LookedColW2::Words(w) => {
            let src = &w[s..e];
            for i in 0..len {
                emit!(i, src[i]);
            }
        }
        LookedColW2::Term { plane, c: 1, cst: 0 } => {
            let src = &plane[s..e];
            for i in 0..len {
                emit!(i, src[i]);
            }
        }
        LookedColW2::Term { plane, c: 1, cst } => {
            let src = &plane[s..e];
            for i in 0..len {
                emit!(i, cst.wrapping_add(src[i]));
            }
        }
        LookedColW2::Term { plane, c, cst } => {
            let src = &plane[s..e];
            for i in 0..len {
                emit!(i, cst.wrapping_add(c.wrapping_mul(src[i])));
            }
        }
        LookedColW2::TwoTerm { p0, c0: 1, p1, c1, cst: 0 } => {
            let s0 = &p0[s..e];
            let s1 = &p1[s..e];
            for i in 0..len {
                emit!(i, s0[i].wrapping_add(c1.wrapping_mul(s1[i])));
            }
        }
        LookedColW2::TwoTerm { p0, c0, p1, c1, cst } => {
            let s0 = &p0[s..e];
            let s1 = &p1[s..e];
            for i in 0..len {
                emit!(i, cst.wrapping_add(c0.wrapping_mul(s0[i])).wrapping_add(c1.wrapping_mul(s1[i])));
            }
        }
    }
    true
}

/// **[HOST-FAST-W2 W2-3] Zero-copy flat `&[Fp2]` version of [`write_helpers_w16_cols`]**:
/// reads [`LookedColW2`] (`Words`, `Term`, `TwoTerm`) directly into `H`'s `(re, im)` rows
/// without copying into `[0i64; 1024]` scratch arrays and without per-word `Option`/`Result`
/// branching. Returns `Ok(true)` when all words were in-table and written, `Ok(false)` if
/// any word fell outside its flat table (triggering baseline fallback), or `Err(...)` on
/// malformed/overlapping job ranges.
#[cold]
#[inline(never)]
fn write_helpers_w16_cols_flat(h: &mut [Fp], jobs: &[FlatHelperJobCols<'_>]) -> Result<bool, String> {
    let mut ranges: Vec<(usize, usize, usize, bool)> = Vec::with_capacity(2 * jobs.len());
    for (i, j) in jobs.iter().enumerate() {
        let len = j.a.col.len();
        if j.b.as_ref().is_some_and(|b| b.col.len() != len) || (j.off.0 + len > j.off.1 && j.off.1 + len > j.off.0) {
            return Err("private block: a W16 helper job is malformed".into());
        }
        if len > 0 {
            ranges.push((j.off.0, len, i, false));
            ranges.push((j.off.1, len, i, true));
        }
    }
    ranges.sort_unstable();
    if !(ranges.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0) && ranges.last().is_none_or(|r| r.0 + r.1 <= h.len())) {
        return Err("private block: W16 helper columns overlap or leave H".into());
    }
    let mut parts: Vec<[Option<&mut [Fp]>; 2]> = (0..jobs.len()).map(|_| [None, None]).collect();
    let mut rest: &mut [Fp] = h;
    let mut at = 0usize;
    for &(start, len, i, im) in &ranges {
        let tail = std::mem::take(&mut rest).split_at_mut(start - at).1;
        let (mine, tail) = tail.split_at_mut(len);
        parts[i][im as usize] = Some(mine);
        rest = tail;
        at = start + len;
    }
    type Item<'s, 'c> = (&'s mut [Fp], &'s mut [Fp], usize, &'c FlatHelperJobCols<'c>);
    let mut items: Vec<Item<'_, '_>> = Vec::new();
    for (j, [re, im]) in jobs.iter().zip(parts.iter_mut()) {
        let (Some(re), Some(im)) = (re.take(), im.take()) else { continue };
        for (c, (r, m)) in re.chunks_mut(HELPER_CHUNK).zip(im.chunks_mut(HELPER_CHUNK)).enumerate() {
            items.push((r, m, c * HELPER_CHUNK, j));
        }
    }
    const FLAT_TILE: usize = 2048;
    let fill = |(r, m, s, j): Item<'_, '_>| -> bool {
        match (j.a.col, &j.b) {
            (
                LookedColW2::Term { plane: pa, c: 1, cst: ca },
                Some(FlatTaggedCol { col: LookedColW2::Term { plane: pb, c: 1, cst: cb }, tbl: tb }),
            ) => {
                let len = r.len();
                let ta = j.a.tbl;
                let tlena = ta.len() as u64;
                let tlenb = tb.len() as u64;
                let sa = &pa[s..s + len];
                let sb = &pb[s..s + len];
                for i in 0..len {
                    let ua = ca.wrapping_add(sa[i]) as u64;
                    let ub = cb.wrapping_add(sb[i]) as u64;
                    if ua >= tlena || ub >= tlenb {
                        return false;
                    }
                    let va = ta[ua as usize];
                    let vb = tb[ub as usize];
                    r[i] = va.c0.add(vb.c0);
                    m[i] = va.c1.add(vb.c1);
                }
                true
            }
            (_, None) => write_col_flat::<false>(j.a.col, j.a.tbl, s, r, m),
            (_, Some(b)) => {
                let mut i0 = 0usize;
                while i0 < r.len() {
                    let k = (r.len() - i0).min(FLAT_TILE);
                    if !write_col_flat::<false>(j.a.col, j.a.tbl, s + i0, &mut r[i0..i0 + k], &mut m[i0..i0 + k]) {
                        return false;
                    }
                    if !write_col_flat::<true>(b.col, b.tbl, s + i0, &mut r[i0..i0 + k], &mut m[i0..i0 + k]) {
                        return false;
                    }
                    i0 += k;
                }
                true
            }
        }
    };
    use rayon::prelude::*;
    Ok(items.into_par_iter().map(fill).reduce(|| true, |x, y| x && y))
}

/// **[HOST-FAST-W2 W2-3b]** Optional bounded-1 background dropper to move large host
/// `munmap` / macOS `vm_map_lock` teardowns off the proving threads.
///
/// **OFF by default** even when `HL_HOST_FAST_W2=1` (explicit `HL_HOST_FAST_ASYNC_DROP=1`
/// opt-in only). Non-blocking `try_send` over `sync_channel(1)`: if the single worker
/// is busy and the channel is full, the value drops synchronously right here.
///
/// **Memory budget note (A-M3 / B-L8):** when explicitly enabled, up to two large
/// payloads (one in the worker, one queued in `sync_channel(1)`; ~1.5 GB each at 125M,
/// larger at 8B) may remain allocated briefly past the synchronous S2 / post-open drop
/// points that the witness-cache budget assumes freed them.
#[cold]
#[inline(never)]
fn async_drop_boxed(val: Box<dyn std::any::Any + Send>) {
    use std::any::Any;
    use std::sync::{mpsc, OnceLock};
    static TX: OnceLock<Option<mpsc::SyncSender<Box<dyn Any + Send>>>> = OnceLock::new();
    let tx = TX.get_or_init(|| {
        let (tx, rx) = mpsc::sync_channel::<Box<dyn Any + Send>>(1);
        match std::thread::Builder::new().name("zk60-async-drop".into()).spawn(move || {
            for item in rx {
                drop(item);
            }
        }) {
            Ok(_) => Some(tx),
            Err(_) => None,
        }
    });
    if let Some(tx) = tx {
        match tx.try_send(val) {
            Ok(()) => {
                crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_ASYNC_DROP);
                return;
            }
            Err(mpsc::TrySendError::Full(b) | mpsc::TrySendError::Disconnected(b)) => {
                drop(b);
                return;
            }
        }
    }
    drop(val);
}

/// **[A17] The record of one passed public check** (rulings CS-1 and CS-4:
/// `blk.check_for_shape(sh)`), made by the D55 fork run's preflight for each
/// block and handed to that block's fork. It holds the block it checked BY
/// REFERENCE, so that block cannot be changed, moved or freed while the record
/// lives, and the shape by value. [`prove_core_with`] skips its own re-check of
/// `blk` at `sh` only when the record is for THAT block object (the same
/// address) at an EQUAL shape; another block, a copy of it, another shape, no
/// record or `HL_A17_CHECKED=0` runs the check as before. [`CheckedPublic::check`]
/// is the one constructor, and it runs the check: no record exists for a block
/// that did not pass.
pub(crate) struct CheckedPublic<'b> {
    blk: &'b BlockPublic,
    sh: Shape,
}

impl<'b> CheckedPublic<'b> {
    /// the check, and on success its record
    pub(crate) fn check(blk: &'b BlockPublic, sh: &Shape) -> Result<CheckedPublic<'b>, String> {
        blk.check_for_shape(sh)?;
        Ok(CheckedPublic { blk, sh: sh.clone() })
    }

    /// **[A23] the record of the check a server's resident block PASSED at its
    /// construction** (`run::fork::KeptBlock::new` ran `check_for_shape` on that very
    /// object, in its shared allocation, after its last write), at a shape equal to `sh`;
    /// `None` when it records no pass at such a shape. The block cannot change after
    /// (`KeptBlock` hands out `&` only), so the record holds what [`CheckedPublic::check`]
    /// would find again. Used by the prover's preflight only, under `HL_A23_CHECKED`.
    pub(crate) fn of_kept(kept: &'b super::run::fork::KeptBlock, sh: &Shape) -> Option<CheckedPublic<'b>> {
        kept.passed_at(sh).then(|| CheckedPublic { blk: kept.block(), sh: sh.clone() })
    }

    /// whether this record is for this very block object at this shape
    pub(crate) fn covers(&self, blk: &BlockPublic, sh: &Shape) -> bool {
        std::ptr::eq(self.blk, blk) && self.sh == *sh
    }
}

/// [A17] the shape's name only (never a word of the block)
impl std::fmt::Debug for CheckedPublic<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedPublic").field("shape", &self.sh.name).finish_non_exhaustive()
    }
}

/// [HOST-FAST-W2 W2-2 / L1] Private histograms computed during the sealing pass's
/// CS-3 lookup-miss check ([`check_lookup_misses_sealed`]), owned inseparably
/// beside its `Witness` inside [`SealedWitness`].
#[derive(Clone, Debug)]
struct SealedHistograms {
    sh: Shape,
    blk_digest: [u8; 32],
    m_u8: Vec<u64>,
    m_rng: Vec<Vec<u64>>,
    m_exp: Vec<u64>,
    m_act: Vec<u64>,
    zero_misses: bool,
}

impl SealedHistograms {
    /// Checks whether these histograms were collected for `(sh, blk)` with zero misses.
    ///
    /// **Content binding (L1):** `blk_digest` is [`BlockPublic::lookup_tables_digest`], a
    /// cached domain-separated BLAKE3 digest over every public lookup table in `blk`
    /// (`attention.exp`, `feed_forward.act`, and `accuracy` — both its canonical encoding
    /// and derived `scaled_tables`). Unlike heap-address checks, this binding does not
    /// depend on allocation address or object lifetime: cloning `blk` and dropping the
    /// original remains valid, while any single-element table difference is rejected
    /// regardless of heap reuse.
    fn matches_block(&self, sh: &Shape, blk: &BlockPublic) -> bool {
        self.zero_misses && self.sh == *sh && self.blk_digest == blk.lookup_tables_digest()
    }

    fn bytes(&self) -> u64 {
        let u8_b = self.m_u8.len();
        let rng_b: usize = self.m_rng.iter().map(|v| v.len()).sum();
        let exp_b = self.m_exp.len();
        let act_b = self.m_act.len();
        8 * (u8_b + rng_b + exp_b + act_b) as u64
    }
}

/// **[HOST-FAST-W2 W2-2] Ownership-bound pair of a witness and its sealing-pass
/// lookup histograms** (private fields, created with histograms ONLY by
/// [`check_lookup_misses_sealed`] and consumed ONLY by [`prove_core_before_sealed`]
/// / [`prove_core_sealed`]).
///
/// Because `wit` is private with no `&mut Witness` accessor, callers can neither
/// mutate a sealed witness in place nor pair a histogram record with a different
/// witness. `SealedHistograms` additionally checks `(Shape, BlockPublic::lookup_tables_digest)`
/// so handing a `SealedWitness` built for one block/shape to a block with any different
/// lookup table or a different shape falls back cleanly to the full CS-3 scan. The histogram
/// payload is heap-boxed (`8` bytes when `None`) so the `HL_HOST_FAST_W2` unset path carries
/// zero struct bloat.
pub(crate) struct SealedWitness {
    wit: Witness,
    hists: Option<Box<SealedHistograms>>,
}

impl SealedWitness {
    /// Wrap a witness with no sealing-pass histograms (core runs full CS-3 scan).
    pub(crate) fn unsealed(wit: Witness) -> Self {
        Self { wit, hists: None }
    }

    /// Read-only view of the owned witness (no `&mut` accessor is exposed).
    pub(crate) fn witness(&self) -> &Witness {
        &self.wit
    }

    /// Extract the owned witness, dropping any attached histograms.
    pub(crate) fn into_witness(self) -> Witness {
        self.wit
    }

    /// Whether sealing-pass histograms are attached.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn has_hists(&self) -> bool {
        self.hists.is_some()
    }

    /// Approximate heap bytes of any attached histograms (0 when unsealed).
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn hist_bytes(&self) -> u64 {
        self.hists.as_ref().map_or(0, |h| h.bytes())
    }
}

/// **[A17] What a D55 fork or classifier run hands its core proof beside the
/// block**: the preflight's record of the block's public checks.
/// `CoreHints::default()` (no record) is every other caller's, through [`prove_core`].
#[derive(Default, Clone, Copy)]
pub(crate) struct CoreHints<'h, 'b> {
    pub(crate) checked: Option<&'h CheckedPublic<'b>>,
}

// ---------------------------------------------------------------- [A18] the forks' host work, after A16 and A17
//
// (`docs/zkmatrix-poc/ZK60_EFFICIENCY_PLAN_20261105.md`, item A18;
// `results/zk60_effplan_20261105/a18/README.md`.) Byte-preserving: each form
// writes the words the code before it wrote, in the same places, and refuses
// where it refused, with the same string. Each sits behind a switch that
// restores that code (`0` the code before A18, `1` the A18 form, unset the
// default, on):
// * `HL_A18_TABINV` ([`table_helper`], [`range_table_helper`]): at a W16
//   profile the range table helpers read their families' inverse tables (made
//   for the looked columns' helpers) instead of inverting the same denominators
//   a second time; the byte and exp table helpers invert the 256 distinct
//   entries of their periodic tables instead of every padded copy. It adds no
//   parallel region;
// * `HL_A18_REGISTRY` ([`CheckedPublic::covers_accuracy`]): in the D55 fork
//   run, the preflight's record that THIS block's accuracy data passed
//   `check_for_registry` at THIS shape stands in for `define`'s per-slot
//   re-check of it (`argument_accuracy.rs`).
// No branch below reads a hidden value: which table is read and whether a slot
// re-checks are decided by the shape, the challenges, the public tables and the
// block's address. (Two more forms were measured and removed, both adding short
// parallel regions to every fork: the range tables and the activation table
// helper in parallel chunks, and `define`'s public tables in parallel maps; the
// results' README, section 4. A13's split of `prove_core` into its before- and
// after-challenge parts is above, [`prove_core_before_with`] and
// [`prove_core_after_with`]; its window is `run_fork.rs`'s `HL_D55_AHEAD`, off by
// default.)

static A18_TABINV: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
static A18_REGISTRY: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// [A18] the defaults of the two forms when their variable is unset
const A18_TABINV_DEFAULT: bool = true;
const A18_REGISTRY_DEFAULT: bool = true;

/// [A18] `HL_A18_TABINV`: the table helpers from the inverse tables already made
fn tabinv_on() -> bool {
    a17_switch(&A18_TABINV, "HL_A18_TABINV", A18_TABINV_DEFAULT)
}

/// [A18] `HL_A18_REGISTRY`: the preflight's record stands in for `define`'s re-check
pub(crate) fn registry_record_on() -> bool {
    a17_switch(&A18_REGISTRY, "HL_A18_REGISTRY", A18_REGISTRY_DEFAULT)
}

/// TEST ONLY ([A18] A/B and byte tests): `(tabinv, registry)`, each on, off or
/// (`None`) as the environment says. Process-wide; changes no byte.
#[cfg(test)]
pub(crate) fn set_a18_for_test(tabinv: Option<bool>, registry: Option<bool>) {
    use std::sync::atomic::Ordering::Relaxed;
    let v = |o: Option<bool>| match o {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    };
    A18_TABINV.store(v(tabinv), Relaxed);
    A18_REGISTRY.store(v(registry), Relaxed);
}

impl CheckedPublic<'_> {
    /// **[A18]** whether this record covers `define`'s registry re-check of
    /// `data` at `sh`: `data` is THIS record's block's own accuracy data (the
    /// same object) and `sh` an equal shape at an accuracy profile.
    /// `CheckedPublic::check` ran `check_for_shape`, which at an accuracy
    /// profile runs `check_accuracy_for_shape`, whose `check_for_registry` takes
    /// exactly the arguments `define_changed` passes (the registry, the
    /// geometry, the base and the stack of `sh`); the record borrows the block,
    /// so the data cannot have changed since.
    pub(crate) fn covers_accuracy(&self, data: Option<&super::accuracy_public::AccuracyPublic>, sh: &Shape) -> bool {
        self.sh == *sh && sh.accuracy_stack() != super::accuracy_precision::Stack::Legacy && matches!((self.blk.accuracy(), data), (Some(a), Some(b)) if std::ptr::eq(a, b))
    }

    /// **[HOST-FAST-W2 W2-6b]** whether this record covers BOTH the accuracy registry
    /// and the exact attention + feed-forward weight matrices in `ctx` (checked for
    /// `i8::MIN` by `BlockPublic::check_accuracy_for_shape`).
    pub(crate) fn covers_ctx(&self, ctx: &super::argument::Ctx<'_>, sh: &Shape) -> bool {
        self.covers_accuracy(ctx.accuracy, sh)
            && std::ptr::eq(self.blk.attention(), ctx.public)
            && std::ptr::eq(self.blk.feed_forward(), ctx.ff)
    }
}

/// **[A18] one of the three table helpers** (`HL_A18_TABINV`): `m[i] / (alpha -
/// tv[i])` for `i < min(tv.len(), m.len())`, refused (`ZERO_DENOMINATOR`) when
/// ANY entry's denominator is zero, as `inverses` over the whole of `tv` did.
/// A periodic table (entry `i` is entry `i % U8_LEN`: the byte and exp tables and
/// the legacy activation table, `argument::table_values_*_at`) whose
/// multiplicities fit one period has every distinct entry among its first
/// `U8_LEN`, so only those are inverted (checked here, entry by entry, before
/// they stand for the rest); any other table is inverted whole, as before.
pub(super) fn table_helper(tv: &[Fp2], m: &[u64], alpha: Fp2, periodic: bool) -> Result<Vec<Fp2>, String> {
    let used = if periodic && m.len() <= U8_LEN && tv.iter().enumerate().all(|(i, t)| *t == tv[i % U8_LEN]) { tv.len().min(U8_LEN) } else { tv.len() };
    let mut den: Vec<Fp2> = tv[..used].iter().map(|t| alpha.sub(*t)).collect();
    batch_inverse2_checked(&mut den).map_err(|_| ZERO_DENOMINATOR.to_string())?;
    Ok(den.iter().zip(m.iter()).map(|(x, c)| x.mul_base(Fp::new(*c))).collect())
}

/// **[A18] one range sub-plane's table helper from its family's inverse table**
/// (`HL_A18_TABINV`): entry `i` of sub-plane `s` is `range16::value(f, s, i)`
/// (in `0 .. 2^width`), whose denominator `alpha - (value + g)` the table
/// inverted (the same `g`: `range16::g_range` of the same width), so the
/// helper is `m[base + i] * table[value]` on the true rows and zero on the
/// padded copies, refused when any entry's denominator is zero, exactly as
/// inverting the column was. `None` (never at a registered shape): an entry
/// outside the table, for the code before A18.
pub(super) fn range_table_helper(f: super::range16::Fam, s: usize, log_cols: usize, tbl: &[Option<Fp2>], m: &[u64], base: usize, sup: usize) -> Option<Result<Vec<Fp2>, String>> {
    let len = 1usize << log_cols;
    let mut col = vec![Fp2::ZERO; len];
    let mut zero = false;
    for (i, c) in col.iter_mut().enumerate() {
        let v = usize::try_from(super::range16::value(f, s, i, log_cols)).ok()?;
        match tbl.get(v)? {
            Some(x) => {
                if i < sup {
                    *c = x.mul_base(Fp::new(m[base + i]));
                }
            }
            None => zero = true,
        }
    }
    Some(if zero { Err(ZERO_DENOMINATOR.to_string()) } else { Ok(col) })
}

/// [HOST-FAST-W2 W2-3] Flat `&[Fp2]` version of [`range_table_helper`] over a
/// table from [`super::range16::denominator_inverses_flat`], where every entry
/// in `0 .. 2^width` is already known invertible. Checks all `1 << log_cols`
/// entries (including padded copies) to match [`range_table_helper`] identically.
#[cold]
#[inline(never)]
fn range_table_helper_flat(f: super::range16::Fam, s: usize, log_cols: usize, tbl: &[Fp2], m: &[u64], base: usize, sup: usize) -> Option<Vec<Fp2>> {
    if tbl.len() < (1usize << f.width) {
        return None;
    }
    let len = 1usize << log_cols;
    let mut col = vec![Fp2::ZERO; len];
    for (i, c) in col.iter_mut().enumerate() {
        let v = usize::try_from(super::range16::value(f, s, i, log_cols)).ok()?;
        let x = *tbl.get(v)?;
        if i < sup {
            *c = x.mul_base(Fp::new(m[base + i]));
        }
    }
    Some(col)
}

pub(super) fn check_endpoints(sh: &Shape, expected: &ExpectedIo, endpoints: Endpoints) -> Result<[pcs::CommittedZk; 2], String> {
    let (rows, _, _) = endpoint_geometry(sh)?;
    // S11b: whichever construction this profile's endpoints ride
    let [input, output] = expected.spec.into_committed(endpoints)?;
    if input.commitment().root != expected.input || output.commitment().root != expected.output {
        return Err("private block: expected endpoint root mismatch".into());
    }
    if input.cm.rows != rows || output.cm.rows != rows {
        return Err("private block: endpoint geometry".into());
    }
    Ok([input, output])
}

/// Consumes the endpoint owners on success AND on failure. No equality precheck: an
/// endpoint committed to other values must fail the verifier's polynomial identity.
///
/// `wit` is taken BY VALUE (step S2 / C-11): the witness planes are the
/// prover's largest long-lived buffer (711 MB at the 125M shape) and are dead
/// once the LogUp helper columns are written, so the prover must be able to
/// release them before the `H` commitment and the twenty-three slots. Taking a
/// reference would leave that memory alive in the caller's frame for the whole
/// proof. Nothing here keeps a copy.
pub(crate) fn prove_inner(blk: &BlockPublic, wit: Witness, expected: &ExpectedIo, endpoints: Endpoints) -> Result<(Receipt, ProveStats), String> {
    prove_inner_at(&Shape::toy(), blk, wit, expected, endpoints)
}

/// **STEP C part 2.** The same prover at any [`Shape`]. `prove_inner` is this
/// at `Shape::toy()`, exactly as `AttentionPublic::new` is `new_shaped` at the
/// toy — the toy's code path, its transcript and every one of its bytes are
/// unchanged, and a new shape is a NEW profile beside it (D17).
/// **ROUND 2, R2-4: no single-block receipt at a trained-calibration profile.**
/// A single block's transcript (`transcript` above) absorbs the SYNTHETIC
/// calibration literal `calibration_identity()`; a trained-calibration
/// profile must instead absorb its trained-model statement, which only a run
/// does (`run::RunStatement::new_bound`, whose header absorbs the statement
/// identity in the same `"calibration"` slot). So every single-block entry
/// point — prove, verify, encode, decode — refuses such a shape by name, and
/// a trained block is proved as a one-block (or longer) BOUND run.
pub(crate) fn single_block_profile_allowed(sh: &Shape) -> Result<(), String> {
    // re-review R2-a: the profile STRING decides too, not only the door's flag
    // (W16 review F1: the W16 profile strings too)
    if sh.trained_calibration || super::shape::is_trained_profile_string(sh.profile) {
        return Err(format!(
            "private block: {} has a trained calibration; it proves only inside a run bound to its trained-model statement (a single-block receipt would carry the synthetic calibration literal, R2-4)",
            sh.profile
        ));
    }
    Ok(())
}

pub(crate) fn prove_inner_at(sh: &Shape, blk: &BlockPublic, wit: Witness, expected: &ExpectedIo, endpoints: Endpoints) -> Result<(Receipt, ProveStats), String> {
    single_block_profile_allowed(sh)?;
    use std::time::Instant;
    let mut tick = Instant::now();
    let mut ph = timing::Phases::start();
    let mut phases: Vec<(&'static str, f64)> = Vec::new();
    // RULING CS-8: the shape is one `Shape::new` builds, before anything is
    // derived from it
    sh.check_constructed()?;
    fits_the_ntt_tables(sh)?;
    let lay = Layout::for_shape(sh)?;
    // RULINGS CS-1 and CS-4: the block statement and the endpoint policy,
    // before the endpoint owners are opened, the randomness is seeded or the
    // transcript header is absorbed
    blk.check_for_shape(sh)?;
    expected.spec.check_for_shape(sh)?;
    let [ein, eout] = check_endpoints(sh, expected, endpoints)?;
    // ONE OS stream per attempt; entropy failure aborts before anything public exists.
    //
    // **STAGE 26 (the ruling on finding B-1).** The domain is
    // `hash_domain::single_block_seed_domain(sh)`: at a TAGGED profile a
    // versioned use literal, the single-block prover's role byte and this
    // profile's string, so that the stream is separated from the two
    // endpoint generators' by its bytes and not only by its entropy read; at
    // the two FROZEN legacy-rule profiles (the byte-frozen toy and the
    // frozen-seam rung) it is the bare profile string this line has always
    // passed, unchanged. Every field of it is PUBLIC.
    let mut rng = ZkRng::from_os(&super::hash_domain::single_block_seed_domain(sh)).map_err(|e| format!("private block randomness: {e}"))?;
    ph.mark(Half::Setup, "setup: layout, endpoint owners, OS randomness", (lay.a_rows + lay.h_rows) as u64, "A+H rows");
    let ntt = NttTables::new(ntt_log_at(sh));
    ph.mark(Half::Setup, "setup: NTT tables", 1u64 << ntt_log_at(sh), "domain");
    let mut tr = transcript(blk, expected, &lay);
    let core = prove_core(sh, &lay, blk, wit, [ein.data.as_slice(), eout.data.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick)?;
    let [ic, oc] = core.io_claims;
    check_endpoint_opening(&ic, sh, &tr)?;
    let in_open = pcs::open_zk_fast(&ein, &ic, &mut tr);
    drop(ein);
    ph.mark(Half::Open, "open endpoint IN (pcs::open_zk)", sh.endpoint_rows as u64, "rows");
    check_endpoint_opening(&oc, sh, &tr)?;
    let out_open = pcs::open_zk_fast(&eout, &oc, &mut tr);
    drop(eout);
    ph.mark(Half::Open, "open endpoint OUT (pcs::open_zk)", sh.endpoint_rows as u64, "rows");
    lap(&mut phases, &mut tick, "M + A + H + endpoint openings");
    ph.report("prove", sh.name);

    let receipt = Receipt {
        a_root: core.a_root,
        h_root: core.h_root,
        mask_root: core.mask_root,
        slots: core.slots,
        mask_open: core.mask_open,
        a_open: core.a_open,
        h_open: core.h_open,
        io_open: [in_open, out_open],
    };
    let stats = ProveStats {
        phases: phases.iter().map(|(n, s)| (n.to_string(), *s)).collect(),
        a_rows: lay.a_rows,
        h_rows: lay.h_rows,
        m_rows: lay.m_rows(),
        u8_lookups: core.lookups[0],
        exp_lookups: core.lookups[1],
        act_lookups: core.lookups[2],
        transcript_order: core.order,
    };
    Ok((receipt, stats))
}

fn lap(phases: &mut Vec<(&'static str, f64)>, tick: &mut std::time::Instant, name: &'static str) {
    phases.push((name, tick.elapsed().as_secs_f64()));
    *tick = std::time::Instant::now();
}

/// **STAGE 12.** What ONE stage of a run and ONE single block have in common,
/// produced by [`prove_core`]: the `A` commitment, `M`, the LogUp challenges,
/// `H`, the twenty-three slots and the openings of `M`, `A` and `H`, in
/// exactly that order and with exactly the bytes they had before this split.
///
/// What is deliberately NOT here is (a) the transcript header — a block's is
/// [`transcript`], a run's is the run's — and (b) the openings of the two IO
/// commitments, which a block performs at once and a run performs one stage
/// apart, because a boundary's second claim does not exist until the next
/// block's slot 21 has raised it. `io_claims` hands those two claim lists back
/// to the caller unopened.
pub(crate) struct CoreProof {
    pub b6b_open: Option<Vec<u8>>,
    pub a_root: crate::merkle::Digest,
    pub h_root: crate::merkle::Digest,
    pub mask_root: crate::merkle::Digest,
    pub slots: Vec<super::argument::SlotProof>,
    pub mask_open: zk::MaskOpening,
    pub a_open: pcs::OpeningZk,
    pub h_open: pcs::OpeningZk,
    /// the claims slot 21 (incoming) and slot 22 (outgoing) raised on the two
    /// IO commitments; the CALLER opens them, and a run opens the incoming one
    /// only once the previous stage's outgoing claim is beside it
    pub io_claims: [Vec<ZClaim>; 2],
    /// the absorb sequence, label by label
    pub order: Vec<String>,
    /// `(U8, exp, activation)` lookup totals, a function of the geometry
    pub lookups: [usize; 3],
}

/// **STAGE 12.** The body every proving stage shares. `io_data` is the
/// committed matrix of the incoming and of the outgoing IO commitment — two
/// endpoint planes for a single block, and a boundary plane in one or both
/// places for a stage of a run. Nothing here knows which: the slot loop reads
/// `pd.data[2]` and `pd.data[3]` exactly as it always did, and the reserved
/// pair each IO tab uses comes from the LAYOUT (`Layout::with_io_mask_rows`),
/// which is where a run's two-site geometry enters.
///
/// The caller owns the transcript, the OS randomness stream, the NTT tables
/// and the phase recorder, because a run has ONE of each for `L` stages.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    wit: Witness,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
) -> Result<CoreProof, String> {
    prove_core_with(sh, lay, blk, wit, io_data, ntt, rng, tr, ph, phases, tick, CoreHints::default())
}

/// **[A17]** [`prove_core`] with a D55 fork's [`CoreHints`]: the same proof,
/// the same bytes and the same refusals, whatever the hints hold.
///
/// **[A13, ported by A18]** It is [`prove_core_before_with`] (everything before
/// the first transcript use) then [`prove_core_after_with`] (everything from
/// it), on the one generator, transcript and recorder: the same statements in
/// the same order, with one move that changes no byte (`A`'s root is absorbed
/// after `M` is committed instead of before; `M`'s commitment reads no
/// transcript).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_with(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    wit: Witness,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
) -> Result<CoreProof, String> {
    let ahead = prove_core_before_with(sh, lay, blk, wit, ntt, rng, ph, phases, tick, hints)?;
    prove_core_after_with(sh, lay, blk, ahead, io_data, ntt, rng, tr, ph, phases, tick, hints)
}

/// **[HOST-FAST-W2 W2-2]** [`prove_core_with`] consuming an ownership-bound
/// [`SealedWitness`] created by [`check_lookup_misses_sealed`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_sealed_joint(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    sealed: SealedWitness,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
    io: &mut super::joint_boundary::StageIo<'_, '_>,
) -> Result<CoreProof, String> {
    let ahead = prove_core_before_sealed(sh, lay, blk, sealed, ntt, rng, ph, phases, tick, hints)?;
    let result = prove_core_after_inner(sh, lay, blk, ahead, io_data, ntt, rng, tr, ph, phases, tick, hints, Some(io))?;
    if result.io_claims.iter().any(|claims| !claims.is_empty()) { return Err("joint block emitted sequential claims".into()); }
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_after_joint_mixed(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    ahead: CoreAhead,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
    io: &mut super::joint_boundary::StageIo<'_, '_>,
) -> Result<CoreProof, String> {
    let handles = [io.handles(super::joint_boundary::Lane::In), io.handles(super::joint_boundary::Lane::Out)];
    let result = prove_core_after_inner(sh, lay, blk, ahead, io_data, ntt, rng, tr, ph, phases, tick, hints, Some(io))?;
    if result.io_claims[0].is_empty() != handles[0] || result.io_claims[1].is_empty() != handles[1] {
        return Err("joint mixed block emitted unexpected IO claim presence".into());
    }
    Ok(result)
}

pub(crate) fn prove_core_sealed(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    sealed: SealedWitness,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
) -> Result<CoreProof, String> {
    let ahead = prove_core_before_sealed(sh, lay, blk, sealed, ntt, rng, ph, phases, tick, hints)?;
    prove_core_after_with(sh, lay, blk, ahead, io_data, ntt, rng, tr, ph, phases, tick, hints)
}

/// **[A13] What [`prove_core`] holds at its first transcript use**, made by
/// [`prove_core_before_with`] from block `k`'s witness, shape, layout and
/// public block, the NTT tables and the block's generator ALONE: no
/// transcript, no challenge, no IO commitment. It holds the witness and its
/// derived lookup columns and histograms (the `H` helpers read them after the
/// LogUp challenges), the committed `A` (its mask rows, pads and salts drawn)
/// and the committed `M`, and the two roots, not yet absorbed. It is not
/// public: it holds the witness and the commitments' openings, and it is
/// dropped (or consumed by [`prove_core_after_with`]) like the locals it
/// replaces. [A18] It also records what it was made for (the shape, the
/// layout's rows, the block object's address and the A17 view form), and the
/// rest refuses any other.
pub(crate) struct CoreAhead {
    sh: Shape,
    rows: (usize, usize, usize),
    blk_at: usize,
    views_on: bool,
    twoterm_deferred: bool,
    params: PcsParams,
    zko: ZkOpts,
    tag: zkp_core::hashtag::HashTag,
    wit: Witness,
    looked: Vec<(Dom, Vec<Vec<i64>>)>,
    built: Vec<(Dom, Vec<Option<Vec<i64>>>)>,
    lookup_words: u64,
    m_u8: Vec<u64>,
    m_rng: Vec<Vec<u64>>,
    m_exp: Vec<u64>,
    m_act: Vec<u64>,
    w16_missed: usize,
    exp_missed: usize,
    act_missed: usize,
    deltas: Vec<i64>,
    act_idx: Vec<i64>,
    a: Option<pcs::CommittedZk>,
    a_wide: Option<super::block_compact::Source>,
    a_root: crate::merkle::Digest,
    mc: zk::MaskCommit,
    mask_root: crate::merkle::Digest,
    hf_h2_delta: u64,
    w2_timing_before: Option<Box<([u64; 10], [u64; 5])>>,
}

impl CoreAhead {
    /// [A13] the bytes this state holds on the host (the witness planes, the
    /// built lookup columns, `A`'s host rows, pads and salts, `M`'s encoding),
    /// for a caller's memory budget; `A`'s device copy (on Metal, its encoding
    /// and rows) is not counted
    pub(crate) fn host_bytes(&self) -> usize {
        let wit: usize = self.wit.planes.iter().map(|p| p.len() * 8).sum();
        let looked: usize = self.looked.iter().map(|(_, cols)| cols.iter().map(|c| c.len() * 8).sum::<usize>()).sum();
        let built: usize = self.built.iter().map(|(_, cols)| cols.iter().flatten().map(|c| c.len() * 8).sum::<usize>()).sum();
        wit + looked + built + 8 * (self.deltas.len() + self.act_idx.len() + self.mc.encoded.len())
            + self.a.as_ref().map_or(0, |a| 8*(a.data.len()+a.pads.len())+32*a.salts.len())
            + self.a_wide.as_ref().map_or(0, super::block_compact::Source::host_bytes)
    }
}

/// a block object's address (the [A18] check that the rest continues the
/// before-challenge part of THIS block)
fn block_at(blk: &BlockPublic) -> usize {
    blk as *const BlockPublic as usize
}

/// [HOST-FAST-W2 W2-2] Out-of-line histogram + CS-3 path for `HL_HOST_FAST_W2=1`
/// (reusing ownership-bound `SealedHistograms` when present and matching `(sh, blk)`,
/// or scanning directly via `w16_histograms_cols_w2` + `exp_histogram_direct`).
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn compute_histograms_w2(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    wit: &Witness,
    views_on: bool,
    looked: &[(Dom, Vec<Vec<i64>>)],
    built: &[(Dom, Vec<Option<Vec<i64>>>)],
    lookup_words: u64,
    sealed_hists: Option<Box<SealedHistograms>>,
    ph: &mut timing::Phases,
) -> Result<(Vec<u64>, Vec<Vec<u64>>, usize, Vec<u64>, usize, Vec<u64>, usize, Vec<i64>, Vec<i64>), String> {
    let (public, ff) = (blk.attention(), blk.feed_forward());
    let ids = lay.ids();
    #[cfg(test)]
    let cheat_hooks_active = cheating_prover_is_on() || MISFILED_RANGE.with(|c| c.get()).is_some();
    #[cfg(not(test))]
    let cheat_hooks_active = false;
    let sealed_hit = match sealed_hists {
        Some(shist) => {
            if sh.dd_cap != 0 {
                crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_SEAL_HIST, "W2-2 seal_hist: dd_cap > 0");
                None
            } else if cheat_hooks_active {
                crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_SEAL_HIST, "W2-2 seal_hist: test cheat hook active");
                None
            } else if shist.matches_block(sh, blk) {
                crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_SEAL_HIST);
                Some(shist)
            } else {
                crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_SEAL_HIST, "W2-2 seal_hist: shape/block mismatch");
                None
            }
        }
        None => None,
    };
    if let Some(shist) = sealed_hit {
        ph.mark(Half::Commit, "A: lookup values + the byte histogram", lookup_words, "words");
        let deltas = if crate::zk::host_fast_on() { Vec::new() } else { exp_deltas(lay, wit) };
        let act_idx = if blk.accuracy().is_some() { Vec::new() } else { act_indices(lay, wit) };
        let SealedHistograms { m_u8, m_rng, m_exp, m_act, .. } = *shist;
        return Ok((m_u8, m_rng, 0usize, m_exp, 0usize, m_act, 0usize, deltas, act_idx));
    }
    let views: Vec<(Dom, Vec<LookedColW2<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols_w2(lay, wit, *d, b))).collect();
    let (m_u8, m_rng, w16_missed) = if views_on {
        w16_histograms_cols_w2(lay, &views)
    } else if sh.range16() {
        w16_histograms(lay, looked)
    } else {
        (byte_histogram_at(looked, lookup_words, HISTOGRAM_PAR_MIN), Vec::new(), 0)
    };
    #[cfg(test)]
    let m_rng = if views_on { misfile_range_misses_cols_w2(lay, &views, m_rng) } else { misfile_range_misses(lay, looked, m_rng) };
    drop(views);
    ph.mark(Half::Commit, "A: lookup values + the byte histogram", lookup_words, "words");
    let (deltas, m_exp, exp_missed) = if crate::zk::host_fast_on() {
        let (m_exp, exp_missed) = exp_histogram_direct(lay, wit, public);
        crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_TWOTERM_EXP);
        let deltas = if exp_missed == 0 { Vec::new() } else { exp_deltas(lay, wit) };
        (deltas, m_exp, exp_missed)
    } else {
        let deltas = exp_deltas(lay, wit);
        let (m_exp, exp_missed) = exp_histogram(&deltas, &wit.planes[ids.at(A_E)], &public.exp);
        (deltas, m_exp, exp_missed)
    };
    let act_idx = if blk.accuracy().is_some() { Vec::new() } else { act_indices(lay, wit) };
    let (m_act, act_missed) = match blk.accuracy() {
        Some(data) => super::accuracy_act::histogram(sh, data, &wit.planes[ids.at(A_G8)], &wit.planes[ids.at(A_A16)])?,
        None => act_histogram(&act_idx, &wit.planes[ids.at(A_A16)], &ff.act),
    };
    refuse_lookup_misses(if sh.range16() { w16_missed } else { u8_misses_of(looked, lookup_words) }, exp_missed, act_missed)?;
    if sh.dd_cap > 0 {
        refuse_dictionary_misses(dd_misses(lay, wit, &public.dd_e_column(sh.dd_cap)?))?;
    }
    Ok((m_u8, m_rng, w16_missed, m_exp, exp_missed, m_act, act_missed, deltas, act_idx))
}

/// **[A13] THE BEFORE-CHALLENGE PART OF [`prove_core_with`]**: the shape,
/// layout and block checks, `A`'s rows (the witness planes, the lookups and
/// their histograms, the CS-3 refusal before any draw, the mask rows), `A`'s
/// commitment and `M`'s commitment, exactly as `prove_core` has always made
/// them and in the same order, drawing from `rng` exactly what it drew. It
/// reads no transcript, so it can run before the transcript it will continue
/// on exists (a D55 fork's, whose state needs every boundary root).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_before_with(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    wit: Witness,
    ntt: &NttTables,
    rng: &mut ZkRng,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
) -> Result<CoreAhead, String> {
    prove_core_before_sealed(sh, lay, blk, SealedWitness::unsealed(wit), ntt, rng, ph, phases, tick, hints)
}

/// **[HOST-FAST-W2 W2-2]** [`prove_core_before_with`] consuming an ownership-bound
/// [`SealedWitness`] (created by [`check_lookup_misses_sealed`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_before_sealed(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    sealed: SealedWitness,
    ntt: &NttTables,
    rng: &mut ZkRng,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
) -> Result<CoreAhead, String> {
    let SealedWitness { wit, hists: sealed_hists } = sealed;
    let w2_on = crate::zk::host_fast_w2_on();
    let w2_timing_start = if w2_on && crate::zk::host_fast_timing_on() {
        Some((crate::zk::host_fast_w2_hits_for_test(), crate::zk::host_fast_w2_fallbacks_for_test()))
    } else {
        None
    };
    let (public, ff) = (blk.attention(), blk.feed_forward());
    // RULING CS-8, in the body every proving path shares: the shape is one
    // `Shape::new` builds and the layout the CALLER hands is the one
    // `Layout::for_shape` derives for it — nothing drawn, absorbed or
    // committed for this block yet
    sh.check_constructed()?;
    lay.check_is_for_shape(sh)?;
    // RULINGS CS-1 and CS-4, in the body every proving path shares. [A17]: a
    // D55 fork skips the re-check only when its preflight record is for THIS
    // block object at THIS shape (`CheckedPublic::covers`); anything else checks
    if !hints.checked.is_some_and(|c| checked_record_on() && c.covers(blk, sh)) {
        blk.check_for_shape(sh)?;
    }
    // [A17] a W16 profile's one-term looked columns read from their planes
    // (`HL_A17_LOOKED=0`: every looked column built first, as before)
    let views_on = sh.range16() && looked_cols_on();
    let (ids, n) = (lay.ids(), lay.n());
    // every plane but the three derived histograms
    let committed: Vec<usize> = lay.a_planes().into_iter().filter(|p| !ids.is_multiplicity(*p)).collect();
    if wit.planes.len() != ids.n_a() || committed.iter().any(|p| wit.planes[*p].len() != sh.size(ids.dom(*p))) {
        return Err("private block: witness shape".into());
    }
    let params = pcs_params_at(sh);
    let zko = ZkOpts::standard(&params);

    // ---- A: planes, the three committed histograms, every mask row drawn BEFORE the commitment ----
    let mut a_data = if super::block_compact::revision2(sh) {
        let cap = super::block_compact::source_capacity_words(lay, false)?;
        let len = lay.a_mask_base * n;
        if cap < len {
            return Err("B6b /2 A capacity smaller than data words".into());
        }
        let mut v = Vec::with_capacity(cap);
        v.resize(len, Fp::ZERO);
        v
    } else {
        vec![Fp::ZERO; lay.a_rows * n]
    };
    // [ZK60-METAL M4i] the same words in the same places, in one parallel pass
    let plane_jobs: Vec<(usize, &[i64])> = committed.iter().map(|p| (lay.a_off[*p], wit.planes[*p].as_slice())).collect();
    write_planes(&mut a_data, &plane_jobs);
    drop(plane_jobs);
    ph.mark_bytes(Half::Commit, "A: allocate + witness planes -> committed rows", (lay.a_rows * n) as u64, "words", 8 * (lay.a_rows * n) as u64);
    // Histograms are indexed by registered table entries, never row width:
    // byte/exp and legacy ACT have 256 entries; ACT3 has groups*4096.
    // Invalid queries retain the bucket-0/miss refusal before A masks.
    let looked: Vec<(Dom, Vec<Vec<i64>>)> = if views_on { Vec::new() } else { lay.lookup_doms().iter().map(|d| (*d, lookup_values(&lay, &wit, *d))).collect() };
    let twoterm_deferred = views_on && w2_on;
    let built: Vec<(Dom, Vec<Option<Vec<i64>>>)> = if views_on {
        if w2_on {
            lay.lookup_doms().iter().map(|d| (*d, looked_built_w2(lay, &wit, *d))).collect()
        } else {
            lay.lookup_doms().iter().map(|d| (*d, looked_built(lay, &wit, *d))).collect()
        }
    } else {
        Vec::new()
    };
    // a public count: how many lookup words the six lookup domains carry at
    // THIS shape. It is a function of the geometry and of nothing private.
    let lookup_words: u64 = if views_on {
        lay.lookup_doms().iter().map(|d| (lay.lookups(*d).len() * sh.size(*d)) as u64).sum()
    } else {
        looked.iter().map(|(d, cols)| (cols.len() * sh.size(*d)) as u64).sum()
    };
    #[allow(unused_mut)]
    let (mut m_u8, mut m_rng, w16_missed, mut m_exp, exp_missed, mut m_act, act_missed, deltas, act_idx) = if w2_on {
        compute_histograms_w2(sh, lay, blk, &wit, views_on, &looked, &built, lookup_words, sealed_hists, ph)?
    } else {
        drop(sealed_hists);
        let views: Vec<(Dom, Vec<LookedCol<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols(lay, &wit, *d, b))).collect();
        // W16 (D54): the byte histogram plus one histogram per range family, and
        // the looked words outside their own table; every other profile keeps the
        // byte histogram alone, unchanged
        let (m_u8, m_rng, w16_missed) = if views_on {
            w16_histograms_cols(lay, &views)
        } else if sh.range16() {
            w16_histograms(lay, &looked)
        } else {
            (byte_histogram_at(&looked, lookup_words, HISTOGRAM_PAR_MIN), Vec::new(), 0)
        };
        // W16 review F3 (test builds only): the cheating prover's misfiled range
        // counts, and a binding the moved-multiplicity hook below may edit
        #[cfg(test)]
        let m_rng = if views_on { misfile_range_misses_cols(lay, &views, m_rng) } else { misfile_range_misses(lay, &looked, m_rng) };
        drop(views);
        ph.mark(Half::Commit, "A: lookup values + the byte histogram", lookup_words, "words");
        let deltas = exp_deltas(lay, &wit);
        let (m_exp, exp_missed) = exp_histogram(&deltas, &wit.planes[ids.at(A_E)], &public.exp);
        let act_idx = if blk.accuracy().is_some() { Vec::new() } else { act_indices(lay, &wit) };
        let (m_act, act_missed) = match blk.accuracy() {
            Some(data) => super::accuracy_act::histogram(sh, data, &wit.planes[ids.at(A_G8)], &wit.planes[ids.at(A_A16)])?,
            None => act_histogram(&act_idx, &wit.planes[ids.at(A_A16)], &ff.act),
        };
        // RULING CS-3 (ported from the 125M lane's stage 40, text per errata
        // K-1 / K-2 of its stage 44): the three bucket-0 paths above are ONE
        // named refusal HERE — after the three histograms, from values this
        // function already holds, and BEFORE the first draw of the `A` mask rows,
        // the `A` commitment and any absorb or challenge of this block's body.
        refuse_lookup_misses(if sh.range16() { w16_missed } else { u8_misses_of(&looked, lookup_words) }, exp_missed, act_missed)?;
        // NATIVE R9 (D30, CHECK.md B-8): at a DD profile, the score entries'
        // tuples against their rows' dictionaries — the same named refusal, its
        // own family (an admitted witness never misses: the builder writes the
        // dictionary from the public e column, B-7)
        if sh.dd_cap > 0 {
            refuse_dictionary_misses(dd_misses(lay, &wit, &public.dd_e_column(sh.dd_cap)?))?;
        }
        (m_u8, m_rng, w16_missed, m_exp, exp_missed, m_act, act_missed, deltas, act_idx)
    };
    for i in 0..U8_LEN {
        a_data[lay.a_off[ids.at(A_MU8)] + i] = Fp::new(m_u8[i]);
        a_data[lay.a_off[ids.at(A_MEXP)] + i] = Fp::new(m_exp[i]);
    }
    // ACT3 has one registered 4096-row table per public group; its support
    // is independent of the 256-entry byte/exp families. The remaining
    // committed multiplicity entries stay zero.
    for (i,&count) in m_act.iter().enumerate() {
        a_data[lay.a_off[ids.at(A_MACT)] + i]=Fp::new(count);
    }
    // W16: each range sub-plane's true rows; its padded copies stay zero
    if sh.range16() {
        let fams = sh.range_families();
        for (f, s, plane) in ids.accuracy()?.range_planes() {
            let m = &m_rng[fams.iter().position(|x| *x == f).ok_or("W16: a range sub-plane outside the shape's families")?];
            let (base, sup) = (s << sh.log_cols, super::range16::support(f, sh.log_cols));
            for i in 0..sup {
                a_data[lay.a_off[plane] + i] = Fp::new(m[base + i]);
            }
        }
    }
    ph.mark(Half::Commit, "A: exp/act indices + their two histograms", (sh.size(Dom::S) + sh.size(Dom::F)) as u64, "words");
    // FINDING F-4, injection point 1 of 2 (test builds only): one count moves
    // from a true row to the padded copy of the same row. `m` is decremented
    // as well, so the TABLE HELPER derived from it below stays consistent at
    // the true row; the padded row's helper is written at injection point 2.
    #[cfg(test)]
    if let Some((which, from, to)) = moved_multiplicity() {
        let (plane, m) = match which {
            0 => (ids.at(A_MU8), &mut m_u8),
            1 => (ids.at(A_MEXP), &mut m_exp),
            2 => (ids.at(A_MACT), &mut m_act),
            // W16 review F3 (c): `3 + j` is range sub-plane `j`, of a NARROW
            // family (one sub-plane whose histogram is its support)
            _ => {
                let (f, s, plane) = ids.accuracy()?.range_planes()[which - 3];
                assert!(s == 0 && !super::range16::full(f, sh.log_cols), "the hook moves a count of a NARROW range family only");
                let fi = sh.range_families().iter().position(|x| *x == f).ok_or("W16: a range sub-plane outside the shape's families")?;
                (plane, &mut m_rng[fi])
            }
        };
        assert!(from < m.len() && to >= m.len() && to < sh.size(Dom::Tab), "the hook moves a count outside its family's registered support");
        assert!(m[from] > 0, "the hook's true row carries no multiplicity to move");
        m[from] -= 1;
        a_data[lay.a_off[plane] + from] = Fp::new(m[from]);
        a_data[lay.a_off[plane] + to] = Fp::new(1);
    }
    // [ZK60-METAL M4d] the same draws in the same order, filled in parallel
    // (`ZkRng::fill_fp` leaves the stream where the `fp()` loop left it)
    let tag = sh.hash_tag();
    let (a, a_wide, a_root) = if super::block_compact::enabled(sh) {
        let compact = super::block_compact::Source::new(lay, a_data, false, ntt)?;
        let root = compact.root();
        (None, Some(compact), root)
    } else {
        rng.fill_fp(&mut a_data[lay.a_mask_base * n..]);
        ph.mark(Half::Commit, "A: mask + proximity rows (fresh randomness)", ((lay.a_rows - lay.a_mask_base) * n) as u64, "words");
        let mut a = pcs::commit_zk_owned_tagged(&params, a_data, ntt, &zko, rng, &tag);
        a.mask_rows = lay.a_site_rows();
        a.prox_mask_row = Some(lay.a_prox);
        let root = a.commitment().root;
        (Some(a), None, root)
    };
    // [A13] `A`'s root is absorbed by `prove_core_after_with`, right before
    // `M`'s: the mask commitment below reads no transcript, so the transcript
    // sees the same two absorbs in the same order and the generator the same
    // draws.
    // STAGE 11: row encoding and column hashing are NOT separable here. Both
    // live inside `pcs::commit_zk_owned`, which is `hashline/src/pcs.rs` — a
    // file this lane does not edit — so the enclosing call is one phase.
    // ROUND 5: counted in committed WORDS (rows x row width), and the bytes
    // of the encoded matrix the Merkle tree hashes (x the code rate)
    ph.mark_bytes(Half::Commit, "A: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)", (lay.a_rows * n) as u64, "words", 8 * (lay.a_rows * n * sh.inv_rate) as u64);
    lap(phases, tick, "witness planes + commit A");

    // ---- M: all twenty-three CFS masks, committed before any challenge ----
    let hf_h2_before = crate::zk::host_fast_hits_for_test()[crate::zk::HF_H2_PAR_MASK];
    let mc = zk::mask_commit_tagged(&lay.mask_specs(), ntt, rng, &tag);
    let hf_h2_delta = crate::zk::host_fast_hits_for_test()[crate::zk::HF_H2_PAR_MASK].saturating_sub(hf_h2_before);
    let mask_root = mc.tree.root();
    // the same: `zk::mask_commit` is `hashline/src/zk.rs`, one enclosing call
    ph.mark(Half::Commit, "M: mask commit (zk::mask_commit, ONE call)", lay.m_rows() as u64, "rows");
    lap(phases, tick, "commit M");
    let w2_timing_before = w2_timing_start.map(|(w2_hits_b0, w2_fb_b0)| {
        let w2_hits_b1 = crate::zk::host_fast_w2_hits_for_test();
        let w2_fb_b1 = crate::zk::host_fast_w2_fallbacks_for_test();
        Box::new((
            std::array::from_fn(|i| w2_hits_b1[i].saturating_sub(w2_hits_b0[i])),
            std::array::from_fn(|i| w2_fb_b1[i].saturating_sub(w2_fb_b0[i])),
        ))
    });
    Ok(CoreAhead {
        sh: sh.clone(),
        rows: (lay.a_rows, lay.h_rows, n),
        blk_at: block_at(blk),
        views_on,
        twoterm_deferred,
        params,
        zko,
        tag,
        wit,
        looked,
        built,
        lookup_words,
        m_u8,
        m_rng,
        m_exp,
        m_act,
        w16_missed,
        exp_missed,
        act_missed,
        deltas,
        act_idx,
        a,
        a_wide,
        a_root,
        mc,
        mask_root,
        hf_h2_delta,
        w2_timing_before,
    })
}

/// [HOST-FAST-W2 W2-2] Out-of-line direct `(A_S8, A_MX)` exp helper fill when
/// `deltas` was skipped under `HL_HOST_FAST_W2=1`.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn fill_exp_helpers_direct_w2(
    h_data: &mut [Fp],
    lay: &Layout,
    public: &super::AttentionPublic,
    s8: &[i64],
    mx: &[i64],
    a_e: &[i64],
    exp_missed: usize,
    alpha: Fp2,
    beta: Fp2,
    g_exp: Fp2,
) -> Result<Option<Vec<Fp2>>, String> {
    use rayon::prelude::*;
    let (sh, hids) = (lay.shape(), lay.hids());
    let tp = sh.t_pad;
    let n_rows = sh.h_pad * tp;
    let expected_len = n_rows * tp;
    let mut exp_inv_cached: Option<Vec<Fp2>> = None;
    if crate::zk::host_fast_on() {
        if exp_missed != 0 {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: exp_missed > 0");
        } else if s8.len() != expected_len || mx.len() != n_rows || a_e.len() != expected_len {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: deltas/A_E length mismatch");
        } else {
            let tv_exp = table_values_exp(public, beta, g_exp);
            match inverses(tv_exp.iter().map(|t| alpha.sub(*t)).collect()) {
                Ok(exp_inv) => {
                    let len = a_e.len();
                    let off = lay.h_off[hids.sexp()];
                    let (lo, hi) = (off.0.min(off.1), off.0.max(off.1));
                    if lo + len <= hi && hi + len <= h_data.len() {
                        let (head, tail) = h_data.split_at_mut(hi);
                        let (first, second) = (&mut head[lo..lo + len], &mut tail[..len]);
                        let (re, im) = if off.0 <= off.1 { (first, second) } else { (second, first) };
                        let head_len = tp * tp;
                        let fill_head = |h: usize, r_h: &mut [Fp], m_h: &mut [Fp]| {
                            let h_row = h * tp;
                            for t in 0..tp {
                                let ht = h_row + t;
                                let m_ht = mx[ht];
                                let row_off = t * tp;
                                let s_row = &s8[ht * tp..(ht + 1) * tp];
                                let rr = &mut r_h[row_off..row_off + tp];
                                let rm = &mut m_h[row_off..row_off + tp];
                                for j in 0..=t {
                                    let d = m_ht.wrapping_sub(s_row[j]);
                                    let v = exp_inv[d as usize];
                                    rr[j] = v.c0;
                                    rm[j] = v.c1;
                                }
                                if t + 1 < tp {
                                    let d_mask = m_ht.wrapping_sub(MASK_SCORE);
                                    let v = exp_inv[d_mask as usize];
                                    rr[t + 1..tp].fill(v.c0);
                                    rm[t + 1..tp].fill(v.c1);
                                }
                            }
                        };
                        if len >= WRITE_H_PAR_MIN && sh.h_pad > 1 {
                            re.par_chunks_mut(head_len)
                                .zip(im.par_chunks_mut(head_len))
                                .enumerate()
                                .for_each(|(h, (r_h, m_h))| fill_head(h, r_h, m_h));
                        } else {
                            for (h, (r_h, m_h)) in re.chunks_mut(head_len).zip(im.chunks_mut(head_len)).enumerate() {
                                fill_head(h, r_h, m_h);
                            }
                        }
                        crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_TWOTERM_EXP);
                        exp_inv_cached = Some(exp_inv);
                        crate::zk::record_host_fast_hit(crate::zk::HF_H1_INV_TBL);
                    } else {
                        crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: sexp slice bounds");
                    }
                }
                Err(_) => {
                    crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: zero table denominator");
                }
            }
        }
    }
    if exp_inv_cached.is_none() {
        let reconstructed: Vec<i64> = (0..expected_len)
            .map(|x| {
                let (ht, j) = (x / tp, x % tp);
                let masked = if j <= ht % tp { s8[x] } else { MASK_SCORE };
                mx[ht].wrapping_sub(masked)
            })
            .collect();
        let exp_den = reconstructed
            .par_iter()
            .zip(a_e.par_iter())
            .map(|(d, e)| alpha.sub(Fp2::from_i64(*d).add(beta.mul(Fp2::from_i64(*e))).add(g_exp)))
            .collect();
        write_h(h_data, lay.h_off[hids.sexp()], &inverses(exp_den)?);
    }
    Ok(exp_inv_cached)
}

/// [HOST-FAST H1] Fill `sexp` helpers in `h_data` using pre-inverted 256-row
/// exp table denominators when `HL_HOST_FAST=1` and `exp_missed == 0`,
/// returning the cached table inverses for `gexp` reuse. Any miss, bounds
/// mismatch, or zero table denominator falls back to the exact baseline path
/// and increments `HF_FB_H1_EXP`.
#[allow(clippy::too_many_arguments)]
fn fill_exp_helpers(
    h_data: &mut [Fp],
    lay: &Layout,
    public: &super::AttentionPublic,
    deltas: &[i64],
    a_e: &[i64],
    exp_missed: usize,
    alpha: Fp2,
    beta: Fp2,
    g_exp: Fp2,
) -> Result<Option<Vec<Fp2>>, String> {
    use rayon::prelude::*;
    let hids = lay.hids();
    let mut exp_inv_cached: Option<Vec<Fp2>> = None;
    if crate::zk::host_fast_on() {
        if exp_missed != 0 {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: exp_missed > 0");
        } else if deltas.len() != a_e.len() {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: deltas/A_E length mismatch");
        } else {
            let tv_exp = table_values_exp(public, beta, g_exp);
            match inverses(tv_exp.iter().map(|t| alpha.sub(*t)).collect()) {
                Ok(exp_inv) => {
                    let len = a_e.len();
                    let off = lay.h_off[hids.sexp()];
                    let (lo, hi) = (off.0.min(off.1), off.0.max(off.1));
                    if lo + len <= hi && hi + len <= h_data.len() {
                        let (head, tail) = h_data.split_at_mut(hi);
                        let (first, second) = (&mut head[lo..lo + len], &mut tail[..len]);
                        let (re, im) = if off.0 <= off.1 { (first, second) } else { (second, first) };
                        if len >= WRITE_H_PAR_MIN {
                            re.par_chunks_mut(HELPER_CHUNK)
                                .zip(im.par_chunks_mut(HELPER_CHUNK))
                                .zip(deltas.par_chunks(HELPER_CHUNK))
                                .for_each(|((r, m), ds)| {
                                    for ((r, m), &d) in r.iter_mut().zip(m.iter_mut()).zip(ds.iter()) {
                                        let v = exp_inv[d as usize];
                                        *r = v.c0;
                                        *m = v.c1;
                                    }
                                });
                        } else {
                            for ((r, m), &d) in re.iter_mut().zip(im.iter_mut()).zip(deltas.iter()) {
                                let v = exp_inv[d as usize];
                                *r = v.c0;
                                *m = v.c1;
                            }
                        }
                        exp_inv_cached = Some(exp_inv);
                        crate::zk::record_host_fast_hit(crate::zk::HF_H1_INV_TBL);
                    } else {
                        crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: sexp slice bounds");
                    }
                }
                Err(_) => {
                    crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_EXP, "H1 exp: zero table denominator");
                }
            }
        }
    }
    if exp_inv_cached.is_none() {
        let exp_den = deltas
            .par_iter()
            .zip(a_e.par_iter())
            .map(|(d, e)| alpha.sub(Fp2::from_i64(*d).add(beta.mul(Fp2::from_i64(*e))).add(g_exp)))
            .collect();
        write_h(h_data, lay.h_off[hids.sexp()], &inverses(exp_den)?);
    }
    Ok(exp_inv_cached)
}

/// [HOST-FAST H1] Fill `fact` helpers in `h_data` using pre-inverted active
/// ACT table denominators when `HL_HOST_FAST=1` and `act_missed == 0`,
/// returning the cached table inverses for `gact` reuse. Any miss, error, or
/// zero table denominator falls back to the exact baseline path and increments
/// `HF_FB_H1_ACT`.
#[allow(clippy::too_many_arguments)]
fn fill_act_helpers(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    gates: &[i64],
    outputs: &[i64],
    act_idx: &[i64],
    act_missed: usize,
    h_data: &mut [Fp],
    alpha: Fp2,
    beta: Fp2,
    g_act: Fp2,
) -> Result<Option<Vec<Fp2>>, String> {
    use rayon::prelude::*;
    let hids = lay.hids();
    let ff = blk.feed_forward();
    let mut act_inv_cached: Option<Vec<Fp2>> = None;
    if crate::zk::host_fast_on() {
        if act_missed != 0 {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: act_missed > 0");
        } else if let Some(data) = blk.accuracy() {
            match super::accuracy_act::table(data, sh.size(Dom::Tab), beta, g_act) {
                Ok(act_tbl) => match inverses(act_tbl.compressed[..act_tbl.entries].iter().map(|t| alpha.sub(*t)).collect()) {
                    Ok(act_inv) => {
                        let len = gates.len();
                        let off = lay.h_off[hids.fact()];
                        let (lo, hi) = (off.0.min(off.1), off.0.max(off.1));
                        if lo + len <= hi && hi + len <= h_data.len() {
                            let (head, tail) = h_data.split_at_mut(hi);
                            let (first, second) = (&mut head[lo..lo + len], &mut tail[..len]);
                            let (re, im) = if off.0 <= off.1 { (first, second) } else { (second, first) };
                            if super::accuracy_act::write_helpers_from_inv(sh, data, gates, outputs, &act_inv, re, im).is_ok() {
                                act_inv_cached = Some(act_inv);
                                crate::zk::record_host_fast_hit(crate::zk::HF_H1_INV_TBL);
                            } else {
                                crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: write_helpers_from_inv err");
                            }
                        } else {
                            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: fact slice bounds");
                        }
                    }
                    Err(_) => {
                        crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: zero table denominator");
                    }
                },
                Err(_) => {
                    crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: accuracy_act::table err");
                }
            }
        } else if act_idx.len() == outputs.len() {
            let tv_act = table_values_act(ff, beta, g_act);
            match inverses(tv_act.iter().map(|t| alpha.sub(*t)).collect()) {
                Ok(act_inv) => {
                    let len = act_idx.len();
                    let off = lay.h_off[hids.fact()];
                    let (lo, hi) = (off.0.min(off.1), off.0.max(off.1));
                    if lo + len <= hi && hi + len <= h_data.len() {
                        let (head, tail) = h_data.split_at_mut(hi);
                        let (first, second) = (&mut head[lo..lo + len], &mut tail[..len]);
                        let (re, im) = if off.0 <= off.1 { (first, second) } else { (second, first) };
                        if len >= WRITE_H_PAR_MIN {
                            re.par_chunks_mut(HELPER_CHUNK)
                                .zip(im.par_chunks_mut(HELPER_CHUNK))
                                .zip(act_idx.par_chunks(HELPER_CHUNK))
                                .for_each(|((r, m), idx)| {
                                    for ((r, m), &k) in r.iter_mut().zip(m.iter_mut()).zip(idx.iter()) {
                                        let v = act_inv[k as usize];
                                        *r = v.c0;
                                        *m = v.c1;
                                    }
                                });
                        } else {
                            for ((r, m), &k) in re.iter_mut().zip(im.iter_mut()).zip(act_idx.iter()) {
                                let v = act_inv[k as usize];
                                *r = v.c0;
                                *m = v.c1;
                            }
                        }
                        act_inv_cached = Some(act_inv);
                        crate::zk::record_host_fast_hit(crate::zk::HF_H1_INV_TBL);
                    } else {
                        crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: legacy fact slice bounds");
                    }
                }
                Err(_) => {
                    crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: zero legacy table denominator");
                }
            }
        } else {
            crate::zk::record_host_fast_fallback(crate::zk::HF_FB_H1_ACT, "H1 act: act_idx/A_A16 length mismatch");
        }
    }
    if act_inv_cached.is_none() {
        let act_den = match blk.accuracy() {
            // [ZK60-METAL M15] fused: one pass over the rows, no per-element
            // divisions, no intermediate vector (`accuracy_act::denominators`)
            Some(data) => super::accuracy_act::denominators(sh, data, gates, outputs, alpha, beta, g_act)?,
            None => act_idx
                .par_iter()
                .zip(outputs.par_iter())
                .map(|(i, a)| alpha.sub(Fp2::from_i64(*i).add(beta.mul(Fp2::from_i64(*a))).add(g_act)))
                .collect(),
        };
        write_h(h_data, lay.h_off[hids.fact()], &inverses(act_den)?);
    }
    Ok(act_inv_cached)
}

/// [HOST-FAST-W2 W2-3] Out-of-line flat `&[Fp2]` W16 helper fill over [`LookedColW2`].
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn try_write_helpers_w16_flat(
    sh: &Shape,
    lay: &Layout,
    wit: &Witness,
    built: &[(Dom, Vec<Option<Vec<i64>>>)],
    w16_missed: usize,
    alpha: Fp2,
    g_u8: Fp2,
    h_data: &mut [Fp],
) -> Result<Option<(Vec<Fp2>, Vec<(u32, Fp2, Vec<Fp2>)>)>, String> {
    if w16_missed != 0 {
        crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_FLAT_W16, "W2-3 flat_w16: w16_missed > 0");
        return Ok(None);
    }
    let Some(u8_f) = super::range16::denominator_inverses_flat(8, alpha, g_u8) else {
        crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_FLAT_W16, "W2-3 flat_w16: zero u8 denominator");
        return Ok(None);
    };
    let mut ftabs = Vec::with_capacity(sh.range_families().len());
    for f in sh.range_families() {
        let g = super::range16::g_range(g_u8, f.width);
        match super::range16::denominator_inverses_flat(f.width, alpha, g) {
            Some(inv) => ftabs.push((f.width, g, inv)),
            None => {
                crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_FLAT_W16, "W2-3 flat_w16: zero range denominator");
                return Ok(None);
            }
        }
    }
    let views: Vec<(Dom, Vec<LookedColW2<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols_w2(lay, wit, *d, b))).collect();
    let mut fjobs: Vec<FlatHelperJobCols<'_>> = Vec::new();
    for (dom, cols) in &views {
        let tags: Vec<LkTag> = lay.lookups(*dom).iter().map(|l| l.tag).collect();
        let (first, count) = lay.helpers(*dom);
        for k in 0..count {
            let b = match cols.get(2 * k + 1) {
                Some(c) => Some(flat_tagged_col(*c, tags[2 * k + 1], &u8_f, &ftabs)?),
                None => None,
            };
            fjobs.push(FlatHelperJobCols {
                off: lay.h_off[first + k],
                a: flat_tagged_col(cols[2 * k], tags[2 * k], &u8_f, &ftabs)?,
                b,
            });
        }
    }
    if write_helpers_w16_cols_flat(h_data, &fjobs)? {
        crate::zk::record_host_fast_w2_hit(crate::zk::HF_W2_FLAT_W16);
        Ok(Some((u8_f, ftabs)))
    } else {
        crate::zk::record_host_fast_w2_fallback(crate::zk::HF_W2_FB_FLAT_W16, "W2-3 flat_w16: out-of-range word");
        Ok(None)
    }
}

#[cold]
#[inline(never)]
fn log_w2_timing(w2_hits_start: [u64; 10], w2_fb_start: [u64; 5], before: Option<&([u64; 10], [u64; 5])>) {
    let w2_hits_end = crate::zk::host_fast_w2_hits_for_test();
    let w2_fb_end = crate::zk::host_fast_w2_fallbacks_for_test();
    let (bh, bf) = before.copied().unwrap_or(([0; 10], [0; 5]));
    let hd: [u64; 10] = std::array::from_fn(|i| w2_hits_end[i].saturating_sub(w2_hits_start[i]).saturating_add(bh[i]));
    let fd: [u64; 5] = std::array::from_fn(|i| w2_fb_end[i].saturating_sub(w2_fb_start[i]).saturating_add(bf[i]));
    eprintln!(
        "[ZK60-HOST-FAST-W2] block hits=s:{},te:{},fw:{},ad:{},pc:{},rg:{},ft:{},pr:{},po:{},me:{} fallbacks=s:{},fw:{},pc:{},rg:{},pr:{}",
        hd[0], hd[1], hd[2], hd[3], hd[4], hd[5], hd[6], hd[7], hd[8], hd[9],
        fd[0], fd[1], fd[2], fd[3], fd[4],
    );
}

/// **[A13] THE REST OF [`prove_core_with`], from its first transcript use.**
/// The two roots the before-challenge part made are absorbed here, `A`'s then
/// `M`'s (the order and bytes `prove_core` has always absorbed), and only then
/// is anything squeezed. `ahead` must be the state [`prove_core_before_with`]
/// returned for this very block object, shape and layout, with `rng` the
/// generator it drew from (and nothing drawn from it since); any other state
/// is refused before anything is absorbed.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_core_after_with(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    ahead: CoreAhead,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
) -> Result<CoreProof, String> {
    prove_core_after_inner(sh, lay, blk, ahead, io_data, ntt, rng, tr, ph, phases, tick, hints, None)
}

fn prove_core_after_inner(
    sh: &Shape,
    lay: &Layout,
    blk: &BlockPublic,
    ahead: CoreAhead,
    io_data: [&[Fp]; 2],
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    ph: &mut timing::Phases,
    phases: &mut Vec<(&'static str, f64)>,
    tick: &mut std::time::Instant,
    hints: CoreHints<'_, '_>,
    joint: Option<&mut super::joint_boundary::StageIo<'_, '_>>,
) -> Result<CoreProof, String> {
    if let Some(io) = joint.as_deref() {
        let w = io.width();
        if !super::block_compact::revision2(sh)
            || (io.handles(super::joint_boundary::Lane::In) && io_data[0].len() != w)
            || (io.handles(super::joint_boundary::Lane::Out) && io_data[1].len() != w)
        {
            return Err("joint boundary: expected compact block and bare planes on joint lanes".into());
        }
    }
    let CoreAhead {
        sh: made_for,
        rows,
        blk_at,
        views_on,
        twoterm_deferred,
        params,
        zko,
        tag,
        wit,
        looked,
        mut built,
        lookup_words,
        m_u8,
        m_rng,
        m_exp,
        m_act,
        w16_missed,
        exp_missed,
        act_missed,
        deltas,
        act_idx,
        a,
        mut a_wide,
        a_root,
        mc,
        mask_root,
        hf_h2_delta,
        w2_timing_before,
    } = ahead;
    if made_for != *sh || rows != (lay.a_rows, lay.h_rows, lay.n()) {
        return Err("private block: the before-challenge state was made for another shape or layout".into());
    }
    if blk_at != block_at(blk) {
        return Err("private block: the before-challenge state was made for another block".into());
    }
    #[cfg(feature = "b6b-core-probe")]
    let mut probe_prefix = (super::block_compact::enabled(sh) && std::env::var_os("HL_B6B_CORE_PROBE").is_some())
        .then(|| Transcript::clone_state(tr));
    let hf_hits_start = crate::zk::host_fast_hits_for_test();
    let hf_fb_start = crate::zk::host_fast_fallbacks_for_test();
    let w2_timing_after = if crate::zk::host_fast_w2_on() && crate::zk::host_fast_timing_on() {
        Some((crate::zk::host_fast_w2_hits_for_test(), crate::zk::host_fast_w2_fallbacks_for_test()))
    } else {
        None
    };
    let (public, ff) = (blk.attention(), blk.feed_forward());
    let (ids, hids, n) = (lay.ids(), lay.hids(), lay.n());
    // ---- the first transcript use: the A root, then the M root ----
    super::block_compact::absorb_source(lay, false, &a_root, tr)?;
    tr.absorb(b"M", &mask_root);

    // ---- LogUp challenges, helpers, table helpers, the zero-sum pair, commit H ----
    let beta = tr.challenge_fp2();
    let gamma = tr.challenge_fp2();
    let alpha = tr.challenge_fp2();
    let g_u8 = gamma.mul_base(Fp::new(TAG_U8));
    let g_exp = gamma.mul_base(Fp::new(TAG_EXP));
    let g_act = gamma.mul_base(Fp::new(TAG_ACT));
    let mut h_data = if super::block_compact::revision2(sh) {
        let cap = super::block_compact::source_capacity_words(lay, true)?;
        let len = lay.h_mask_base * n;
        if cap < len {
            return Err("B6b /2 H capacity smaller than data words".into());
        }
        let mut v = Vec::with_capacity(cap);
        v.resize(len, Fp::ZERO);
        v
    } else {
        vec![Fp::ZERO; lay.h_rows * n]
    };
    // W16 (D54): each looked column folds its own family's tag, with that
    // family's inverse table (2^w denominators, inverted once per proof).
    // [A18] `HL_A18_TABINV`: the families' tables are read again by the range
    // table helpers below instead of inverting their denominators a second time
    // (so they are kept to the end of the table helpers).
    // [HOST-FAST-W2 W2-3] Under `HL_HOST_FAST_W2=1` with W16 views and
    // `w16_missed == 0`, try flat `&[Fp2]` tables and zero-copy
    // `write_helpers_w16_cols_flat`; on ANY zero denominator or miss, record
    // `HF_W2_FB_FLAT_W16` and fall back to exact baseline.
    let tab_on = tabinv_on();
    let mut flat_u8_inv: Option<Vec<Fp2>> = None;
    let mut flat_tabs: Vec<(u32, Fp2, Vec<Fp2>)> = Vec::new();
    let mut w16_done_flat = false;
    if crate::zk::host_fast_w2_on() && sh.range16() && views_on {
        if let Some((u8_f, ftabs)) = try_write_helpers_w16_flat(sh, lay, &wit, &built, w16_missed, alpha, g_u8, &mut h_data)? {
            flat_u8_inv = Some(u8_f);
            flat_tabs = ftabs;
            w16_done_flat = true;
        }
    }
    let tabs: Vec<(u32, Fp2, Vec<Option<Fp2>>)> = if !w16_done_flat {
        if twoterm_deferred {
            ensure_twoterm_built(lay, &wit, &mut built);
        }
        // [A17] the views again, over the same witness and built columns
        let views: Vec<(Dom, Vec<LookedCol<'_>>)> = built.iter().map(|(d, b)| (*d, looked_cols(lay, &wit, *d, b))).collect();
        // **STAGE 28.** The 256 byte-table denominators, inverted once for the
        // whole of `H`: what was an element-wise batch inversion over every looked
        // word is a table build plus one indexed lookup per word. Same words, same
        // refusal (see [`helper_inverses_u8`]).
        let u8_inv = u8_denominator_inverses(alpha, g_u8);
        let tabs: Vec<(u32, Fp2, Vec<Option<Fp2>>)> = if sh.range16() {
            sh.range_families()
                .iter()
                .map(|f| {
                    let g = super::range16::g_range(g_u8, f.width);
                    (f.width, g, super::range16::denominator_inverses(f.width, alpha, g))
                })
                .collect()
        } else {
            Vec::new()
        };
        if sh.range16() {
            if views_on {
                // [A17] the same jobs over the views
                let mut wjobs: Vec<HelperJobCols<'_>> = Vec::new();
                for (dom, cols) in &views {
                    let tags: Vec<LkTag> = lay.lookups(*dom).iter().map(|l| l.tag).collect();
                    let (first, count) = lay.helpers(*dom);
                    for k in 0..count {
                        let b = match cols.get(2 * k + 1) {
                            Some(c) => Some(tagged_col(*c, tags[2 * k + 1], g_u8, &u8_inv, &tabs)?),
                            None => None,
                        };
                        wjobs.push(HelperJobCols { off: lay.h_off[first + k], a: tagged_col(cols[2 * k], tags[2 * k], g_u8, &u8_inv, &tabs)?, b });
                    }
                }
                write_helpers_w16_cols(&mut h_data, &wjobs, alpha)?;
            } else {
                let mut wjobs: Vec<HelperJobW16<'_>> = Vec::new();
                for (dom, cols) in &looked {
                    let tags: Vec<LkTag> = lay.lookups(*dom).iter().map(|l| l.tag).collect();
                    let (first, count) = lay.helpers(*dom);
                    for k in 0..count {
                        let b = match cols.get(2 * k + 1) {
                            Some(c) => Some(tagged_column(c, tags[2 * k + 1], g_u8, &u8_inv, &tabs)?),
                            None => None,
                        };
                        wjobs.push(HelperJobW16 { off: lay.h_off[first + k], a: tagged_column(&cols[2 * k], tags[2 * k], g_u8, &u8_inv, &tabs)?, b });
                    }
                }
                write_helpers_w16(&mut h_data, &wjobs, alpha)?;
            }
        }
        let mut jobs: Vec<HelperJob<'_>> = Vec::new();
        for (dom, cols) in looked.iter().filter(|_| !sh.range16()) {
            let (first, count) = lay.helpers(*dom);
            // **STAGE 28.** A helper column is the sum of the inverses of at most
            // TWO looked columns, so it is built and written one helper at a time
            // instead of inverting every column of the domain into its own vector
            // first: the same words, in the same place, without the domain-wide
            // intermediate (789 MB of looked words at the 125M shape had a second
            // copy in `Fp2` beside them). Columns are still visited in index
            // order, so a refusal is still the lowest-indexed column's.
            for k in 0..count {
                // [ZK60-METAL M4c] straight into `H`'s re/im rows: the words
                // `helper_pair_inverses_u8` / `helper_inverses_u8` build, in the
                // places `write_h` puts them, without the column-sized temporary
                // and its single-threaded copy (same words, same refusal).
                // [M4d] collected here and written in ONE parallel region below
                jobs.push(HelperJob { off: lay.h_off[first + k], a: &cols[2 * k], b: cols.get(2 * k + 1).map(|c| c.as_slice()) });
            }
        }
        if !sh.range16() {
            write_helpers_u8(&mut h_data, &jobs, alpha, g_u8, &u8_inv)?;
        }
        drop(jobs);
        tabs
    } else {
        Vec::new()
    };
    ph.mark_bytes(Half::Commit, "H: LogUp helper inverses (six lookup domains)", lookup_words, "words", 16 * lookup_words);
    // [M4h] / [HOST-FAST H1] / [HOST-FAST-W2 W2-2] exp and activation helpers
    let exp_inv_cached = if deltas.is_empty() && sh.size(Dom::S) > 0 {
        fill_exp_helpers_direct_w2(
            &mut h_data,
            lay,
            public,
            &wit.planes[ids.at(A_S8)],
            &wit.planes[ids.at(A_MX)],
            &wit.planes[ids.at(A_E)],
            exp_missed,
            alpha,
            beta,
            g_exp,
        )?
    } else {
        fill_exp_helpers(
            &mut h_data,
            lay,
            public,
            &deltas,
            &wit.planes[ids.at(A_E)],
            exp_missed,
            alpha,
            beta,
            g_exp,
        )?
    };
    let act_inv_cached = fill_act_helpers(
        sh,
        lay,
        blk,
        &wit.planes[ids.at(A_G8)],
        &wit.planes[ids.at(A_A16)],
        &act_idx,
        act_missed,
        &mut h_data,
        alpha,
        beta,
        g_act,
    )?;
    ph.mark_bytes(Half::Commit, "H: exp + activation helper inverses", (sh.size(Dom::S) + sh.size(Dom::F)) as u64, "words", 16 * (sh.size(Dom::S) + sh.size(Dom::F)) as u64);
    // **NATIVE R9 (D30): the dictionary's two LogUp columns.** The score
    // entry's single tuple helper `1 / (alpha - (gamma TAG_DD + Sum + beta
    // mask E + beta^2 P))`, and the TABLE helper `M_dd / (alpha - (gamma
    // TAG_DD + Sum + beta e + beta^2 P_dict))` at every dictionary slot. D30
    // condition 4 / CHECK.md P-4: the prover inverts EVERY slot's denominator
    // on every attempt — unused and padding slots included, before any
    // multiplicity enters — so whether a zero denominator refuses the attempt
    // depends on the hidden data only through the set of table values.
    if sh.dd_cap > 0 {
        let g_dd = gamma.mul_base(Fp::new(TAG_DD));
        let ecol = public.dd_e_column(sh.dd_cap)?;
        // D66(3): refuse on the challenges alone, before any private tuple is inverted.
        // The bounds the check assumes hold for every admissible witness (the builders
        // refuse P > 2^F_P; Sum is at most t_pad exp-table entries), and are re-checked
        // here defensively.
        let s_max = dd_sum_bound(sh.t_pad, &public.exp);
        {
            let (sum, p, pd) = (&wit.planes[ids.at(A_SUM)], &wit.planes[ids.at(A_P)], &wit.planes[ids.pdict()]);
            let outside = |v: &i64, max: u64| *v < 0 || *v as u64 > max;
            if sum.iter().any(|v| outside(v, s_max)) || p.iter().chain(pd.iter()).any(|v| outside(v, DD_P_MAX)) {
                return Err("private block: a dictionary tuple lies outside its public bounds".into());
            }
        }
        dd_challenge_refusal(alpha, beta, g_dd, &ecol, s_max, DD_P_MAX)?;
        let (tq, tt) = dd_tuples(lay, &wit, &ecol, beta, g_dd);
        write_h(&mut h_data, lay.h_off[hids.stuple()], &inverses(tq.iter().map(|q| alpha.sub(*q)).collect())?);
        let inv = inverses(tt.iter().map(|q| alpha.sub(*q)).collect())?;
        #[allow(unused_mut)]
        let mut m: Vec<i64> = wit.planes[ids.mdd()].clone();
        // CHECK.md D-8, TEST BUILDS ONLY: a prover whose multiplicities are
        // chosen AFTER alpha (one count moved) while `A` holds the honest ones
        #[cfg(test)]
        if let Some((from, to)) = dd_moved_multiplicity() {
            m[from] -= 1;
            m[to] += 1;
        }
        let col: Vec<Fp2> = inv.iter().zip(m.iter()).map(|(x, c)| x.mul_base(Fp::from_i64(*c))).collect();
        write_h(&mut h_data, lay.h_off[hids.gdd()], &col);
        ph.mark_bytes(Half::Commit, "H: dictionary tuple + table helpers (every slot inverted)", (sh.size(Dom::S) + sh.size(Dom::Dd)) as u64, "words", 16 * (sh.size(Dom::S) + sh.size(Dom::Dd)) as u64);
    }
    // ---- STEP S2 (C-11): the prover's four transient buffers die HERE ----
    // The two lines above are the LAST reads of the witness planes and of
    // `looked`; the memo's earlier proposal to drop them at the histogram loop
    // is wrong, because `lookup_values`, `exp_deltas`, `act_indices` and the
    // two `A_E` / `A_A16` denominators all read the planes after it, and the
    // helper columns above read `looked`. Releasing them before the three
    // table helpers, the `H` commitment and the twenty-three slots is the
    // difference between an 11.0 GiB and a 9.6 GiB modelled peak at the 125M
    // shape (memo section 7.1), where the planes are 711 MB, `looked` 789 MB,
    // `deltas` 33.6 MB and `act_idx` 8.4 MB. At the toy the four are about
    // 2 MB, which is why nobody has had a reason to do it before.
    //
    // A drop that is too EARLY is a compile error here, not a silent bug: the
    // buffers are moved, so any later read fails to build. That is a stronger
    // guarantee than the acceptance test the memo asks for, and it is why this
    // step takes the witness by value rather than by reference.
    if crate::zk::host_fast_async_drop_on() {
        async_drop_boxed(Box::new((looked, built, wit, deltas, act_idx)));
    } else {
        drop(looked);
        drop(built);
        drop(wit);
        drop(deltas);
        drop(act_idx);
    }
    // what the S2 drops cost in time (at 125M they release about 1.5 GB)
    ph.mark(Half::Commit, "H: release the four witness buffers (S2 drops)", 0, "-");
    let [gu8, gexp, gact] = hids.table_helpers();
    // [A18] the legacy activation table is periodic (`table_values_act_at`); an
    // accuracy profile's (`accuracy_act::table`) is not
    let act_periodic = blk.accuracy().is_none();
    let act_table = if act_inv_cached.is_some() {
        Vec::new()
    } else {
        match blk.accuracy() {
            Some(data) => {
                let table = super::accuracy_act::table(data, sh.size(Dom::Tab), beta, g_act)?;
                table.compressed[..table.entries].to_vec()
            }
            None => table_values_act(ff, beta, g_act),
        }
    };
    let gu8_tv = if flat_u8_inv.is_some() { None } else { Some(table_values_u8(g_u8)) };
    for (plane, cached, tv, m, periodic) in [
        (gu8, flat_u8_inv, gu8_tv, &m_u8, true),
        (gexp, exp_inv_cached, None, &m_exp, true),
        (gact, act_inv_cached, Some(act_table), &m_act, act_periodic),
    ] {
        // [HOST-FAST H1 / W2-3] reuse pre-inverted table denominators when available
        let col: Vec<Fp2> = if let Some(inv) = cached {
            inv.iter().zip(m.iter()).map(|(x, c)| x.mul_base(Fp::new(*c))).collect()
        } else {
            let tv = match tv {
                Some(v) => v,
                None => table_values_exp(public, beta, g_exp),
            };
            // [A18] `HL_A18_TABINV`: [`table_helper`] (the same words, the same refusal)
            if tab_on {
                table_helper(&tv, m, alpha, periodic)?
            } else {
                let inv = inverses(tv.iter().map(|t| alpha.sub(*t)).collect())?;
                inv.iter().zip(m.iter()).map(|(x, c)| x.mul_base(Fp::new(*c))).collect()
            }
        };
        write_h(&mut h_data, lay.h_off[plane], &col);
    }
    // W16 (D54): one table helper per range sub-plane, `m / (alpha - t)` on
    // its true rows and zero on its padded copies (whose multiplicity is zero);
    // every entry's denominator is inverted, padded copies included, as the
    // three tables' are
    if sh.range16() {
        let fams = sh.range_families();
        let rh: Vec<usize> = hids.range_helpers().collect();
        for (j, (f, s, _)) in ids.accuracy()?.range_planes().into_iter().enumerate() {
            let m = &m_rng[fams.iter().position(|x| *x == f).ok_or("W16: a range sub-plane outside the shape's families")?];
            let (base, sup) = (s << sh.log_cols, super::range16::support(f, sh.log_cols));
            // [A18] `HL_A18_TABINV` / [W2-3]: the family's inverse table already holds
            // every entry's inverse (the same words, the same refusal)
            let read = if tab_on {
                if w16_done_flat {
                    flat_tabs
                        .iter()
                        .find(|t| t.0 == f.width)
                        .and_then(|t| range_table_helper_flat(f, s, sh.log_cols, &t.2, m, base, sup))
                        .map(Ok)
                } else {
                    tabs.iter().find(|t| t.0 == f.width).and_then(|t| range_table_helper(f, s, sh.log_cols, &t.2, m, base, sup))
                }
            } else {
                None
            };
            let col: Vec<Fp2> = match read {
                Some(col) => col?,
                None => {
                    let tv = super::range16::table_column(f, s, sh.log_cols, super::range16::g_range(g_u8, f.width));
                    let inv = inverses(tv.iter().map(|t| alpha.sub(*t)).collect())?;
                    inv.iter().enumerate().map(|(i, x)| if i < sup { x.mul_base(Fp::new(m[base + i])) } else { Fp2::ZERO }).collect()
                }
            };
            write_h(&mut h_data, lay.h_off[rh[j]], &col);
        }
    }
    ph.mark(Half::Commit, "H: the three table helpers", 3 * sh.size(Dom::Tab) as u64, "words");
    // FINDING F-4, injection point 2 of 2 (test builds only): the padded row
    // the count moved to now needs its own helper `1 / (alpha - value)`, and
    // the padded value is the true row's by the P-3 lift's own construction.
    // With it written, the value-0 LogUp identity and all three `SC_TAB`
    // product relations hold, and only the pad-zero term can object.
    #[cfg(test)]
    if let Some((which, from, to)) = moved_multiplicity() {
        let tab_len = sh.size(Dom::Tab);
        let (plane, tv) = match which {
            0 => (gu8, super::argument::table_values_u8_at(tab_len, g_u8)),
            1 => (gexp, super::argument::table_values_exp_at(tab_len, public, beta, g_exp)),
            2 => (gact,match blk.accuracy() {
                Some(data)=>super::accuracy_act::table(data,tab_len,beta,g_act)?.compressed,
                None=>super::argument::table_values_act_at(tab_len,ff,beta,g_act),
            }),
            // W16 review F3 (c): the range sub-plane's own table helper and column
            _ => {
                let (f, s, _) = ids.accuracy()?.range_planes()[which - 3];
                let helper = hids.range_helpers().nth(which - 3).ok_or("W16: a range sub-plane without its table helper")?;
                (helper, super::range16::table_column(f, s, sh.log_cols, super::range16::g_range(g_u8, f.width)))
            }
        };
        assert_eq!(tv[to], tv[from], "the padded row does not repeat its true row");
        let val = inverses(vec![alpha.sub(tv[to])])?[0];
        let off = lay.h_off[plane];
        write_h(&mut h_data, (off.0 + to, off.1 + to), &[val]);
    }
    // [ZK60-METAL M4d] the same draws in the same order as the `fp()` loops:
    // every mask row first, then each zero-sum row's first `n - 1` words
    if !super::block_compact::enabled(sh) { rng.fill_fp(&mut h_data[lay.h_mask_base * n..]); }
    for r in lay.h_u_rows() {
        let row = &mut h_data[r * n..(r + 1) * n];
        rng.fill_fp(&mut row[..n - 1]);
        let sum = row[..n - 1].iter().fold(Fp::ZERO, |s, v| s.add(*v));
        row[n - 1] = sum.neg();
    }
    ph.mark(Half::Commit, "H: mask rows + the zero-sum rows", ((lay.h_rows - lay.h_mask_base) * n) as u64, "words");
    let (h, mut h_wide, h_root) = if super::block_compact::enabled(sh) {
        let compact = super::block_compact::Source::new(lay, h_data, true, ntt)?;
        let root = compact.root();
        (None, Some(compact), root)
    } else {
        let mut h = pcs::commit_zk_owned_tagged(&params, h_data, ntt, &zko, rng, &tag);
        h.mask_rows = lay.h_site_rows().into_iter().chain(lay.h_u_rows()).collect();
        h.prox_mask_row = Some(lay.h_prox);
        let root = h.commitment().root;
        (Some(h), None, root)
    };
    super::block_compact::absorb_source(lay, true, &h_root, tr)?;
    ph.mark_bytes(Half::Commit, "H: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)", (lay.h_rows * n) as u64, "words", 8 * (lay.h_rows * n * sh.inv_rate) as u64);
    lap(phases, tick, "LogUp helpers + commit H");

    // ---- the twenty-three slots ----
    let g_dd = gamma.mul_base(Fp::new(TAG_DD));
    let ctx = Ctx { accuracy:blk.accuracy(), lay, public, ff, alpha, beta, g_u8, g_exp, g_act, g_dd };
    let aw = if let Some(c) = &a_wide { c.data_words() } else { &a.as_ref().ok_or("missing A commitment")?.data };
    let hw = if let Some(c) = &h_wide { c.data_words() } else { &h.as_ref().ok_or("missing H commitment")?.data };
    let pd = ProverData { data: [aw, hw, io_data[0], io_data[1]], masks: &mc.masks };
    let mut side = Side::Prove { pd, out: Vec::new() };
    let acc = {
        // [A12] the device slots' table kernels read A's and H's rows from the
        // commitments' own device copies while the slots run (no byte changes:
        // the same words, `argument::resident_rows`)
        #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
        let _resident = a.as_ref().zip(h.as_ref()).map(|(a,h)| super::argument::resident_rows(a,h));
        // Borrow the exact ProverData slices. /2's one-use masks are separate
        // and are not reconstituted or uploaded by this residency lease.
        #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
        let _compact_resident = if a_wide.is_some() && h_wide.is_some() {
            super::argument::resident_compact_rows(aw, hw)?
        } else { None };
        // [A18] `HL_A18_REGISTRY`: the preflight's record (when it is for this
        // very block's accuracy data at this shape) stands in for `define`'s
        // per-slot registry re-check
        let checked = hints.checked.filter(|_| registry_record_on());
        if super::block_compact::revision2(sh) {
            let a = a_wide.as_ref().and_then(|c| c.slot_masks()).ok_or("missing compact A slot masks")?;
            let h = h_wide.as_ref().and_then(|c| c.slot_masks()).ok_or("missing compact H slot masks")?;
            if let Some(io) = joint {
                super::argument::argument_with_joint(&mut side, &ctx, tr, ph, checked, Some([a, h]), io)?
            } else {
                super::argument::argument_with_compact_masks(&mut side, &ctx, tr, ph, checked, [a, h])?
            }
        } else {
            super::argument::argument_with(&mut side, &ctx, tr, ph, checked)?
        }
    };
    let slots = match side {
        Side::Prove { out, .. } => out,
        Side::Verify { .. } => unreachable!(),
    };
    lap(phases, tick, "23 masked sumchecks");

    // ---- ONE M opening, then ONE opening per commitment; each owner dropped after its opening ----
    let mask_open = zk::mask_open(&mc, &acc.fs, ntt, tr);
    drop(mc);
    ph.mark(Half::Open, "open M (zk::mask_open, ONE call)", lay.m_rows() as u64, "rows");
    let order = acc.order;
    let [ac, hc, ic, oc] = finish_claims(acc.claims, lay);
    let (a_open, h_open, b6b_open) = if let (Some(a), Some(h)) = (a_wide.take(), h_wide.take()) {
        let proof = super::block_compact::prove(lay, a, h, &ac, &hc, ntt, tr)?;
        let wire = super::block_compact::wire(lay)?.encode(&proof, &a_root, &h_root)
            .map_err(|e| format!("compact A/H wire: {e}"))?;
        (pcs::OpeningZk::default(), pcs::OpeningZk::default(), Some(wire))
    } else {
        let mut a = a.ok_or("missing legacy A")?;
        let mut h = h.ok_or("missing legacy H")?;
    check_opening(&ac, sh.log_cols, lay.a_rows, &lay.a_site_rows(), None, lay.a_prox, sh.a_groups(), tr)?;
    let a_open = pcs::open_zk_fast(&a, &ac, tr);
    // [HOST-FAST-W2 W2-3b] Synchronously drop `a` first so `MetalCommit`'s GPU
    // buffers return to the pool immediately (zero extra VRAM), offloading only
    // `a.data` host `munmap` when async drop is enabled.
    if crate::zk::host_fast_async_drop_on() {
        let a_host = std::mem::take(&mut a.data);
        drop(a);
        async_drop_boxed(Box::new(a_host));
    } else {
        drop(a);
    }
    // ROUND 5: counted as the committed words the opening combines
    ph.mark_bytes(Half::Open, "open A (schedule audit + pcs::open_zk)", (lay.a_rows * lay.n()) as u64, "words", 8 * (lay.a_rows * lay.n()) as u64);
    let _ = ac.len();
    check_opening(&hc, sh.log_cols, lay.h_rows, &lay.h_site_rows(), Some(lay.h_u_rows()), lay.h_prox, sh.h_groups(), tr)?;
    let h_open = pcs::open_zk_fast(&h, &hc, tr);
    if crate::zk::host_fast_async_drop_on() {
        let h_host = std::mem::take(&mut h.data);
        drop(h);
        async_drop_boxed(Box::new(h_host));
    } else {
        drop(h);
    }
    ph.mark_bytes(Half::Open, "open H (schedule audit + pcs::open_zk)", (lay.h_rows * lay.n()) as u64, "words", 8 * (lay.h_rows * lay.n()) as u64);
    let _ = hc.len();
        (a_open, h_open, None)
    };
    // Note: HOST_FAST_HITS/FALLBACKS are process-wide atomics, so in multi-lane runs
    // per-block deltas include concurrent lanes' hits; fallback totals remain exact process-wide.
    if crate::zk::host_fast_on() && crate::zk::host_fast_timing_on() {
        let hf_hits_end = crate::zk::host_fast_hits_for_test();
        let hf_fb_end = crate::zk::host_fast_fallbacks_for_test();
        let mut hd: [u64; 8] = std::array::from_fn(|i| hf_hits_end[i].saturating_sub(hf_hits_start[i]));
        hd[crate::zk::HF_H2_PAR_MASK] = hd[crate::zk::HF_H2_PAR_MASK].saturating_add(hf_h2_delta);
        let fd: [u64; 5] = std::array::from_fn(|i| hf_fb_end[i].saturating_sub(hf_fb_start[i]));
        eprintln!(
            "[ZK60-HOST-FAST] block hits=h1:{},h2:{},h3:{},h4:{},h5:{},h6g:{},h6c:{},h6d:{} fallbacks=h1e:{},h1a:{},h4:{},h5:{},h6:{}",
            hd[0], hd[1], hd[2], hd[3], hd[4], hd[5], hd[6], hd[7],
            fd[0], fd[1], fd[2], fd[3], fd[4],
        );
    }
    if let Some((w2_hits_start, w2_fb_start)) = w2_timing_after {
        log_w2_timing(w2_hits_start, w2_fb_start, w2_timing_before.as_deref());
    }
    let result = CoreProof {
        b6b_open,
        a_root,
        h_root,
        mask_root,
        slots,
        mask_open,
        a_open,
        h_open,
        io_claims: [ic, oc],
        order,
        // W16: the first total counts the byte and range lookups together
        lookups: [(m_u8.iter().sum::<u64>() + m_rng.iter().flatten().sum::<u64>()) as usize, m_exp.iter().sum::<u64>() as usize, m_act.iter().sum::<u64>() as usize],
    };
    #[cfg(feature = "b6b-core-probe")]
    if let Some(ref mut replay) = probe_prefix {
        let view = CoreView {
            b6b_open: result.b6b_open.as_deref(),
            a_root: result.a_root, h_root: result.h_root, mask_root: result.mask_root,
            slots: &result.slots, mask_open: &result.mask_open,
            a_open: &result.a_open, h_open: &result.h_open,
        };
        let mut replay_phases = timing::Phases::start();
        let (io_claims, _) = verify_core(sh, lay, blk, view, ntt, replay, &mut replay_phases)?;
        if (replay.state(), replay.counter()) != (tr.state(), tr.counter())
            || io_claims.iter().zip(&result.io_claims).any(|(a,b)| a.len()!=b.len())
        {
            return Err("B6b real block core: prover/verifier sequence drift".into());
        }
        let n = result.b6b_open.as_ref().ok_or("missing B6b probe proof")?.len();
        return Err(format!("B6B_REAL_CORE_PROBE_ACCEPTED: {n} compact A/H bytes, verified M and native slots; intentionally stopped before frame transport"));
    }
    Ok(result)
}

// ---------------------------------------------------------------- verifier

/// **STAGE 12.** The verifier's view of the bytes [`prove_core`] produced —
/// one stage of a run, or the whole of a single block. Every count the
/// verifier needs comes from its own [`Layout`], never from this view.
pub(crate) struct CoreView<'a> {
    pub b6b_open: Option<&'a [u8]>,
    pub a_root: crate::merkle::Digest,
    pub h_root: crate::merkle::Digest,
    pub mask_root: crate::merkle::Digest,
    pub slots: &'a [super::argument::SlotProof],
    pub mask_open: &'a zk::MaskOpening,
    pub a_open: &'a pcs::OpeningZk,
    pub h_open: &'a pcs::OpeningZk,
}

/// **STAGE 12.** The verifying body every stage shares: the `A` and `M`
/// roots, the LogUp challenges, the `H` root, the twenty-three slots and the
/// verification of `M`, `A` and `H`, in exactly that order.
///
/// It returns the two IO claim lists **it computed itself** from the slot
/// terminals (`argument.rs` pushes each claim outside the prove/verify match,
/// so the verify arm builds them identically). Nothing about a claim is ever
/// read from a frame — which is what lets a run's verifier carry block `k`'s
/// pending boundary claim into stage `k + 1` without trusting a segment.
pub(crate) fn verify_core(sh: &Shape, lay: &Layout, blk: &BlockPublic, v: CoreView, ntt: &NttTables, tr: &mut Transcript, ph: &mut timing::Phases) -> Result<([Vec<ZClaim>; 2], Vec<String>), String> {
    verify_core_inner(sh, lay, blk, v, ntt, tr, ph, None)
}

pub(crate) fn verify_core_joint(sh: &Shape, lay: &Layout, blk: &BlockPublic, v: CoreView, ntt: &NttTables,
    tr: &mut Transcript, ph: &mut timing::Phases, io: &mut super::joint_boundary::StageIo<'_, '_>) -> Result<Vec<String>, String> {
    if !super::block_compact::revision2(sh) { return Err("joint block requires the compact /2 circuit".into()); }
    let (claims, order) = verify_core_inner(sh, lay, blk, v, ntt, tr, ph, Some(io))?;
    if claims.iter().any(|parts| !parts.is_empty()) { return Err("joint block reconstructed sequential claims".into()); }
    Ok(order)
}

pub(crate) fn verify_core_joint_mixed(sh: &Shape, lay: &Layout, blk: &BlockPublic, v: CoreView, ntt: &NttTables,
    tr: &mut Transcript, ph: &mut timing::Phases, io: &mut super::joint_boundary::StageIo<'_, '_>) -> Result<([Vec<ZClaim>; 2], Vec<String>), String> {
    if !super::block_compact::revision2(sh) { return Err("joint block requires the compact /2 circuit".into()); }
    let handles = [io.handles(super::joint_boundary::Lane::In), io.handles(super::joint_boundary::Lane::Out)];
    let (claims, order) = verify_core_inner(sh, lay, blk, v, ntt, tr, ph, Some(io))?;
    if claims[0].is_empty() != handles[0] || claims[1].is_empty() != handles[1] {
        return Err("joint mixed block reconstructed unexpected IO claim presence".into());
    }
    Ok((claims, order))
}

fn verify_core_inner(sh: &Shape, lay: &Layout, blk: &BlockPublic, v: CoreView, ntt: &NttTables,
    tr: &mut Transcript, ph: &mut timing::Phases, io: Option<&mut super::joint_boundary::StageIo<'_, '_>>) -> Result<([Vec<ZClaim>; 2], Vec<String>), String> {
    let (public, ff) = (blk.attention(), blk.feed_forward());
    // RULING CS-8, in the body every verifying path shares: the shape and
    // the layout the CALLER hands, before anything is absorbed or squeezed
    sh.check_constructed()?;
    lay.check_is_for_shape(sh)?;
    // RULINGS CS-1 and CS-4, in the body every verifying path shares
    blk.check_for_shape(sh)?;
    let params = pcs_params_at(sh);
    let zko = ZkOpts::standard(&params);
    // STAGE 17 (ruling T-7): the tag is the VERIFIER's, from the shape its
    // caller trusts. Nothing in `v` — a view over decoded bytes — is asked.
    let tag = sh.hash_tag();
    // **STAGE 16, ruling T-4.** Before anything of this stage is hashed:
    // every opened column of the three commitments this body verifies
    // carries exactly its commitment's tree depth. The core verifier folds
    // whatever path length it is handed (`zkp-core/src/merkle.rs:56-63`), and
    // an inner node is the same 64-byte hash as a salted leaf, so the length
    // is what stops a node being opened as a leaf. This was implicit in
    // `wire.rs` reading a fixed path count out of the layout; it is a named
    // check of the verifier now, and it holds for a structure that never
    // went through a wire.
    if super::block_compact::enabled(sh) != v.b6b_open.is_some() {
        return Err("block opening does not match the expected profile".into());
    }
    if v.b6b_open.is_some() {
        if [v.a_open, v.h_open].iter().any(|o| !o.group_vecs.is_empty() || !o.prox_vec.is_empty() || !o.columns.is_empty()) {
            return Err("legacy and compact A/H openings cannot coexist".into());
        }
    } else {
        super::hash_domain::paths_are_the_tree_depth("A", &params, v.a_open)?;
        super::hash_domain::paths_are_the_tree_depth("H", &params, v.h_open)?;
    }
    super::hash_domain::mask_paths_are_the_tree_depth(v.mask_open)?;
    super::block_compact::absorb_source(lay, false, &v.a_root, tr)?;
    tr.absorb(b"M", &v.mask_root);
    let beta = tr.challenge_fp2();
    let gamma = tr.challenge_fp2();
    let alpha = tr.challenge_fp2();
    let g_u8 = gamma.mul_base(Fp::new(TAG_U8));
    let g_exp = gamma.mul_base(Fp::new(TAG_EXP));
    let g_act = gamma.mul_base(Fp::new(TAG_ACT));
    super::block_compact::absorb_source(lay, true, &v.h_root, tr)?;
    let g_dd = gamma.mul_base(Fp::new(TAG_DD));
    let ctx = Ctx { accuracy:blk.accuracy(), lay, public, ff, alpha, beta, g_u8, g_exp, g_act, g_dd };
    let mut side = Side::Verify { slots: v.slots };
    ph.mark(Half::Setup, "transcript header + the A and H roots", 2, "roots");
    let acc = if let Some(io) = io {
        super::argument::argument_with_joint(&mut side, &ctx, tr, ph, None, None, io)?
    } else {
        argument(&mut side, &ctx, tr, ph)?
    };
    #[cfg(test)]
    let capture_before = super::capture::checkpoint(tr);
    // STAGE 14: the run capture observes the same site. Its `checkpoint`
    // returns `None` unless a recorder is attached.
    #[cfg(test)]
    let run_capture_before = super::run_capture::checkpoint(tr);
    zk::mask_verify_tagged(&v.mask_root, &lay.mask_specs(), &acc.fs, v.mask_open, ntt, tr, &tag).map_err(|e| format!("M: {e}"))?;
    #[cfg(test)]
    super::capture::mask(&v.mask_root, &acc.fs, v.mask_open, capture_before, tr);
    #[cfg(test)]
    super::run_capture::mask(&lay.mask_specs(), &v.mask_root, &acc.fs, v.mask_open, ntt, run_capture_before, tr);
    ph.mark(Half::Open, "verify M (zk::mask_verify, ONE call)", lay.m_rows() as u64, "rows");
    let order = acc.order;
    let [ac, hc, ic, oc] = finish_claims(acc.claims, lay);
    if let Some(wire) = v.b6b_open {
        let proof = super::block_compact::wire(lay)?.decode(wire, &v.a_root, &v.h_root)
            .map_err(|e| format!("compact A/H wire: {e}"))?;
        super::block_compact::verify(lay, v.a_root, v.h_root, &ac, &hc, &proof, ntt, tr)?;
        return Ok(([ic, oc], order));
    }
    check_opening(&ac, sh.log_cols, lay.a_rows, &lay.a_site_rows(), None, lay.a_prox, sh.a_groups(), tr)?;
    #[cfg(test)]
    let capture_before = super::capture::checkpoint(tr);
    #[cfg(test)]
    let run_capture_before = super::run_capture::checkpoint(tr);
    pcs::verify_zk_tagged(&params, &zko, &commitment(v.a_root, lay.a_rows, sh.log_cols), &ac, v.a_open, ntt, tr, &tag).map_err(|e| format!("A: {e}"))?;
    #[cfg(test)]
    super::capture::pcs("A", v.a_root, lay.a_rows, &ac, v.a_open, capture_before, tr);
    #[cfg(test)]
    super::run_capture::pcs(
        super::run_capture::Geom {
            role: "A",
            commitment_kind: "block",
            params,
            root: v.a_root,
            rows: lay.a_rows,
            data_rows: lay.a_data_rows,
            site_rows: lay.a_site_rows(),
            sum_rows: None,
            prox_row: lay.a_prox,
            boundary: None,
            claim_sources: vec![],
        },
        &ac,
        v.a_open,
        ntt,
        run_capture_before,
        tr,
    );
    ph.mark(Half::Open, "verify A (schedule audit + pcs::verify_zk)", ac.len() as u64, "claims");
    check_opening(&hc, sh.log_cols, lay.h_rows, &lay.h_site_rows(), Some(lay.h_u_rows()), lay.h_prox, sh.h_groups(), tr)?;
    #[cfg(test)]
    let capture_before = super::capture::checkpoint(tr);
    #[cfg(test)]
    let run_capture_before = super::run_capture::checkpoint(tr);
    pcs::verify_zk_tagged(&params, &zko, &commitment(v.h_root, lay.h_rows, sh.log_cols), &hc, v.h_open, ntt, tr, &tag).map_err(|e| format!("H: {e}"))?;
    #[cfg(test)]
    super::capture::pcs("H", v.h_root, lay.h_rows, &hc, v.h_open, capture_before, tr);
    #[cfg(test)]
    super::run_capture::pcs(
        super::run_capture::Geom {
            role: "H",
            commitment_kind: "block",
            params,
            root: v.h_root,
            rows: lay.h_rows,
            data_rows: lay.h_data_rows,
            site_rows: lay.h_site_rows(),
            sum_rows: Some(lay.h_u_rows()),
            prox_row: lay.h_prox,
            boundary: None,
            claim_sources: vec![],
        },
        &hc,
        v.h_open,
        ntt,
        run_capture_before,
        tr,
    );
    ph.mark(Half::Open, "verify H (schedule audit + pcs::verify_zk)", hc.len() as u64, "claims");
    Ok(([ic, oc], order))
}

/// Accepts only against the caller's own public statement and endpoint policy.
/// Returns the absorb sequence (for the transcript-order gate).
pub(crate) fn verify_inner(blk: &BlockPublic, expected: &ExpectedIo, receipt: &Receipt) -> Result<Vec<String>, String> {
    verify_inner_at(&Shape::toy(), blk, expected, receipt)
}

/// **STEP C part 2.** The same verifier at any [`Shape`]; `verify_inner` is
/// this at `Shape::toy()`. The verifier reads the shape from its CALLER, never
/// from the receipt: nothing in the frame chooses a geometry.
pub(crate) fn verify_inner_at(sh: &Shape, blk: &BlockPublic, expected: &ExpectedIo, receipt: &Receipt) -> Result<Vec<String>, String> {
    single_block_profile_allowed(sh)?;
    #[cfg(test)]
    super::capture::begin();
    let mut ph = timing::Phases::start();
    // RULING CS-8: the shape the caller trusts is one `Shape::new` builds
    sh.check_constructed()?;
    fits_the_ntt_tables(sh)?;
    let lay = Layout::for_shape(sh)?;
    // RULINGS CS-1 and CS-4: the block statement and the endpoint policy,
    // before the receipt is looked at or the header absorbed
    blk.check_for_shape(sh)?;
    expected.spec.check_for_shape(sh)?;
    // **STAGE 16, ruling T-4**, before the frame shape check so that the
    // refusal a caller sees names the commitment and the two path lengths
    // rather than being the generic "opening shape". The five commitments of
    // a block receipt: `A`, `H`, `M` and the two external endpoints.
    super::hash_domain::receipt_paths_are_the_tree_depth(receipt, sh)?;
    super::wire::validate(receipt, &lay)?;
    // S11b: whichever endpoint construction this profile carries, its
    // statements must be well formed and their geometry the shape's
    expected.spec.validate()?;
    ph.mark(Half::Setup, "setup: layout + frame shape validation", (lay.a_rows + lay.h_rows) as u64, "A+H rows");
    let ntt = NttTables::new(ntt_log_at(sh));
    ph.mark(Half::Setup, "setup: NTT tables", 1u64 << ntt_log_at(sh), "domain");
    let mut tr = transcript(blk, expected, &lay);
    let view = CoreView {
        b6b_open: None,
        a_root: receipt.a_root,
        h_root: receipt.h_root,
        mask_root: receipt.mask_root,
        slots: &receipt.slots,
        mask_open: &receipt.mask_open,
        a_open: &receipt.a_open,
        h_open: &receipt.h_open,
    };
    let ([ic, oc], order) = verify_core(sh, &lay, blk, view, &ntt, &mut tr, &mut ph)?;
    let e_params = endpoint_pcs_params(sh);
    let e_zko = ZkOpts::standard(&e_params);
    let tag = sh.hash_tag();
    for (i, (claims, root)) in [(&ic, expected.input), (&oc, expected.output)].into_iter().enumerate() {
        check_endpoint_opening(claims, sh, &tr)?;
        #[cfg(test)]
        let capture_before = super::capture::checkpoint(&tr);
        pcs::verify_zk_tagged(&e_params, &e_zko, &commitment(root, sh.endpoint_rows, sh.endpoint_log_n), claims, &receipt.io_open[i], &ntt, &mut tr, &tag).map_err(|e| format!("endpoint {i}: {e}"))?;
        #[cfg(test)]
        super::capture::pcs(["Input", "Output"][i], root, sh.endpoint_rows, claims, &receipt.io_open[i], capture_before, &tr);
        ph.mark(Half::Open, ["verify endpoint IN (pcs::verify_zk)", "verify endpoint OUT (pcs::verify_zk)"][i], sh.endpoint_rows as u64, "rows");
    }
    ph.report("verify", sh.name);
    #[cfg(test)]
    super::capture::publish(blk, expected, receipt);
    Ok(order)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_fast_m4_h1_fallback_refusal_parity() {
        let _lock = crate::zk::host_fast_test_lock();
        struct Reset(Option<bool>);
        impl Drop for Reset {
            fn drop(&mut self) {
                crate::zk::set_host_fast_for_test(self.0);
            }
        }
        let _guard = Reset(crate::zk::set_host_fast_for_test(Some(false)));

        let beta = Fp2::new(Fp::new(17), Fp::new(23));
        let g_exp = Fp2::new(Fp::new(31), Fp::new(41));
        let g_act = Fp2::new(Fp::new(53), Fp::new(59));
        let alpha_ok = Fp2::new(Fp::new(999_999), Fp::new(777));

        // ---- Part 1: legacy toy shape (exp + legacy act) ----
        let sh = Shape::toy();
        let lay = Layout::for_shape(&sh).unwrap();
        let (public, ff, _input) = super::super::grow_tests::tame_case(&sh);
        let blk = BlockPublic::new(public, ff);
        let h_len = lay.h_rows * lay.n();

        // Controlled exp inputs: entry 0 used everywhere, entry 7 unused
        let n_s = sh.size(Dom::S);
        let deltas_sub = vec![0i64; n_s];
        let a_e_sub = vec![blk.attention().exp[0]; n_s];
        let mut m_exp_sub = vec![0u64; U8_LEN];
        m_exp_sub[0] = n_s as u64;
        let tv_exp = table_values_exp(blk.attention(), beta, g_exp);

        // Exp happy path
        {
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_exp_helpers(&mut h0, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_ok, beta, g_exp).unwrap();
            assert!(c0.is_none());
            crate::zk::set_host_fast_for_test(Some(true));
            let hb = crate::zk::host_fast_hits_for_test();
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_exp_helpers(&mut h1, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_ok, beta, g_exp).unwrap();
            let ha = crate::zk::host_fast_hits_for_test();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert_eq!(h1, h0, "H1 exp happy path h_data mismatch");
            assert!(ha[crate::zk::HF_H1_INV_TBL] > hb[crate::zk::HF_H1_INV_TBL]);
            assert_eq!(fba[crate::zk::HF_FB_H1_EXP], fbb[crate::zk::HF_FB_H1_EXP]);
            let inv = c1.expect("H1 exp happy path caches inv");
            let col_fast: Vec<Fp2> = inv.iter().zip(&m_exp_sub).map(|(x, c)| x.mul_base(Fp::new(*c))).collect();
            let col_ref = table_helper(&tv_exp, &m_exp_sub, alpha_ok, true).unwrap();
            assert_eq!(col_fast, col_ref, "H1 gexp table helper mismatch");
        }

        // Exp: alpha hits UNUSED table entry -> fill_exp_helpers succeeds identically, fallback incremented, table_helper refuses
        {
            let alpha_unused = tv_exp[7];
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_exp_helpers(&mut h0, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_unused, beta, g_exp).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_exp_helpers(&mut h1, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_unused, beta, g_exp).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 exp unused-entry fallback h_data mismatch");
            assert!(fba[crate::zk::HF_FB_H1_EXP] > fbb[crate::zk::HF_FB_H1_EXP]);
            assert!(table_helper(&tv_exp, &m_exp_sub, alpha_unused, true).is_err());
        }

        // Exp: alpha hits USED table entry -> exact same Err string + fallback incremented
        {
            let alpha_used = tv_exp[0];
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let r0 = fill_exp_helpers(&mut h0, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_used, beta, g_exp);
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let r1 = fill_exp_helpers(&mut h1, &lay, blk.attention(), &deltas_sub, &a_e_sub, 0, alpha_used, beta, g_exp);
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(r0.is_err());
            assert_eq!(r1, r0, "H1 exp used-entry refusal parity mismatch");
            assert!(fba[crate::zk::HF_FB_H1_EXP] > fbb[crate::zk::HF_FB_H1_EXP]);
        }

        // Exp: exp_missed > 0 -> exact baseline parity + fallback incremented
        {
            let mut a_e_bad = a_e_sub.clone();
            a_e_bad[0] += 1;
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_exp_helpers(&mut h0, &lay, blk.attention(), &deltas_sub, &a_e_bad, 1, alpha_ok, beta, g_exp).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_exp_helpers(&mut h1, &lay, blk.attention(), &deltas_sub, &a_e_bad, 1, alpha_ok, beta, g_exp).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 exp_missed > 0 fallback h_data mismatch");
            assert!(fba[crate::zk::HF_FB_H1_EXP] > fbb[crate::zk::HF_FB_H1_EXP]);
        }

        // Controlled legacy ACT inputs: entry 0 used everywhere, entry 5 unused
        let n_f = sh.size(Dom::F);
        let act_idx_sub = vec![0i64; n_f];
        let a_a16_sub = vec![i64::from(blk.feed_forward().act[0]); n_f];
        let mut m_act_sub = vec![0u64; U8_LEN];
        m_act_sub[0] = n_f as u64;
        let tv_act = table_values_act(blk.feed_forward(), beta, g_act);

        // Legacy ACT happy path
        {
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h0, alpha_ok, beta, g_act).unwrap();
            assert!(c0.is_none());
            crate::zk::set_host_fast_for_test(Some(true));
            let hb = crate::zk::host_fast_hits_for_test();
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h1, alpha_ok, beta, g_act).unwrap();
            let ha = crate::zk::host_fast_hits_for_test();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert_eq!(h1, h0, "H1 legacy act happy path mismatch");
            assert!(ha[crate::zk::HF_H1_INV_TBL] > hb[crate::zk::HF_H1_INV_TBL]);
            assert_eq!(fba[crate::zk::HF_FB_H1_ACT], fbb[crate::zk::HF_FB_H1_ACT]);
            let inv = c1.expect("H1 legacy act happy path caches inv");
            let col_fast: Vec<Fp2> = inv.iter().zip(&m_act_sub).map(|(x, c)| x.mul_base(Fp::new(*c))).collect();
            let col_ref = table_helper(&tv_act, &m_act_sub, alpha_ok, true).unwrap();
            assert_eq!(col_fast, col_ref, "H1 legacy gact table helper mismatch");
        }

        // Legacy ACT: unused entry, used entry, act_missed > 0
        {
            let alpha_unused = tv_act[5];
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h0, alpha_unused, beta, g_act).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h1, alpha_unused, beta, g_act).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 legacy act unused-entry mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);
            assert!(table_helper(&tv_act, &m_act_sub, alpha_unused, true).is_err());

            let alpha_used = tv_act[0];
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let r0 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h0, alpha_used, beta, g_act);
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let r1 = fill_act_helpers(&sh, &lay, &blk, &[], &a_a16_sub, &act_idx_sub, 0, &mut h1, alpha_used, beta, g_act);
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(r0.is_err());
            assert_eq!(r1, r0, "H1 legacy act used-entry refusal parity mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);

            let mut a_bad = a_a16_sub.clone();
            a_bad[0] += 1;
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh, &lay, &blk, &[], &a_bad, &act_idx_sub, 1, &mut h0, alpha_ok, beta, g_act).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh, &lay, &blk, &[], &a_bad, &act_idx_sub, 1, &mut h1, alpha_ok, beta, g_act).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 legacy act_missed > 0 mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);
        }

        // ---- Part 2: ACT3 (W16R2_RUNG_H24) ----
        let (sh_w, blk_w, _wit_w) = super::super::range16_tests::rung_case(super::super::shape::W16R2_RUNG_H24);
        let lay_w = Layout::for_shape(&sh_w).unwrap();
        let data_w = blk_w.accuracy().expect("W16R2 accuracy");
        let hw_len = lay_w.h_rows * lay_w.n();
        let gates_w = vec![0i64; sh_w.size(Dom::F)];
        let mut outputs_w = vec![0i64; sh_w.size(Dom::F)];
        for t in 0..sh_w.t_pad {
            for j in 0..sh_w.f_pad {
                let grp = if t < sh_w.tokens && j < sh_w.hidden { data_w.group_ids()[j] } else { 0 };
                outputs_w[t * sh_w.f_pad + j] = data_w.scaled_tables()[grp][2048];
            }
        }
        let (m_act_w, act_w_missed) = super::super::accuracy_act::histogram(&sh_w, data_w, &gates_w, &outputs_w).unwrap();
        assert_eq!(act_w_missed, 0);
        assert_eq!(m_act_w[2049], 0, "entry 2049 must be unused");
        assert!(m_act_w[2048] > 0, "entry 2048 must be used");
        let act_tbl = super::super::accuracy_act::table(data_w, sh_w.size(Dom::Tab), beta, g_act).unwrap();

        // ACT3 happy path
        {
            let mut h0 = vec![Fp::ZERO; hw_len];
            let mut h1 = vec![Fp::ZERO; hw_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h0, alpha_ok, beta, g_act).unwrap();
            assert!(c0.is_none());
            crate::zk::set_host_fast_for_test(Some(true));
            let hb = crate::zk::host_fast_hits_for_test();
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h1, alpha_ok, beta, g_act).unwrap();
            let ha = crate::zk::host_fast_hits_for_test();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert_eq!(h1, h0, "H1 ACT3 happy path mismatch");
            assert!(ha[crate::zk::HF_H1_INV_TBL] > hb[crate::zk::HF_H1_INV_TBL]);
            assert_eq!(fba[crate::zk::HF_FB_H1_ACT], fbb[crate::zk::HF_FB_H1_ACT]);
            let inv = c1.expect("H1 ACT3 happy path caches inv");
            let col_fast: Vec<Fp2> = inv.iter().zip(&m_act_w).map(|(x, c)| x.mul_base(Fp::new(*c))).collect();
            let col_ref = table_helper(&act_tbl.compressed[..act_tbl.entries], &m_act_w, alpha_ok, false).unwrap();
            assert_eq!(col_fast, col_ref, "H1 ACT3 gact table helper mismatch");
        }

        // ACT3: unused table entry, used table entry, act_missed > 0
        {
            let alpha_unused = act_tbl.compressed[2049];
            let mut h0 = vec![Fp::ZERO; hw_len];
            let mut h1 = vec![Fp::ZERO; hw_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h0, alpha_unused, beta, g_act).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h1, alpha_unused, beta, g_act).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 ACT3 unused-entry mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);
            assert!(table_helper(&act_tbl.compressed[..act_tbl.entries], &m_act_w, alpha_unused, false).is_err());

            let alpha_used = act_tbl.compressed[2048];
            let mut h0 = vec![Fp::ZERO; hw_len];
            let mut h1 = vec![Fp::ZERO; hw_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let r0 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h0, alpha_used, beta, g_act);
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let r1 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &outputs_w, &[], 0, &mut h1, alpha_used, beta, g_act);
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(r0.is_err());
            assert_eq!(r1, r0, "H1 ACT3 used-entry refusal parity mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);

            let mut out_bad = outputs_w.clone();
            out_bad[0] += 1;
            let mut h0 = vec![Fp::ZERO; hw_len];
            let mut h1 = vec![Fp::ZERO; hw_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let c0 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &out_bad, &[], 1, &mut h0, alpha_ok, beta, g_act).unwrap();
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let c1 = fill_act_helpers(&sh_w, &lay_w, &blk_w, &gates_w, &out_bad, &[], 1, &mut h1, alpha_ok, beta, g_act).unwrap();
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert!(c0.is_none() && c1.is_none());
            assert_eq!(h1, h0, "H1 ACT3 act_missed > 0 mismatch");
            assert!(fba[crate::zk::HF_FB_H1_ACT] > fbb[crate::zk::HF_FB_H1_ACT]);
        }
    }

    #[test]
    fn host_fast_w2_sealed_hists_twoterm_exp_and_flat_w16_parity() {
        let _lock = crate::zk::host_fast_test_lock();
        struct Reset {
            hf: Option<bool>,
            w2: Option<bool>,
            ad: Option<bool>,
        }
        impl Drop for Reset {
            fn drop(&mut self) {
                crate::zk::set_host_fast_for_test(self.hf);
                crate::zk::set_host_fast_w2_for_test(self.w2);
                crate::zk::set_host_fast_async_drop_for_test(self.ad);
            }
        }
        let _guard = Reset {
            hf: crate::zk::set_host_fast_for_test(Some(false)),
            w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
            ad: crate::zk::set_host_fast_async_drop_for_test(Some(false)),
        };

        let (sh, blk, wit) = super::super::range16_tests::rung_case(super::super::shape::W16R2_RUNG_H24);
        let lay = Layout::for_shape(&sh).unwrap();
        let ids = lay.ids();
        let hids = lay.hids();

        // ---- (a) W2-2b: Zero-alloc LookedColW2::TwoTerm parity ----
        crate::zk::set_host_fast_w2_for_test(Some(false));
        let built0: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, looked_built(&lay, &wit, *d))).collect();
        assert!(
            built0.iter().any(|(_, b)| b.iter().any(Option::is_some)),
            "baseline W16R2 must materialize at least one 2-term column"
        );
        let views0: Vec<(Dom, Vec<LookedCol<'_>>)> = built0.iter().map(|(d, b)| (*d, looked_cols(&lay, &wit, *d, b))).collect();
        let hist0 = w16_histograms_cols(&lay, &views0);

        crate::zk::set_host_fast_w2_for_test(Some(true));
        let w2_hb = crate::zk::host_fast_w2_hits_for_test();
        let built1: Vec<(Dom, Vec<Option<Vec<i64>>>)> = lay.lookup_doms().iter().map(|d| (*d, looked_built_w2(&lay, &wit, *d))).collect();
        let w2_ha = crate::zk::host_fast_w2_hits_for_test();
        assert!(
            built1.iter().all(|(_, b)| b.iter().all(Option::is_none)),
            "W2-2b must skip all 2-term Vec allocations"
        );
        assert!(w2_ha[crate::zk::HF_W2_TWOTERM_EXP] > w2_hb[crate::zk::HF_W2_TWOTERM_EXP]);
        let views1: Vec<(Dom, Vec<LookedColW2<'_>>)> = built1.iter().map(|(d, b)| (*d, looked_cols_w2(&lay, &wit, *d, b))).collect();
        assert!(
            views1.iter().any(|(_, cols)| cols.iter().any(|c| matches!(c, LookedColW2::TwoTerm { .. }))),
            "W2-2b must expose LookedColW2::TwoTerm"
        );
        let hist1 = w16_histograms_cols_w2(&lay, &views1);
        assert_eq!(hist1, hist0, "W2-2b TwoTerm histograms must match baseline");
        for ((_, b0), (_, v1)) in built0.iter().zip(views1.iter()) {
            for (orig, col) in b0.iter().zip(v1.iter()) {
                if let Some(expected) = orig {
                    let got = col.to_vec();
                    assert_eq!(&got, expected, "LookedColW2::TwoTerm::to_vec mismatch");
                }
            }
        }

        // ---- (b) W2-2c: On-the-fly exp_histogram_direct & fill_exp_helpers_direct_w2 ----
        let deltas_ref = exp_deltas(&lay, &wit);
        let a_e = &wit.planes[ids.at(A_E)];
        let exp_h_ref = exp_histogram(&deltas_ref, a_e, &blk.attention().exp);
        let exp_h_dir = exp_histogram_direct(&lay, &wit, blk.attention());
        assert_eq!(exp_h_dir, exp_h_ref, "exp_histogram_direct honest parity mismatch");
        assert_eq!(exp_h_dir.1, 0);

        let mut wit_bad = wit.clone();
        wit_bad.planes[ids.at(A_E)][0] = wit_bad.planes[ids.at(A_E)][0].wrapping_add(1);
        if sh.t_pad >= 2 {
            wit_bad.planes[ids.at(A_E)][1] = wit_bad.planes[ids.at(A_E)][1].wrapping_add(1);
        }
        let deltas_bad = exp_deltas(&lay, &wit_bad);
        let exp_bad_ref = exp_histogram(&deltas_bad, &wit_bad.planes[ids.at(A_E)], &blk.attention().exp);
        let exp_bad_dir = exp_histogram_direct(&lay, &wit_bad, blk.attention());
        assert_eq!(exp_bad_dir, exp_bad_ref, "exp_histogram_direct tamper parity mismatch");
        assert!(exp_bad_dir.1 >= 1);

        let beta = Fp2::new(Fp::new(17), Fp::new(23));
        let gamma = Fp2::new(Fp::new(29), Fp::new(37));
        let alpha_ok = Fp2::new(Fp::new(999_999), Fp::new(777));
        let g_u8 = gamma.mul_base(Fp::new(TAG_U8));
        let g_exp = gamma.mul_base(Fp::new(TAG_EXP));
        let h_len = lay.h_rows * lay.n();
        let tv_exp = table_values_exp(blk.attention(), beta, g_exp);

        {
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            crate::zk::set_host_fast_w2_for_test(Some(false));
            let c0 = fill_exp_helpers(&mut h0, &lay, blk.attention(), &deltas_ref, a_e, 0, alpha_ok, beta, g_exp).unwrap();
            assert!(c0.is_none());

            crate::zk::set_host_fast_for_test(Some(true));
            crate::zk::set_host_fast_w2_for_test(Some(true));
            let hb = crate::zk::host_fast_w2_hits_for_test();
            let c1 = fill_exp_helpers_direct_w2(
                &mut h1,
                &lay,
                blk.attention(),
                &wit.planes[ids.at(A_S8)],
                &wit.planes[ids.at(A_MX)],
                a_e,
                0,
                alpha_ok,
                beta,
                g_exp,
            )
            .unwrap();
            let ha = crate::zk::host_fast_w2_hits_for_test();
            assert_eq!(h1, h0, "fill_exp_helpers_direct_w2 happy path h_data mismatch");
            assert!(c1.is_some());
            assert!(ha[crate::zk::HF_W2_TWOTERM_EXP] > hb[crate::zk::HF_W2_TWOTERM_EXP]);

            // Zero table denominator fallback parity on fill_exp_helpers_direct_w2
            let alpha_zero = tv_exp[0];
            let mut h0z = vec![Fp::ZERO; h_len];
            let mut h1z = vec![Fp::ZERO; h_len];
            crate::zk::set_host_fast_for_test(Some(false));
            let r0 = fill_exp_helpers(&mut h0z, &lay, blk.attention(), &deltas_ref, a_e, 0, alpha_zero, beta, g_exp);
            crate::zk::set_host_fast_for_test(Some(true));
            let fbb = crate::zk::host_fast_fallbacks_for_test();
            let r1 = fill_exp_helpers_direct_w2(
                &mut h1z,
                &lay,
                blk.attention(),
                &wit.planes[ids.at(A_S8)],
                &wit.planes[ids.at(A_MX)],
                a_e,
                0,
                alpha_zero,
                beta,
                g_exp,
            );
            let fba = crate::zk::host_fast_fallbacks_for_test();
            assert_eq!(r1, r0, "fill_exp_helpers_direct_w2 zero-denom fallback parity mismatch");
            assert_eq!(h1z, h0z);
            assert!(fba[crate::zk::HF_FB_H1_EXP] > fbb[crate::zk::HF_FB_H1_EXP]);
        }

        // ---- (c) W2-3a: Flat zero-copy write_helpers_w16_cols_flat & range_table_helper_flat ----
        {
            let u8_opt = u8_denominator_inverses(alpha_ok, g_u8);
            let tabs_opt: Vec<(u32, Fp2, Vec<Option<Fp2>>)> = sh
                .range_families()
                .iter()
                .map(|f| {
                    let g = super::super::range16::g_range(g_u8, f.width);
                    (f.width, g, super::super::range16::denominator_inverses(f.width, alpha_ok, g))
                })
                .collect();
            let u8_flat = super::super::range16::denominator_inverses_flat(8, alpha_ok, g_u8).expect("u8 flat inv");
            let tabs_flat: Vec<(u32, Fp2, Vec<Fp2>)> = sh
                .range_families()
                .iter()
                .map(|f| {
                    let g = super::super::range16::g_range(g_u8, f.width);
                    (f.width, g, super::super::range16::denominator_inverses_flat(f.width, alpha_ok, g).expect("range flat inv"))
                })
                .collect();
            let mut wjobs: Vec<HelperJobCols<'_>> = Vec::new();
            let mut fjobs: Vec<FlatHelperJobCols<'_>> = Vec::new();
            for ((dom, cols0), (_, cols1)) in views0.iter().zip(views1.iter()) {
                let tags: Vec<LkTag> = lay.lookups(*dom).iter().map(|l| l.tag).collect();
                let (first, count) = lay.helpers(*dom);
                for k in 0..count {
                    let wb = cols0.get(2 * k + 1).map(|c| tagged_col(*c, tags[2 * k + 1], g_u8, &u8_opt, &tabs_opt).unwrap());
                    wjobs.push(HelperJobCols {
                        off: lay.h_off[first + k],
                        a: tagged_col(cols0[2 * k], tags[2 * k], g_u8, &u8_opt, &tabs_opt).unwrap(),
                        b: wb,
                    });
                    let fb = cols1.get(2 * k + 1).map(|c| flat_tagged_col(*c, tags[2 * k + 1], &u8_flat, &tabs_flat).unwrap());
                    fjobs.push(FlatHelperJobCols {
                        off: lay.h_off[first + k],
                        a: flat_tagged_col(cols1[2 * k], tags[2 * k], &u8_flat, &tabs_flat).unwrap(),
                        b: fb,
                    });
                }
            }
            let mut h0 = vec![Fp::ZERO; h_len];
            let mut h1 = vec![Fp::ZERO; h_len];
            write_helpers_w16_cols(&mut h0, &wjobs, alpha_ok).unwrap();
            assert!(write_helpers_w16_cols_flat(&mut h1, &fjobs).unwrap());
            assert_eq!(h1, h0, "write_helpers_w16_cols_flat mismatch vs baseline");

            let fams = sh.range_families();
            let (_, ref m_rng0, _) = hist0;
            for (f, s, _) in ids.accuracy().unwrap().range_planes() {
                let fi = fams.iter().position(|x| *x == f).unwrap();
                let (base, sup) = (s << sh.log_cols, super::super::range16::support(f, sh.log_cols));
                let opt_tbl = &tabs_opt.iter().find(|t| t.0 == f.width).unwrap().2;
                let flat_tbl = &tabs_flat.iter().find(|t| t.0 == f.width).unwrap().2;
                let col_ref = range_table_helper(f, s, sh.log_cols, opt_tbl, &m_rng0[fi], base, sup).unwrap().unwrap();
                let col_flat = range_table_helper_flat(f, s, sh.log_cols, flat_tbl, &m_rng0[fi], base, sup).unwrap();
                assert_eq!(col_flat, col_ref, "range_table_helper_flat mismatch for {:?} s={s}", f);
                // Reject truncated inverse tables via the width guard (`tbl.len() < 1 << f.width`)
                if !flat_tbl.is_empty() && base + sup > 1 {
                    let short = &flat_tbl[..base + sup - 1];
                    assert!(
                        range_table_helper_flat(f, s, sh.log_cols, short, &m_rng0[fi], base, sup).is_none(),
                        "range_table_helper_flat must reject truncated table slice (width guard tbl.len() < 1 << f.width)"
                    );
                }
            }
            let _ = hids;
        }

        // ---- (d) Sealing-pass CS-3 lookup-miss refusal parity on check_lookup_misses_sealed (incl. interior words) ----
        let rng_plane = lay.lookups(Dom::D)[0].terms[0].0;
        for w2_flag in [false, true] {
            crate::zk::set_host_fast_w2_for_test(Some(w2_flag));
            for (plane, delta, idx, family) in [
                (rng_plane, 1i64 << 17, 0usize, "the byte table"),
                (rng_plane, 1i64 << 17, 7usize, "the byte table"),
                (ids.at(A_E), 1i64, 0usize, "the exp table"),
                (ids.at(A_E), 1i64, 7usize, "the exp table"),
                (ids.at(A_A16), 1i64, 0usize, "the activation table"),
                (ids.at(A_A16), 1i64, 7usize, "the activation table"),
            ] {
                let mut wb = wit.clone();
                let pos = idx.min(wb.planes[plane].len().saturating_sub(1));
                wb.planes[plane][pos] = wb.planes[plane][pos].wrapping_add(delta);
                let ref_err = check_lookup_misses(&sh, &lay, &blk, &wb).expect_err("baseline must refuse lookup miss");
                assert!(ref_err.starts_with(LOOKUP_MISS_REFUSAL) && ref_err.contains(family), "{ref_err}");
                for public_checked in [false, true] {
                    let got_err = check_lookup_misses_sealed(&sh, &lay, &blk, wb.clone(), public_checked)
                        .err()
                        .expect("check_lookup_misses_sealed must refuse lookup miss");
                    assert_eq!(got_err, ref_err, "w2={w2_flag} public_checked={public_checked} plane={plane} idx={pos} family={family}");
                }
            }
        }

        // ---- (e) Full seeded prove_core_sealed bit-for-bit parity + ownership-bound SealedWitness hit & cross-block mismatch ----
        let (rows_ep, n_ep) = (sh.endpoint_rows, 1usize << sh.endpoint_log_n);
        let make_io = |p: usize| -> Vec<Fp> {
            let mut d = vec![Fp::ZERO; rows_ep * n_ep];
            for (i, v) in wit.planes[p].iter().enumerate().take(d.len()) {
                d[i] = Fp::from_i64(*v);
            }
            d
        };
        let (ein, eout) = (make_io(ids.at(A_X)), make_io(ids.at(A_X2)));
        let ntt = NttTables::new(ntt_log_at(&sh));

        let run_core = |blk_in: &BlockPublic, sw_in: SealedWitness, hints: CoreHints<'_, '_>| -> (CoreProof, [u8; 32]) {
            let mut rng = ZkRng::new(20261123, b"host-fast-w2-core-parity");
            let mut tr = tagged_transcript(&sh, b"host-fast-w2-core-parity");
            tr.absorb(b"profile", sh.profile.as_bytes());
            tr.absorb(b"schedule", &lay.schedule_digest());
            let mut ph = timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let core = prove_core_sealed(&sh, &lay, blk_in, sw_in, [ein.as_slice(), eout.as_slice()], &ntt, &mut rng, &mut tr, &mut ph, &mut phases, &mut tick, hints).unwrap();
            let st = tr.state();
            // Verify every produced proof with verify_core
            let mut vtr = tagged_transcript(&sh, b"host-fast-w2-core-parity");
            vtr.absorb(b"profile", sh.profile.as_bytes());
            vtr.absorb(b"schedule", &lay.schedule_digest());
            let mut vph = timing::Phases::start();
            let view = CoreView {
                b6b_open: None,
                a_root: core.a_root,
                h_root: core.h_root,
                mask_root: core.mask_root,
                slots: &core.slots,
                mask_open: &core.mask_open,
                a_open: &core.a_open,
                h_open: &core.h_open,
            };
            let (vclaims, vorder) = verify_core(&sh, &lay, blk_in, view, &ntt, &mut vtr, &mut vph).unwrap();
            assert_eq!(format!("{vclaims:?}"), format!("{:?}", core.io_claims));
            assert_eq!(vorder, core.order);
            assert_eq!(vtr.state(), st);
            (core, st)
        };
        let fp_text = |c: &CoreProof, st: [u8; 32]| -> String {
            format!(
                "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
                c.a_root, c.h_root, c.mask_root, c.slots, c.mask_open, c.a_open, c.h_open, c.io_claims, c.order, c.lookups, st
            )
        };

        // Baseline: HF=false, W2=false, AD=false
        crate::zk::set_host_fast_for_test(Some(false));
        crate::zk::set_host_fast_w2_for_test(Some(false));
        crate::zk::set_host_fast_async_drop_for_test(Some(false));
        let (core0, st0) = run_core(&blk, SealedWitness::unsealed(wit.clone()), CoreHints::default());
        let text0 = fp_text(&core0, st0);

        // W2 hit: HF=true, W2=true, AD=true with ownership-bound SealedWitness
        crate::zk::set_host_fast_for_test(Some(true));
        crate::zk::set_host_fast_w2_for_test(Some(true));
        crate::zk::set_host_fast_async_drop_for_test(Some(true));
        let sw_hit = check_lookup_misses_sealed(&sh, &lay, &blk, wit.clone(), false).unwrap();
        assert!(sw_hit.has_hists(), "check_lookup_misses_sealed must attach histograms");
        assert!(sw_hit.hist_bytes() > 0);
        let shist_ref = sw_hit.hists.as_ref().unwrap();
        assert!(shist_ref.matches_block(&sh, &blk), "SealedHistograms must match exact (sh, blk)");
        let blk_clone = blk.clone();
        assert!(shist_ref.matches_block(&sh, &blk_clone), "L1: SealedHistograms must match cloned block with identical lookup tables");
        let mut blk_other = blk.clone();
        blk_other.feed_forward.act[0] ^= 1;
        assert!(!shist_ref.matches_block(&sh, &blk_other), "L1: SealedHistograms must reject block with mutated lookup table");
        assert!(!shist_ref.matches_block(&Shape::toy(), &blk), "SealedHistograms must reject other shape");

        let hb1 = crate::zk::host_fast_w2_hits_for_test();
        let (core1, st1) = run_core(&blk, sw_hit, CoreHints::default());
        let ha1 = crate::zk::host_fast_w2_hits_for_test();
        assert_eq!(fp_text(&core1, st1), text0, "W2 full-hit CoreProof must be bit-identical to baseline");
        assert!(ha1[crate::zk::HF_W2_SEAL_HIST] > hb1[crate::zk::HF_W2_SEAL_HIST], "HF_W2_SEAL_HIST must hit");
        assert!(ha1[crate::zk::HF_W2_TWOTERM_EXP] > hb1[crate::zk::HF_W2_TWOTERM_EXP], "HF_W2_TWOTERM_EXP must hit");
        assert!(ha1[crate::zk::HF_W2_FLAT_W16] > hb1[crate::zk::HF_W2_FLAT_W16], "HF_W2_FLAT_W16 must hit");
        assert!(ha1[crate::zk::HF_W2_ASYNC_DROP] > hb1[crate::zk::HF_W2_ASYNC_DROP], "HF_W2_ASYNC_DROP must hit");
        assert!(ha1[crate::zk::HF_W2_PAR_OPEN] > hb1[crate::zk::HF_W2_PAR_OPEN], "HF_W2_PAR_OPEN must hit");

        // W2 deterministic cross-block mismatch fallback + AD=false: seal against `blk`, prove against
        // `blk_other` whose `feed_forward.act[0]` is flipped (distinct lookup_tables_digest(), while
        // W16R2_RUNG_H24 proves against `accuracy` so the resulting CoreProof stays bit-identical).
        crate::zk::set_host_fast_async_drop_for_test(Some(false));
        let sw_cross = check_lookup_misses_sealed(&sh, &lay, &blk, wit.clone(), false).unwrap();
        let hb2 = crate::zk::host_fast_w2_hits_for_test();
        let fb2 = crate::zk::host_fast_w2_fallbacks_for_test();
        let (core2, st2) = run_core(&blk_other, sw_cross, CoreHints::default());
        let ha2 = crate::zk::host_fast_w2_hits_for_test();
        let fa2 = crate::zk::host_fast_w2_fallbacks_for_test();
        assert_eq!(fp_text(&core2, st2), text0, "W2 cross-block fallback CoreProof must be bit-identical to baseline");
        assert!(fa2[crate::zk::HF_W2_FB_SEAL_HIST] > fb2[crate::zk::HF_W2_FB_SEAL_HIST], "mismatched block must increment HF_W2_FB_SEAL_HIST");
        assert!(ha2[crate::zk::HF_W2_FLAT_W16] > hb2[crate::zk::HF_W2_FLAT_W16]);
        assert!(ha2[crate::zk::HF_W2_PAR_OPEN] > hb2[crate::zk::HF_W2_PAR_OPEN]);
        drop(blk_other);
        drop(blk_clone);
        let _ = &blk;
    }

    #[test]
    fn sealed_histograms_l1_content_binding_and_switch_off() {
        let _lock = crate::zk::host_fast_test_lock();
        struct Reset {
            hf: Option<bool>,
            w2: Option<bool>,
            ad: Option<bool>,
        }
        impl Drop for Reset {
            fn drop(&mut self) {
                crate::zk::set_host_fast_for_test(self.hf);
                crate::zk::set_host_fast_w2_for_test(self.w2);
                crate::zk::set_host_fast_async_drop_for_test(self.ad);
            }
        }
        let _guard = Reset {
            hf: crate::zk::set_host_fast_for_test(Some(false)),
            w2: crate::zk::set_host_fast_w2_for_test(Some(false)),
            ad: crate::zk::set_host_fast_async_drop_for_test(Some(false)),
        };

        let (sh, blk_src, wit) = super::super::range16_tests::rung_case(super::super::shape::W16R2_RUNG_H24);
        let lay = Layout::for_shape(&sh).unwrap();
        let ids = lay.ids();
        let (rows_ep, n_ep) = (sh.endpoint_rows, 1usize << sh.endpoint_log_n);
        let make_io = |p: usize| -> Vec<Fp> {
            let mut d = vec![Fp::ZERO; rows_ep * n_ep];
            for (i, v) in wit.planes[p].iter().enumerate().take(d.len()) {
                d[i] = Fp::from_i64(*v);
            }
            d
        };
        let (ein, eout) = (make_io(ids.at(A_X)), make_io(ids.at(A_X2)));
        let ntt = NttTables::new(ntt_log_at(&sh));
        let prove_fp = |blk_in: &BlockPublic, sw_in: SealedWitness| -> String {
            let mut rng = ZkRng::new(20261125, b"l1-sealed-hist-content-binding");
            let mut tr = tagged_transcript(&sh, b"l1-sealed-hist-content-binding");
            tr.absorb(b"profile", sh.profile.as_bytes());
            tr.absorb(b"schedule", &lay.schedule_digest());
            let mut ph = timing::Phases::start();
            let (mut phases, mut tick) = (Vec::new(), std::time::Instant::now());
            let c = prove_core_sealed(
                &sh,
                &lay,
                blk_in,
                sw_in,
                [ein.as_slice(), eout.as_slice()],
                &ntt,
                &mut rng,
                &mut tr,
                &mut ph,
                &mut phases,
                &mut tick,
                CoreHints::default(),
            )
            .unwrap();
            format!(
                "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
                c.a_root, c.h_root, c.mask_root, c.slots, c.mask_open, c.a_open, c.h_open, c.io_claims, c.order, c.lookups, tr.state()
            )
        };

        // (1) Switch-off (`HL_HOST_FAST_W2=false`): lookup_digest is NEVER computed or initialized.
        let blk_off = blk_src.clone();
        assert!(!blk_off.lookup_digest_is_initialized(), "fresh BlockPublic must start with empty lookup_digest");
        check_lookup_misses(&sh, &lay, &blk_off, &wit).unwrap();
        let fp_base = prove_fp(&blk_off, SealedWitness::unsealed(wit.clone()));
        assert!(!blk_off.lookup_digest_is_initialized(), "HL_HOST_FAST_W2=false path must never initialize lookup_digest");

        // (2) Clone + drop original safety: sealing against `blk_orig`, dropping `blk_orig`, and
        // allocating decoy blocks in between still matches `blk_clone` by content digest and hits
        // `HF_W2_SEAL_HIST` with bit-identical CoreProof.
        crate::zk::set_host_fast_for_test(Some(true));
        crate::zk::set_host_fast_w2_for_test(Some(true));
        let blk_orig = blk_src.clone();
        let sw_clone = check_lookup_misses_sealed(&sh, &lay, &blk_orig, wit.clone(), false).unwrap();
        assert!(blk_orig.lookup_digest_is_initialized(), "check_lookup_misses_sealed must populate lookup_digest");
        let orig_digest = blk_orig.lookup_tables_digest();
        let blk_clone = blk_orig.clone();
        assert!(!blk_clone.lookup_digest_is_initialized(), "Clone must start with fresh OnceLock");
        drop(blk_orig);
        // Exercise allocator reuse after drop with distinct mutated blocks.
        let mut decoy = blk_src.clone();
        decoy.feed_forward.act[1] ^= 1;
        assert!(!sw_clone.hists.as_ref().unwrap().matches_block(&sh, &decoy), "L1: drop-and-realloc distinct block must be rejected");
        drop(decoy);

        assert!(sw_clone.hists.as_ref().unwrap().matches_block(&sh, &blk_clone), "L1: cloned block must match after original is dropped");
        assert_eq!(blk_clone.lookup_tables_digest(), orig_digest);
        let hb = crate::zk::host_fast_w2_hits_for_test();
        let fb = crate::zk::host_fast_w2_fallbacks_for_test();
        let fp_clone = prove_fp(&blk_clone, sw_clone);
        let ha = crate::zk::host_fast_w2_hits_for_test();
        let fa = crate::zk::host_fast_w2_fallbacks_for_test();
        assert_eq!(fp_clone, fp_base, "L1 clone-after-drop hit must produce bit-identical CoreProof");
        assert_eq!(ha[crate::zk::HF_W2_SEAL_HIST] - hb[crate::zk::HF_W2_SEAL_HIST], 1, "clone-after-drop must hit HF_W2_SEAL_HIST");
        assert_eq!(fa[crate::zk::HF_W2_FB_SEAL_HIST] - fb[crate::zk::HF_W2_FB_SEAL_HIST], 0, "clone-after-drop must record 0 seal-hist fallbacks");

        // (3) Single-element mutations in ALL THREE lookup families (`exp`, `act`, `accuracy`) are rejected.
        let sw_ref = check_lookup_misses_sealed(&sh, &lay, &blk_clone, wit.clone(), false).unwrap();
        let shist = sw_ref.hists.as_ref().unwrap();

        // (3a) `attention.exp` single-element mutation
        let mut blk_exp = blk_clone.clone();
        blk_exp.attention.exp[255] = blk_exp.attention.exp[255].wrapping_add(1);
        assert_ne!(blk_exp.lookup_tables_digest(), orig_digest, "L1: exp mutation must change lookup_tables_digest");
        assert!(!shist.matches_block(&sh, &blk_exp), "L1: exp mutation must fail matches_block");

        // (3b) `feed_forward.act` single-element mutation + prove fallback parity
        let mut blk_act = blk_clone.clone();
        blk_act.feed_forward.act[255] ^= 1;
        assert_ne!(blk_act.lookup_tables_digest(), orig_digest, "L1: act mutation must change lookup_tables_digest");
        assert!(!shist.matches_block(&sh, &blk_act), "L1: act mutation must fail matches_block");
        let fb_act = crate::zk::host_fast_w2_fallbacks_for_test();
        let fp_act = prove_fp(&blk_act, sw_ref);
        let fa_act = crate::zk::host_fast_w2_fallbacks_for_test();
        assert_eq!(fp_act, fp_base, "L1 act-mismatch fallback must produce bit-identical CoreProof");
        assert_eq!(fa_act[crate::zk::HF_W2_FB_SEAL_HIST] - fb_act[crate::zk::HF_W2_FB_SEAL_HIST], 1, "L1 act-mismatch must trigger HF_W2_FB_SEAL_HIST");

        // (3c) `accuracy` single-element mutation AND `with_accuracy` cache invalidation
        let sw_ref2 = check_lookup_misses_sealed(&sh, &lay, &blk_clone, wit.clone(), false).unwrap();
        let shist2 = sw_ref2.hists.as_ref().unwrap();
        let acc = blk_clone.accuracy().expect("W16R2_RUNG_H24 carries accuracy");
        let mut mult_mut = acc.multipliers().clone();
        mult_mut.q[0] = if mult_mut.q[0] == 1 { 2 } else { 1 };
        let acc_mut = super::super::accuracy_public::AccuracyPublic::new_with_registry(
            acc.registry(),
            acc.stack(),
            acc.geometry(),
            acc.base(),
            acc.member(),
            mult_mut,
            acc.groups().to_vec(),
            acc.group_ids().to_vec(),
            acc.raw_tables().to_vec(),
        )
        .expect("mutated AccuracyPublic");
        // Explicitly warm lookup_digest BEFORE calling `with_accuracy` to verify cache reset!
        let warmed = blk_clone.clone();
        assert_eq!(warmed.lookup_tables_digest(), orig_digest);
        assert!(warmed.lookup_digest_is_initialized());
        let blk_acc = warmed.with_accuracy(acc_mut);
        assert!(!blk_acc.lookup_digest_is_initialized(), "with_accuracy must clear cached lookup_digest");
        assert_ne!(blk_acc.lookup_tables_digest(), orig_digest, "L1: accuracy mutation must change lookup_tables_digest");
        assert!(!shist2.matches_block(&sh, &blk_acc), "L1: accuracy mutation must fail matches_block");

        // Removing accuracy (`Some` -> `None`) must also change digest and fail matches_block.
        let blk_no_acc = BlockPublic::new(blk_clone.attention().clone(), blk_clone.feed_forward().clone());
        assert_ne!(blk_no_acc.lookup_tables_digest(), orig_digest, "L1: None vs Some(accuracy) must differ");
        assert!(!shist2.matches_block(&sh, &blk_no_acc), "L1: missing accuracy must fail matches_block");

        // (4) Legacy block (`accuracy == None`): clone-after-drop matches, exp/act mutations rejected.
        let (leg_blk, leg_in) = BlockPublic::synthetic_fixture();
        let leg_sh = Shape::toy();
        let leg_lay = Layout::for_shape(&leg_sh).unwrap();
        let leg_wit = super::super::witness::build(leg_blk.attention(), leg_blk.feed_forward(), &leg_in).unwrap();
        let leg_sw = check_lookup_misses_sealed(&leg_sh, &leg_lay, &leg_blk, leg_wit, false).unwrap();
        let leg_clone = leg_blk.clone();
        drop(leg_blk);
        let leg_shist = leg_sw.hists.as_ref().unwrap();
        assert!(leg_shist.matches_block(&leg_sh, &leg_clone), "L1: legacy clone must match after drop");
        let mut leg_exp = leg_clone.clone();
        leg_exp.attention.exp[1] = leg_exp.attention.exp[1].wrapping_add(1);
        assert!(!leg_shist.matches_block(&leg_sh, &leg_exp), "L1: legacy exp mutation must be rejected");
        let mut leg_act = leg_clone.clone();
        leg_act.feed_forward.act[1] ^= 1;
        assert!(!leg_shist.matches_block(&leg_sh, &leg_act), "L1: legacy act mutation must be rejected");
    }
}
