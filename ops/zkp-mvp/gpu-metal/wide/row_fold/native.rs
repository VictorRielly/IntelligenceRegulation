//! Isolated CPU adapter for the first authenticated B6b switch.
//!
//! This is not a proof verifier. The returned scalar and generator targets
//! still require a masked PCS proof against the new commitment.

use super::{
    prove_checked_with, replay, switch, Batch, Channel, CpuRowFoldBackend, FoldError, FoldProof,
    PadPolicy, Pending, Roots, RowFoldBackend, Source,
};
use crate::field::{Fp, Fp2, GENERATOR, P};
use std::borrow::Cow;
use zkp_core::{
    hashtag::{hasher, HashTag, LeafRule},
    kernel::{launch_ordered_checks, launch_tiles, launch_try_tiles},
    merkle::{Digest, MerkleTree},
    ntt::NttTables,
    pcs::{coset_powers, hash_columns_keyed, hash_columns_salted_keyed, salt_leaf_keyed},
    rng::ZkRng,
    transcript::Transcript,
};

mod bat;
mod source;
mod tower;
pub use bat::SwitchBatch;
pub use source::{BoundClaims, SourceClaims, SourceSchedule};
pub use tower::joint::{JointProof, JointSource, JointTower, JointWireShapes, JOINT_OPENING};
pub use tower::{
    BaseColumn, BaseProof, Code, LaterRung, OpenedColumn, Tower, TowerProof, WireShapes,
};

pub const OPENING_PROFILE: &str = "hashline-zk-mr1/b6b-wide-opening-dev-only/1";
/// [D109] Salted-column leaf tower opening profile (J v2).
pub const OPENING_PROFILE_V2: &str = "hashline-zk-mr1/b6b-wide-opening-dev-only/2";
const DEV_CODE_LOG_LIMIT: u32 = 21;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WideEncodeError(pub String);

impl std::fmt::Display for WideEncodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for WideEncodeError {}

/// Prover-only wide-row forward NTT hook (Sol handoff 2026-11-29T18:39:08Z).
pub trait WideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError>;
}

/// Default sequential CPU wide-row encoder (`ntt.forward` per row).
pub struct CpuWideRowEncoder;

impl WideRowEncoder for CpuWideRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        forward_cpu_tiles(coeff_rows, row_log, ntt, false)
    }
}

/// One-row-per-tile CPU schedule (used by W3 and CPU `batch_next`). The data,
/// salts, tree ordering and backend policy for A/H/W2 stay unchanged. Both
/// schedules use the same forward NTT body through the shared D84 launcher.
struct CpuTiledRowEncoder;

impl WideRowEncoder for CpuTiledRowEncoder {
    fn forward_rows(
        &self,
        coeff_rows: &mut [Fp],
        row_log: u32,
        ntt: &NttTables,
    ) -> Result<(), WideEncodeError> {
        forward_cpu_tiles(coeff_rows, row_log, ntt, true)
    }
}

/// Keyed BLAKE3 domain keys for one oracle commitment (`None` = legacy unkeyed).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OracleHashKeys {
    pub column: Option<[u8; 32]>,
    pub leaf: Option<[u8; 32]>,
    pub node: Option<[u8; 32]>,
    pub leaf_rule: LeafRule,
}

/// Immutable input view of one oracle's raw base-field message and pad rows,
/// plus pre-drawn CPU salts and domain keys.
///
/// Row layout (`physical_rows = base_rows + extra_rows`):
/// - Rows `0..base_rows`: `base_message[r * width .. (r + 1) * width]` and
///   `base_pads[r * pads_per_row .. (r + 1) * pads_per_row]`.
/// - Rows `base_rows..physical_rows`: `extra_message[(r - base_rows) * extra_prefix ..]`
///   zero-extended to `width`, and `extra_pads[(r - base_rows) * pads_per_row ..]`.
pub struct OracleCommitInput<'a> {
    pub base_rows: usize,
    pub base_message: &'a [Fp],
    pub base_pads: &'a [Fp],
    pub extra_rows: usize,
    pub extra_prefix: usize,
    pub extra_message: &'a [Fp],
    pub extra_pads: &'a [Fp],
    pub width: usize,
    pub pads_per_row: usize,
    pub code_log: u32,
    pub coset_generator: Fp,
    pub salts: &'a [[u8; 32]],
    pub keys: OracleHashKeys,
}

impl OracleCommitInput<'_> {
    pub fn physical_rows(&self) -> Option<usize> {
        self.base_rows.checked_add(self.extra_rows)
    }

    pub fn domain(&self) -> Option<usize> {
        1usize.checked_shl(self.code_log)
    }

    pub fn validate(&self, ntt: &NttTables) -> Result<(usize, usize), WideCommitError> {
        if self.code_log > ntt.max_log {
            return Err(WideCommitError::Geometry(
                "code_log exceeds NttTables::max_log".into(),
            ));
        }
        let rows = self
            .physical_rows()
            .filter(|&r| r > 0)
            .ok_or_else(|| WideCommitError::Geometry("zero or overflowing physical rows".into()))?;
        let domain = self
            .domain()
            .ok_or_else(|| WideCommitError::Geometry("code_log overflow".into()))?;
        if self.width == 0
            || self.pads_per_row > self.width
            || self
                .width
                .checked_add(self.pads_per_row)
                .map_or(true, |n| n > domain)
            || self.extra_prefix > self.width
            || self.base_rows.checked_mul(self.width) != Some(self.base_message.len())
            || self.base_rows.checked_mul(self.pads_per_row) != Some(self.base_pads.len())
            || self.extra_rows.checked_mul(self.extra_prefix) != Some(self.extra_message.len())
            || self.extra_rows.checked_mul(self.pads_per_row) != Some(self.extra_pads.len())
            || self.salts.len() != domain
            || rows.checked_mul(domain).is_none()
        {
            return Err(WideCommitError::Geometry(
                "inconsistent oracle commit input dimensions".into(),
            ));
        }
        Ok((rows, domain))
    }
}

/// Explicit failure returned by a prover-only [`WideOracleCommitter`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WideCommitError {
    Geometry(String),
    NonCanonical,
    Allocation,
    Backend(String),
}

impl std::fmt::Display for WideCommitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Geometry(m) => write!(f, "wide oracle geometry: {m}"),
            Self::NonCanonical => f.write_str("wide oracle non-canonical word"),
            Self::Allocation => f.write_str("wide oracle allocation failed"),
            Self::Backend(m) => write!(f, "wide oracle backend: {m}"),
        }
    }
}

impl std::error::Error for WideCommitError {}

impl From<WideCommitError> for Error {
    fn from(value: WideCommitError) -> Self {
        match value {
            WideCommitError::Geometry(_) => Self::Geometry,
            WideCommitError::NonCanonical => Self::NonCanonical,
            WideCommitError::Allocation => Self::Allocation,
            WideCommitError::Backend(_) => Self::Backend,
        }
    }
}

/// Prover-only full-oracle commitment seam: coset-scaled coefficient prepare,
/// forward NTT, keyed BLAKE3 column hashing, pre-drawn CPU leaf salting, and
/// keyed Merkle tree build. Verifier/replay paths never touch this trait.
///
/// Contract: implementations MUST reject any word `>= P` in `base_message`,
/// `base_pads`, `extra_message`, or `extra_pads` with
/// `Err(WideCommitError::NonCanonical)` before returning `Ok`, because
/// `CommittedSource` relies on committed words being canonical.
pub trait WideOracleCommitter: Sync {
    fn commit_oracle(
        &self,
        input: &OracleCommitInput<'_>,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError>;
}

/// Reference CPU full-oracle committer matching `Oracle::commit_with` byte-for-byte.
pub struct CpuWideOracleCommitter;

impl WideOracleCommitter for CpuWideOracleCommitter {
    fn commit_oracle(
        &self,
        input: &OracleCommitInput<'_>,
        ntt: &NttTables,
    ) -> Result<(Vec<Fp>, MerkleTree), WideCommitError> {
        let (rows, domain) = input.validate(ntt)?;
        let len = rows
            .checked_mul(domain)
            .ok_or(WideCommitError::Allocation)?;
        let mut encoded = Vec::new();
        encoded
            .try_reserve_exact(len)
            .map_err(|_| WideCommitError::Allocation)?;
        encoded.resize(len, Fp::ZERO);
        let coset = coset_powers(input.coset_generator, domain);
        launch_try_tiles(&mut encoded, domain, |row, codeword| {
            prepare_coeffs_raw(
                codeword,
                input.width,
                input.pads_per_row,
                &coset,
                |c| {
                    if row < input.base_rows {
                        input.base_message[row * input.width + c]
                    } else if c < input.extra_prefix {
                        input.extra_message[(row - input.base_rows) * input.extra_prefix + c]
                    } else {
                        Fp::ZERO
                    }
                },
                |c| {
                    if row < input.base_rows {
                        input.base_pads[row * input.pads_per_row + c]
                    } else {
                        input.extra_pads[(row - input.base_rows) * input.pads_per_row + c]
                    }
                },
            )
        })
        .map_err(|e| match e {
            Error::NonCanonical => WideCommitError::NonCanonical,
            _ => WideCommitError::Geometry("prepare_coeffs_raw failed".into()),
        })?;
        CpuWideRowEncoder
            .forward_rows(&mut encoded, input.code_log, ntt)
            .map_err(|e| WideCommitError::Backend(e.0))?;
        let leaves = match input.keys.leaf_rule {
            LeafRule::TwoStep => {
                let mut leaves = hash_columns_keyed(&encoded, rows, domain, input.keys.column.as_ref());
                const SALT_TILE: usize = 256;
                launch_tiles(&mut leaves, SALT_TILE, |tile, out| {
                    let first = tile * SALT_TILE;
                    for (i, leaf) in out.iter_mut().enumerate() {
                        *leaf = salt_leaf_keyed(leaf, &input.salts[first + i], input.keys.leaf.as_ref());
                    }
                });
                leaves
            }
            LeafRule::SaltedColumn => {
                if input.keys.leaf.is_none() {
                    return Err(WideCommitError::Geometry(
                        "SaltedColumn leaf rule requires a keyed leaf domain".into(),
                    ));
                }
                hash_columns_salted_keyed(&encoded, rows, domain, input.salts, input.keys.leaf.as_ref())
            }
        };
        let tree = MerkleTree::build_keyed(leaves, input.keys.node.as_ref());
        Ok((encoded, tree))
    }
}

fn forward_cpu_tiles(
    coeff_rows: &mut [Fp],
    row_log: u32,
    ntt: &NttTables,
    one_row_per_tile: bool,
) -> Result<(), WideEncodeError> {
    if row_log > ntt.max_log {
        return Err(WideEncodeError("row_log exceeds NttTables::max_log".into()));
    }
    let row_len = 1usize
        .checked_shl(row_log)
        .ok_or_else(|| WideEncodeError("row_log overflow".into()))?;
    if coeff_rows.len() % row_len != 0 {
        return Err(WideEncodeError("misaligned row slice".into()));
    }
    let tile_words = if one_row_per_tile { row_len } else { coeff_rows.len().max(row_len) };
    zkp_core::kernel::launch_tiles(coeff_rows, tile_words, |_, rows| {
        for row in rows.chunks_exact_mut(row_len) {
            ntt.forward(row);
        }
    });
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Geometry,
    NonCanonical,
    Authentication,
    Terminal,
    CallerState,
    Allocation,
    Backend,
    Source(crate::Error),
    Fold(FoldError),
}

impl From<FoldError> for Error {
    fn from(value: FoldError) -> Self {
        match value {
            FoldError::Backend => Self::Backend,
            other => Self::Fold(other),
        }
    }
}

impl From<crate::Error> for Error {
    fn from(value: crate::Error) -> Self {
        Self::Source(value)
    }
}

impl Channel for Transcript {
    fn absorb(&mut self, label: &[u8], bytes: &[u8]) {
        Transcript::absorb(self, label, bytes);
    }
    fn draw(&mut self) -> Fp2 {
        self.challenge_fp2()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Role {
    A,
    H,
    Joint,
    W2,
    W3,
    W4,
    BaseMask,
}

impl Role {
    fn tag_with_rule(self, leaf_rule: LeafRule) -> HashTag {
        let role = match self {
            Self::A => "source-a",
            Self::H => "source-h",
            Self::Joint => "source-joint-classifier-boundary",
            Self::W2 => "switch-w2",
            Self::W3 => "switch-w3",
            Self::W4 => "switch-w4",
            Self::BaseMask => "switch-base-mask",
        };
        match leaf_rule {
            LeafRule::TwoStep => HashTag::for_profile(&format!("{OPENING_PROFILE}/{role}")),
            LeafRule::SaltedColumn => {
                let tag = HashTag::for_profile(&format!("{OPENING_PROFILE_V2}/{role}"));
                debug_assert_eq!(tag.leaf_rule(), LeafRule::SaltedColumn);
                tag
            }
        }
    }
}

/// Read-only view of the tower's derived domain keys for `leaf_rule`:
/// `(block_opening_tag, joint_opening_tag, [(lean_name, role_str, profile_str, tag); 7])`.
pub fn tower_keys_for_rule(
    leaf_rule: LeafRule,
) -> (HashTag, HashTag, [(&'static str, &'static str, String, HashTag); 7]) {
    let block_open = HashTag::for_profile(OPENING_PROFILE);
    let joint_open = HashTag::for_profile(JOINT_OPENING);
    let prefix = match leaf_rule {
        LeafRule::TwoStep => OPENING_PROFILE,
        LeafRule::SaltedColumn => OPENING_PROFILE_V2,
    };
    let entry = |lean_name: &'static str, role_str: &'static str, role: Role| {
        (lean_name, role_str, format!("{prefix}/{role_str}"), role.tag_with_rule(leaf_rule))
    };
    let roles = [
        entry("a", "source-a", Role::A),
        entry("h", "source-h", Role::H),
        entry("joint", "source-joint-classifier-boundary", Role::Joint),
        entry("w2", "switch-w2", Role::W2),
        entry("w3", "switch-w3", Role::W3),
        entry("w4", "switch-w4", Role::W4),
        entry("baseMask", "switch-base-mask", Role::BaseMask),
    ];
    (block_open, joint_open, roles)
}

/// Used only behind the boundary for creating secret native material.
/// Unlike reduction, rejection sampling introduces no field-element bias.
pub struct Coins(ZkRng);

impl Coins {
    pub fn from_os() -> std::io::Result<Self> {
        ZkRng::from_os(OPENING_PROFILE.as_bytes()).map(Self)
    }
    pub fn base(&mut self) -> Fp {
        loop {
            let word = self.0.next_u64();
            if word < P {
                return Fp(word);
            }
        }
    }
    pub fn extension(&mut self) -> Fp2 {
        Fp2::new(self.base(), self.base())
    }
    fn salt(&mut self) -> [u8; 32] {
        self.0.bytes32()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Shape {
    role: Role,
    rows: usize,
    width: usize,
    pads: usize,
    checks: usize,
    code_log: u32,
    leaf_rule: LeafRule,
}

impl Shape {
    pub fn logical_rows(self) -> usize {
        self.rows
    }

    /// Number of base-field words in an authenticated column, including
    /// both physical lanes of any extension-valued mask row.
    pub fn physical_lanes(self) -> usize {
        self.physical_rows().expect("validated commitment geometry")
    }

    pub fn width(self) -> usize {
        self.width
    }

    pub fn pads(self) -> usize {
        self.pads
    }

    pub fn checks(self) -> usize {
        self.checks
    }

    pub fn depth(self) -> u32 {
        self.code_log
    }

    pub fn hash_tag(self) -> HashTag {
        self.role.tag_with_rule(self.leaf_rule)
    }

    pub fn leaf_rule(self) -> LeafRule {
        self.leaf_rule
    }

    fn with_leaf_rule(mut self, leaf_rule: LeafRule) -> Self {
        self.leaf_rule = leaf_rule;
        self
    }

    fn new(
        role: Role,
        rows: usize,
        width: usize,
        policy: PadPolicy,
        code_log: u32,
    ) -> Result<Self, Error> {
        if rows == 0
            || !width.is_power_of_two()
            || width < 2
            || policy.sample_count == 0
            || policy.sample_count > policy.words_per_row
            || policy.words_per_row > width
            || !(2..=DEV_CODE_LOG_LIMIT).contains(&code_log)
            || width
                .checked_add(policy.words_per_row)
                .and_then(|s| s.checked_add(2))
                .is_none_or(|n| n > 1 << code_log)
        {
            return Err(Error::Geometry);
        }
        let s = Self {
            role,
            rows,
            width,
            pads: policy.words_per_row,
            checks: policy.sample_count,
            code_log,
            leaf_rule: LeafRule::TwoStep,
        };
        if matches!(role, Role::W2 | Role::W3) && (rows < 2 || s.fold_mask_words() > width) {
            return Err(Error::Geometry);
        }
        // Bound the exact encoded allocation independently of trusted dimensions.
        s.physical_rows()
            .and_then(|r| r.checked_mul(s.domain()))
            .and_then(|v| v.checked_mul(std::mem::size_of::<Fp>()))
            .filter(|&n| n <= isize::MAX as usize)
            .ok_or(Error::Geometry)?;
        Ok(s)
    }
    fn physical_rows(self) -> Option<usize> {
        match self.role {
            Role::A => Some(self.rows),
            Role::H | Role::Joint => self.rows.checked_add(2), // Two extension lanes for U, outside the H row fold.
            Role::W2 | Role::W3 => self.rows.checked_add(1)?.checked_mul(2),
            Role::W4 | Role::BaseMask => self.rows.checked_mul(2),
        }
    }
    fn row_variables(self) -> usize {
        (usize::BITS - (self.rows - 1).leading_zeros()) as usize
    }
    fn fold_mask_words(self) -> usize {
        1 + 2 * self.row_variables()
    }
    fn domain(self) -> usize {
        1 << self.code_log
    }
    fn absorb(self, tr: &mut Transcript, label: &[u8]) {
        let mut bytes = [0; 40];
        for (out, n) in bytes.chunks_exact_mut(8).zip([
            self.rows,
            self.width,
            self.pads,
            self.checks,
            self.code_log as usize,
        ]) {
            out.copy_from_slice(&(n as u64).to_le_bytes());
        }
        tr.absorb(label, &bytes);
    }
}

/// Dimensions chosen by the verifier, never by the proof. U is an extra
/// extension-field row in H, not a term in the row fold. It uses H's
/// divisor z^n - 1, its own fresh pads, and zero coefficients beyond the
/// 2k+1 U words. The switch can have a different domain.
pub struct Geometry {
    a: Shape,
    h: Shape,
    w2: Shape,
    switch: switch::Geometry,
    row_variables: usize,
    mask_words: usize,
    source: PadPolicy,
}

impl Geometry {
    pub fn new(
        batch: &Batch<'_>,
        source: PadPolicy,
        source_log: u32,
        next_width: usize,
        next: PadPolicy,
        next_log: u32,
    ) -> Result<Self, Error> {
        Self::from_layouts(batch.union.ok_or(Error::Geometry)?, source, source_log, next_width, next, next_log)
    }

    /// Construct verifier-owned commitment geometry before any slot claims
    /// exist, so A is committed before LogUp and H before slot challenges.
    pub fn from_layouts(
        union: crate::RowUnion,
        source: PadPolicy,
        source_log: u32,
        next_width: usize,
        next: PadPolicy,
        next_log: u32,
    ) -> Result<Self, Error> {
        let width = 1usize
            .checked_shl(union.a.width_log)
            .ok_or(Error::Geometry)?;
        let extent = union
            .rows
            .checked_next_power_of_two()
            .ok_or(Error::Geometry)?;
        let k = extent.trailing_zeros() as usize;
        let a = Shape::new(Role::A, union.a.rows, width, source, source_log)?;
        let h = Shape::new(Role::H, union.h.rows, width, source, source_log)?;
        let mask_words = 2 * k + 1;
        if k == 0 || mask_words > width {
            return Err(Error::Geometry);
        }
        let switch = switch::Geometry::new(a.width, a.pads, mask_words + h.pads, next_width, next)?;
        let w2 = Shape::new(Role::W2, switch.rows(), next_width, next, next_log)?;
        Ok(Self {
            a,
            h,
            w2,
            switch,
            row_variables: k,
            mask_words,
            source,
        })
    }

    fn check_batch(&self, batch: &Batch<'_>) -> Result<(), Error> {
        let union = batch.union.ok_or(Error::Geometry)?;
        if self.a.rows != union.a.rows
            || self.h.rows != union.h.rows
            || self.a.width != batch.width
            || self.row_variables != batch.k
        {
            return Err(Error::Geometry);
        }
        Ok(())
    }

    /// Parent context must already bind the block statement, ordered A then H
    /// commitments, actual slot claims and BAT draws. This adapter does not
    /// manufacture those claims or alter the installed block transcript.
    fn transcript(&self, parent: Digest) -> Transcript {
        let tag = HashTag::for_profile(OPENING_PROFILE);
        let mut tr =
            Transcript::new_tagged(OPENING_PROFILE.as_bytes(), *tag.transcript_key().unwrap());
        tr.absorb(b"b6b-native-rung-parent", &parent);
        self.a.absorb(&mut tr, b"b6b-a-geometry");
        self.h.absorb(&mut tr, b"b6b-h-geometry");
        tr.absorb_u64(b"b6b-u-coefficients-in-h", self.mask_words as u64);
        self.w2.absorb(&mut tr, b"b6b-w2-geometry");
        tr
    }

    fn source_positions(&self, tr: &mut Transcript, w2_root: &Digest) -> Vec<usize> {
        tr.absorb(b"b6b-bind-w2-before-old-positions", w2_root);
        tr.challenge_indices(self.a.checks, self.a.domain())
    }

    /// Layout of one old position without duplicate indices across roles.
    pub fn old_position_bytes(&self) -> usize {
        8 + [self.a, self.h]
            .into_iter()
            .map(|s| 8 * s.physical_rows().unwrap() + 32 + 32 * s.code_log as usize)
            .sum::<usize>()
    }

    pub fn first_shapes(&self) -> (Shape, Shape, Shape) {
        (self.a, self.h, self.w2)
    }

    pub fn first_fold_rounds(&self) -> usize {
        self.row_variables
    }

    /// [D109] Select the leaf-hashing rule on `A`, `H`, and `W2` shapes.
    pub fn with_leaf_rule(mut self, leaf_rule: LeafRule) -> Self {
        self.a = self.a.with_leaf_rule(leaf_rule);
        self.h = self.h.with_leaf_rule(leaf_rule);
        self.w2 = self.w2.with_leaf_rule(leaf_rule);
        self
    }
}

struct Oracle {
    shape: Shape,
    encoded: Vec<Fp>,
    salts: Vec<[u8; 32]>,
    tree: MerkleTree,
}

/// Coefficient basis, not the installed evaluation-basis PCS encoder:
/// fills coset-scaled coefficients of D(z) + (z^n - 1)P(z) before forward NTT.
fn prepare_coeffs_raw(
    out: &mut [Fp],
    width: usize,
    pads_per_row: usize,
    coset: &[Fp],
    message: impl Fn(usize) -> Fp,
    pads: impl Fn(usize) -> Fp,
) -> Result<(), Error> {
    for (i, coefficient) in out[..width].iter_mut().enumerate() {
        *coefficient = message(i);
        if coefficient.0 >= P {
            return Err(Error::NonCanonical);
        }
    }
    for i in 0..pads_per_row {
        let p = pads(i);
        if p.0 >= P {
            return Err(Error::NonCanonical);
        }
        out[i] = out[i].sub(p);
        out[width + i] = p;
    }
    for (v, &z) in out.iter_mut().zip(coset) {
        *v = v.mul(z);
    }
    Ok(())
}

fn prepare_coeffs(
    out: &mut [Fp],
    shape: Shape,
    coset: &[Fp],
    message: impl Fn(usize) -> Fp,
    pads: impl Fn(usize) -> Fp,
) -> Result<(), Error> {
    prepare_coeffs_raw(out, shape.width, shape.pads, coset, message, pads)
}

impl Oracle {
    fn commit(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp + Sync,
        pads: impl Fn(usize, usize) -> Fp + Sync,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<Self, Error> {
        Self::commit_with(shape, message, pads, ntt, coins, &CpuWideRowEncoder)
    }

    fn commit_with(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp + Sync,
        pads: impl Fn(usize, usize) -> Fp + Sync,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<Self, Error> {
        if ntt.max_log < shape.code_log {
            return Err(Error::Geometry);
        }
        let size = shape.domain();
        let rows = shape.physical_rows().ok_or(Error::Geometry)?;
        let len = rows * size;
        let mut encoded = Vec::new();
        encoded
            .try_reserve_exact(len)
            .map_err(|_| Error::Allocation)?;
        encoded.resize(len, Fp::ZERO);
        let coset = coset_powers(Fp::new(GENERATOR), size);
        launch_try_tiles(&mut encoded, size, |row, codeword| {
            prepare_coeffs(codeword, shape, &coset, |i| message(row, i), |i| pads(row, i))
        })?;
        encoder
            .forward_rows(&mut encoded, shape.code_log, ntt)
            .map_err(|_| Error::Backend)?;
        let tag = shape.hash_tag();
        let mut salts = Vec::new();
        salts
            .try_reserve_exact(size)
            .map_err(|_| Error::Allocation)?;
        // Preserve the contiguous RNG draw stream. Salting and all column
        // hashes are pure once these words and the key are fixed.
        salts.resize_with(size, || coins.salt());
        let leaves = match tag.leaf_rule() {
            LeafRule::TwoStep => {
                let mut leaves = hash_columns_keyed(&encoded, rows, size, tag.column_key());
                const SALT_TILE: usize = 256;
                launch_tiles(&mut leaves, SALT_TILE, |tile, out| {
                    let first = tile * SALT_TILE;
                    for (i, leaf) in out.iter_mut().enumerate() {
                        *leaf = salt_leaf_keyed(leaf, &salts[first + i], tag.leaf_key());
                    }
                });
                leaves
            }
            LeafRule::SaltedColumn => {
                if tag.leaf_key().is_none() {
                    return Err(Error::Geometry);
                }
                hash_columns_salted_keyed(&encoded, rows, size, &salts, tag.leaf_key())
            }
        };
        let tree = MerkleTree::build_keyed(leaves, tag.node_key());
        Ok(Self {
            shape,
            encoded,
            salts,
            tree,
        })
    }

    fn commit_with_committer(
        shape: Shape,
        base_rows: usize,
        base_message: &[Fp],
        base_pads: &[Fp],
        extra_rows: usize,
        extra_prefix: usize,
        extra_message: &[Fp],
        extra_pads: &[Fp],
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
    ) -> Result<Self, Error> {
        if ntt.max_log < shape.code_log {
            return Err(Error::Geometry);
        }
        let size = shape.domain();
        let rows = shape.physical_rows().ok_or(Error::Geometry)?;
        if base_rows.checked_add(extra_rows) != Some(rows) {
            return Err(Error::Geometry);
        }
        // Pre-draw salts on CPU in the exact original order before invoking any
        // prover backend; no randomness is ever drawn on a device.
        let mut salts = Vec::new();
        salts
            .try_reserve_exact(size)
            .map_err(|_| Error::Allocation)?;
        salts.resize_with(size, || coins.salt());
        let tag = shape.hash_tag();
        let keys = OracleHashKeys {
            column: tag.column_key().copied(),
            leaf: tag.leaf_key().copied(),
            node: tag.node_key().copied(),
            leaf_rule: tag.leaf_rule(),
        };
        let input = OracleCommitInput {
            base_rows,
            base_message,
            base_pads,
            extra_rows,
            extra_prefix,
            extra_message,
            extra_pads,
            width: shape.width,
            pads_per_row: shape.pads,
            code_log: shape.code_log,
            coset_generator: Fp::new(GENERATOR),
            salts: &salts,
            keys,
        };
        let (encoded, tree) = committer.commit_oracle(&input, ntt)?;
        if encoded.len() != rows * size || tree.num_leaves() != size {
            return Err(Error::Backend);
        }
        Ok(Self {
            shape,
            encoded,
            salts,
            tree,
        })
    }
    fn root(&self) -> Digest {
        self.tree.root()
    }
    fn open(&self, at: usize) -> Column {
        Column {
            words: self
                .encoded
                .chunks_exact(self.shape.domain())
                .map(|row| row[at])
                .collect(),
            salt: self.salts[at],
            path: self.tree.path(at),
        }
    }
}

#[derive(Clone)]
pub struct Column {
    pub words: Vec<Fp>,
    pub salt: [u8; 32],
    pub path: Vec<Digest>,
}

fn authenticate(shape: Shape, root: &Digest, at: usize, opening: &Column) -> Result<(), Error> {
    if at >= shape.domain()
        || Some(opening.words.len()) != shape.physical_rows()
        || opening.path.len() != shape.code_log as usize
    {
        return Err(Error::Geometry);
    }
    let tag = shape.hash_tag();
    for &word in &opening.words {
        if word.0 >= P {
            return Err(Error::NonCanonical);
        }
    }
    let leaf = match tag.leaf_rule() {
        LeafRule::TwoStep => {
            let mut hash = hasher(tag.column_key());
            for &word in &opening.words {
                hash.update(&word.to_bytes());
            }
            salt_leaf_keyed(hash.finalize().as_bytes(), &opening.salt, tag.leaf_key())
        }
        LeafRule::SaltedColumn => {
            if tag.leaf_key().is_none() {
                return Err(Error::Geometry);
            }
            let mut hash = hasher(tag.leaf_key());
            hash.update(&opening.salt);
            for &word in &opening.words {
                hash.update(&word.to_bytes());
            }
            *hash.finalize().as_bytes()
        }
    };
    if !MerkleTree::verify_path_keyed(root, at, &leaf, &opening.path, tag.node_key()) {
        return Err(Error::Authentication);
    }
    Ok(())
}

/// The A/H source messages are supplied by the native caller after it has
/// sampled the compact site masks and unused fill. This object draws its
/// own RS pads, commits, and retains only the material needed for the rung.
pub struct CommittedSource<'a> {
    oracle: Oracle,
    message: Cow<'a, [Fp]>,
    pads: Vec<Fp>,
    mask: Vec<Fp2>,
}

/// A borrow of the exact message and pad words checked by the A/H commits.
/// The tuple field and constructor are private to this module. Outside it, a
/// raw `Source` cannot be used as this capability.
pub(super) struct CheckedFoldSource<'s>(Source<'s>);

impl<'s> CheckedFoldSource<'s> {
    fn from_committed(a: &'s CommittedSource<'_>, h: &'s CommittedSource<'_>) -> Self {
        // `source` constructs these immutable words only after `commit_with`.
        // Its `prepare_coeffs` admits every message and pad before calling any
        // CPU or device encoder. The encoder can only mutate a separate image.
        Self(Source {
            a_message: &a.message,
            h_message: &h.message,
            a_pads: &a.pads,
            h_pads: &h.pads,
        })
    }

    pub(super) fn view(&self) -> Source<'s> {
        self.0
    }
}

impl CommittedSource<'_> {
    pub fn root(&self) -> Digest {
        self.oracle.root()
    }

    /// Read-only view of the committed packed message words. On `/2`, the
    /// contiguous prefix `[..original_words]` is identical to the native data
    /// words so callers can borrow without retaining a duplicate allocation.
    pub fn message(&self) -> &[Fp] {
        &self.message
    }

    /// Owned payload bytes for the host's ahead-of-LogUp cache accounting.
    /// A borrowed source message stays in the caller's memory budget.
    pub fn owned_host_bytes(&self) -> usize {
        let messages = match &self.message {
            Cow::Borrowed(_) => 0,
            Cow::Owned(words) => words.capacity(),
        };
        (messages + self.pads.capacity() + self.oracle.encoded.capacity())
            * std::mem::size_of::<Fp>()
            + self.mask.capacity() * std::mem::size_of::<Fp2>()
            + (self.oracle.salts.capacity() + 2 * self.oracle.tree.num_leaves() - 1) * 32
    }
}

fn source<'a>(
    shape: Shape,
    message: Cow<'a, [Fp]>,
    mask_words: usize,
    ntt: &NttTables,
    coins: &mut Coins,
    encoder: &dyn WideRowEncoder,
) -> Result<CommittedSource<'a>, Error> {
    if shape.rows.checked_mul(shape.width) != Some(message.len()) {
        return Err(Error::Geometry);
    }
    let pad_len = shape.rows * shape.pads;
    let mut pads = Vec::new();
    pads.try_reserve_exact(pad_len)
        .map_err(|_| Error::Allocation)?;
    pads.resize_with(pad_len, || coins.base());
    let mask: Vec<_> = (0..if matches!(shape.role, Role::H | Role::Joint) {
        mask_words + shape.pads
    } else {
        0
    })
        .map(|_| coins.extension())
        .collect();
    let oracle = Oracle::commit_with(
        shape,
        |r, c| {
            if r < shape.rows {
                message[r * shape.width + c]
            } else if c < mask_words {
                lane(mask[c], r - shape.rows)
            } else {
                Fp::ZERO
            }
        },
        |r, c| {
            if r < shape.rows {
                pads[r * shape.pads + c]
            } else {
                lane(mask[mask_words + c], r - shape.rows)
            }
        },
        ntt,
        coins,
        encoder,
    )?;
    Ok(CommittedSource {
        oracle,
        message,
        pads,
        mask,
    })
}

fn source_with_committer<'a>(
    shape: Shape,
    message: Cow<'a, [Fp]>,
    mask_words: usize,
    ntt: &NttTables,
    coins: &mut Coins,
    committer: &dyn WideOracleCommitter,
) -> Result<CommittedSource<'a>, Error> {
    if shape.rows.checked_mul(shape.width) != Some(message.len()) {
        return Err(Error::Geometry);
    }
    let pad_len = shape.rows * shape.pads;
    let mut pads = Vec::new();
    pads.try_reserve_exact(pad_len)
        .map_err(|_| Error::Allocation)?;
    pads.resize_with(pad_len, || coins.base());
    let has_mask = shape.role == Role::H;
    let mask: Vec<_> = (0..if has_mask {
        mask_words + shape.pads
    } else {
        0
    })
        .map(|_| coins.extension())
        .collect();
    let (extra_rows, extra_prefix, extra_message, extra_pads) = if has_mask {
        let mut em = Vec::with_capacity(2 * mask_words);
        for l in 0..2 {
            for c in 0..mask_words {
                em.push(lane(mask[c], l));
            }
        }
        let mut ep = Vec::with_capacity(2 * shape.pads);
        for l in 0..2 {
            for c in 0..shape.pads {
                ep.push(lane(mask[mask_words + c], l));
            }
        }
        (2usize, mask_words, em, ep)
    } else {
        (0usize, 0usize, Vec::new(), Vec::new())
    };
    let oracle = Oracle::commit_with_committer(
        shape,
        shape.rows,
        &message,
        &pads,
        extra_rows,
        extra_prefix,
        &extra_message,
        &extra_pads,
        ntt,
        coins,
        committer,
    )?;
    Ok(CommittedSource {
        oracle,
        message,
        pads,
        mask,
    })
}

impl Geometry {
    pub fn commit_a<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<CommittedSource<'a>, Error> {
        source(self.a, Cow::Borrowed(message), 0, ntt, coins, &CpuWideRowEncoder)
    }
    pub fn commit_h<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<CommittedSource<'a>, Error> {
        source(self.h, Cow::Borrowed(message), self.mask_words, ntt, coins, &CpuWideRowEncoder)
    }
    pub fn commit_a_with<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<CommittedSource<'a>, Error> {
        source(self.a, Cow::Borrowed(message), 0, ntt, coins, encoder)
    }
    pub fn commit_h_with<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<CommittedSource<'a>, Error> {
        source(self.h, Cow::Borrowed(message), self.mask_words, ntt, coins, encoder)
    }
    pub fn commit_a_with_committer<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
    ) -> Result<CommittedSource<'a>, Error> {
        source_with_committer(self.a, Cow::Borrowed(message), 0, ntt, coins, committer)
    }
    pub fn commit_h_with_committer<'a>(
        &self,
        message: &'a [Fp],
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
    ) -> Result<CommittedSource<'a>, Error> {
        source_with_committer(
            self.h,
            Cow::Borrowed(message),
            self.mask_words,
            ntt,
            coins,
            committer,
        )
    }

    /// Own the compact source words across the native prover's pre-LogUp
    /// stage without a self-referential borrow of its staging buffer.
    pub fn commit_a_owned(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<CommittedSource<'static>, Error> {
        source(self.a, Cow::Owned(message), 0, ntt, coins, &CpuWideRowEncoder)
    }

    pub fn commit_h_owned(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<CommittedSource<'static>, Error> {
        source(self.h, Cow::Owned(message), self.mask_words, ntt, coins, &CpuWideRowEncoder)
    }

    pub fn commit_a_owned_with(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<CommittedSource<'static>, Error> {
        source(self.a, Cow::Owned(message), 0, ntt, coins, encoder)
    }

    pub fn commit_h_owned_with(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<CommittedSource<'static>, Error> {
        source(self.h, Cow::Owned(message), self.mask_words, ntt, coins, encoder)
    }

    pub fn commit_a_owned_with_committer(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
    ) -> Result<CommittedSource<'static>, Error> {
        source_with_committer(self.a, Cow::Owned(message), 0, ntt, coins, committer)
    }

    pub fn commit_h_owned_with_committer(
        &self,
        message: Vec<Fp>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
    ) -> Result<CommittedSource<'static>, Error> {
        source_with_committer(
            self.h,
            Cow::Owned(message),
            self.mask_words,
            ntt,
            coins,
            committer,
        )
    }
}

fn lane(v: Fp2, lane_index: usize) -> Fp {
    if lane_index == 0 {
        v.c0
    } else {
        v.c1
    }
}

#[derive(Clone)]
pub struct OldColumn {
    pub at: usize,
    pub a: Column,
    pub h: Column,
}

#[derive(Clone)]
pub struct Rung {
    pub w2_root: Digest,
    pub fold: FoldProof,
    pub old_columns: Vec<OldColumn>,
}

pub struct ProverSwitch {
    pub witness: switch::OracleWitness,
    oracle: Oracle,
    mask: Vec<Fp2>,
}

impl ProverSwitch {
    pub fn open(&self, at: usize) -> Result<Column, Error> {
        if at >= self.oracle.shape.domain() {
            return Err(Error::Geometry);
        }
        Ok(self.oracle.open(at))
    }
}

fn commit_switch(
    shape: Shape,
    witness: switch::OracleWitness,
    ntt: &NttTables,
    coins: &mut Coins,
) -> Result<ProverSwitch, Error> {
    commit_switch_with(shape, witness, ntt, coins, &CpuWideRowEncoder)
}

fn commit_switch_with(
    shape: Shape,
    witness: switch::OracleWitness,
    ntt: &NttTables,
    coins: &mut Coins,
    encoder: &dyn WideRowEncoder,
) -> Result<ProverSwitch, Error> {
    let prefix = match shape.role {
        Role::W2 | Role::W3 => shape.fold_mask_words(),
        Role::W4 => 0,
        _ => return Err(Error::Geometry),
    };
    let mask: Vec<_> = (0..if prefix == 0 { 0 } else { prefix + shape.pads })
        .map(|_| coins.extension())
        .collect();
    let oracle = Oracle::commit_with(
        shape,
        |r, c| {
            let (r, l) = (r / 2, r % 2);
            if r < shape.rows {
                lane(witness.row(r).expect("validated switch dimensions").0[c], l)
            } else {
                lane(
                    mask.get(c)
                        .copied()
                        .filter(|_| c < prefix)
                        .unwrap_or(Fp2::ZERO),
                    l,
                )
            }
        },
        |r, c| {
            let (r, l) = (r / 2, r % 2);
            if r < shape.rows {
                lane(witness.row(r).expect("validated switch dimensions").1[c], l)
            } else {
                lane(mask[prefix + c], l)
            }
        },
        ntt,
        coins,
        encoder,
    )?;
    Ok(ProverSwitch {
        witness,
        oracle,
        mask,
    })
}

fn commit_switch_with_committer(
    shape: Shape,
    witness: switch::OracleWitness,
    ntt: &NttTables,
    coins: &mut Coins,
    committer: &dyn WideOracleCommitter,
) -> Result<ProverSwitch, Error> {
    let prefix = match shape.role {
        Role::W2 | Role::W3 => shape.fold_mask_words(),
        Role::W4 => 0,
        _ => return Err(Error::Geometry),
    };
    let mask: Vec<_> = (0..if prefix == 0 { 0 } else { prefix + shape.pads })
        .map(|_| coins.extension())
        .collect();
    let base_rows = shape.rows.checked_mul(2).ok_or(Error::Geometry)?;
    let mut base_message = Vec::new();
    base_message
        .try_reserve_exact(base_rows * shape.width)
        .map_err(|_| Error::Allocation)?;
    let mut base_pads = Vec::new();
    base_pads
        .try_reserve_exact(base_rows * shape.pads)
        .map_err(|_| Error::Allocation)?;
    for r in 0..shape.rows {
        let (msg, pad) = witness.row(r)?;
        for l in 0..2 {
            base_message.extend(msg.iter().map(|&v| lane(v, l)));
            base_pads.extend(pad.iter().map(|&v| lane(v, l)));
        }
    }
    let (extra_rows, extra_prefix, extra_message, extra_pads) = if prefix > 0 {
        let mut em = Vec::with_capacity(2 * prefix);
        let mut ep = Vec::with_capacity(2 * shape.pads);
        for l in 0..2 {
            for c in 0..prefix {
                em.push(lane(mask[c], l));
            }
            for c in 0..shape.pads {
                ep.push(lane(mask[prefix + c], l));
            }
        }
        (2usize, prefix, em, ep)
    } else {
        (0usize, 0usize, Vec::new(), Vec::new())
    };
    let oracle = Oracle::commit_with_committer(
        shape,
        base_rows,
        &base_message,
        &base_pads,
        extra_rows,
        extra_prefix,
        &extra_message,
        &extra_pads,
        ntt,
        coins,
        committer,
    )?;
    Ok(ProverSwitch {
        witness,
        oracle,
        mask,
    })
}

impl Geometry {
    pub fn prove_first(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
    ) -> Result<(Rung, ProverSwitch), Error> {
        self.prove_first_with(batch, parent, a, h, ntt, coins, &CpuWideRowEncoder)
    }

    pub fn prove_first_with(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
    ) -> Result<(Rung, ProverSwitch), Error> {
        self.prove_first_with_fold(
            batch,
            parent,
            a,
            h,
            ntt,
            coins,
            encoder,
            &CpuRowFoldBackend,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_first_with_fold(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        encoder: &dyn WideRowEncoder,
        first_fold: &dyn RowFoldBackend,
    ) -> Result<(Rung, ProverSwitch), Error> {
        self.prove_first_inner(batch, parent, a, h, ntt, coins, first_fold, |shape, witness, ntt, coins| {
            commit_switch_with(shape, witness, ntt, coins, encoder)
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn prove_first_with_committer(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        committer: &dyn WideOracleCommitter,
        first_fold: &dyn RowFoldBackend,
    ) -> Result<(Rung, ProverSwitch), Error> {
        self.prove_first_inner(batch, parent, a, h, ntt, coins, first_fold, |shape, witness, ntt, coins| {
            commit_switch_with_committer(shape, witness, ntt, coins, committer)
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_first_inner(
        &self,
        batch: &Batch<'_>,
        parent: Digest,
        a: &CommittedSource<'_>,
        h: &CommittedSource<'_>,
        ntt: &NttTables,
        coins: &mut Coins,
        first_fold: &dyn RowFoldBackend,
        commit_w2: impl FnOnce(Shape, switch::OracleWitness, &NttTables, &mut Coins) -> Result<ProverSwitch, Error>,
    ) -> Result<(Rung, ProverSwitch), Error> {
        self.check_batch(batch)?;
        if a.oracle.shape != self.a
            || h.oracle.shape != self.h
            || h.mask.len() != self.mask_words + self.h.pads
        {
            return Err(Error::Geometry);
        }
        let mut tr = self.transcript(parent);
        // Both transcript roles refer to the same H root. Its final two
        // physical lanes are authenticated together with the base H rows.
        let roots = Roots {
            a: a.root(),
            h: h.root(),
            mask: h.root(),
        };
        let start = CheckedFoldSource::from_committed(a, h);
        let (fold, _, folded_source) = prove_checked_with(
            batch,
            self.source,
            start,
            roots,
            &h.mask[..self.mask_words],
            &mut tr,
            first_fold,
        )?;
        let witness = self
            .switch
            .pack(folded_source, &h.mask, || coins.extension())?;
        let switched = commit_w2(self.w2, witness, ntt, coins)?;
        let w2_root = switched.oracle.root();
        let old_columns = self
            .source_positions(&mut tr, &w2_root)
            .into_iter()
            .map(|at| OldColumn {
                at,
                a: a.oracle.open(at),
                h: h.oracle.open(at),
            })
            .collect();
        Ok((
            Rung {
                w2_root,
                fold,
                old_columns,
            },
            switched,
        ))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GeneratorTarget {
    pub at: usize,
    pub folded_source: Fp2,
    pub u: Fp2,
}

/// Every target refers to exactly this W2 root. The verifier still has to
/// prove that its evaluations and scalar target hold on the same W2 data.
pub struct PendingSwitch<'g, 'b, 'claims> {
    geometry: &'g Geometry,
    batch: &'b Batch<'claims>,
    root: Digest,
    scalar: Pending,
    generators: Vec<GeneratorTarget>,
    transcript: Transcript,
}

impl PendingSwitch<'_, '_, '_> {
    pub fn root(&self) -> Digest {
        self.root
    }
    pub fn scalar_target(&self) -> Fp2 {
        self.scalar.target
    }
    pub fn generators(&self) -> &[GeneratorTarget] {
        &self.generators
    }

    /// The next stage can continue from this binding, without starting a new
    /// independent Fiat–Shamir transcript that forgets the sample positions.
    pub fn transcript(&self) -> Transcript {
        Transcript::clone_state(&self.transcript)
    }

    pub fn verify_w2_column(&self, at: usize, opening: &Column) -> Result<(), Error> {
        authenticate(self.geometry.w2, &self.root, at, opening)
    }

    pub fn target_weight(&self, row: usize, col: usize) -> Result<Fp2, Error> {
        Ok(self
            .geometry
            .switch
            .carried_target_weight(self.batch, &self.scalar, row, col)?)
    }

    pub fn source_weight(&self, at: usize, row: usize, col: usize) -> Result<Fp, Error> {
        Ok(self
            .geometry
            .switch
            .source_generator_weight(self.geometry.a.code_log, at, row, col)?)
    }

    /// This includes the entirety of the U message and its original pads.
    /// W2's independent pads have no coordinate in either old generator.
    pub fn u_weight(&self, at: usize, row: usize, col: usize) -> Result<Fp, Error> {
        let g = self.geometry;
        if at >= g.h.domain() || row >= g.w2.rows || col >= g.w2.width {
            return Err(Error::Geometry);
        }
        let base = g.a.width + g.a.pads;
        let flat = row * g.w2.width + col;
        if flat < base || flat >= base + g.mask_words + g.h.pads {
            return Ok(Fp::ZERO);
        }
        let z = Fp::new(GENERATOR).mul(Fp::two_adic_root(g.h.code_log).pow(at as u64));
        let offset = flat - base;
        Ok(if offset < g.mask_words {
            z.pow(offset as u64)
        } else {
            z.pow(g.h.width as u64)
                .sub(Fp::ONE)
                .mul(z.pow((offset - g.mask_words) as u64))
        })
    }
}

impl Geometry {
    pub fn replay_first<'g, 'b, 'claims>(
        &'g self,
        batch: &'b Batch<'claims>,
        parent: Digest,
        a_root: Digest,
        h_root: Digest,
        proof: &Rung,
    ) -> Result<PendingSwitch<'g, 'b, 'claims>, Error> {
        self.check_batch(batch)?;
        let roots = Roots {
            a: a_root,
            h: h_root,
            mask: h_root,
        };
        let mut tr = self.transcript(parent);
        let scalar = replay(batch, self.source, roots, &proof.fold, &mut tr)?;
        let positions = self.source_positions(&mut tr, &proof.w2_root);
        if proof.old_columns.len() != positions.len() {
            return Err(Error::Geometry);
        }
        let generators = launch_ordered_checks(positions.len(), |i| {
            let (at, opened) = (positions[i], &proof.old_columns[i]);
            if at != opened.at {
                return Err(Error::Authentication);
            }
            authenticate(self.a, &a_root, at, &opened.a)?;
            authenticate(self.h, &h_root, at, &opened.h)?;
            let (h, u) = opened.h.words.split_at(self.h.rows);
            Ok(GeneratorTarget {
                at,
                folded_source: batch.fold_source_column(&scalar, &opened.a.words, h)?,
                u: Fp2::new(u[0], u[1]),
            })
        })?;
        // Explicitly bind the public targets before any future BAT draws.
        tr.absorb_fp2(b"b6b-w2-scalar-target", &[scalar.target]);
        for g in &generators {
            tr.absorb_u64(b"b6b-w2-old-index", g.at as u64);
            tr.absorb_fp2(b"b6b-w2-old-targets", &[g.folded_source, g.u]);
        }
        Ok(PendingSwitch {
            geometry: self,
            batch,
            root: proof.w2_root,
            scalar,
            generators,
            transcript: tr,
        })
    }
}

#[cfg(test)]
mod tests;
