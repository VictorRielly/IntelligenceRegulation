//! Compact-profile block header over the already checked serial transcript.
//! The caller supplies the trusted tower's wire geometry and decoded roots.
use crate::{Digest, Fp2, StepHash, Transcript};

pub struct SourceShape {
    pub lanes: u64,
    pub width_log: u64,
    pub data_rows: u64,
    pub code_log: u64,
    pub pads: u64,
}

pub struct Challenges {
    pub beta: Fp2,
    pub gamma: Fp2,
    pub alpha: Fp2,
}

pub fn word<H: StepHash>(hash: &H, tr: &mut Transcript, label: &[u8], value: u64) {
    tr.absorb(hash, label, &value.to_le_bytes());
}

pub fn source<H: StepHash>(hash: &H, tr: &mut Transcript, is_h: bool, root: &Digest, s: &SourceShape) {
    let label: &[u8] = if is_h { b"H" } else { b"A" };
    tr.absorb(hash, label, root);
    word(hash, tr, b"rows", s.lanes);
    word(hash, tr, b"log-cols", s.width_log);
    word(hash, tr, b"b6b-source-data-rows", s.data_rows);
    word(hash, tr, b"b6b-source-code-log", s.code_log);
    word(hash, tr, b"b6b-source-pads", s.pads);
}

pub fn draws<H: StepHash>(hash: &H, tr: &mut Transcript) -> Challenges {
    let beta = tr.challenge_fp2(hash);
    let gamma = tr.challenge_fp2(hash);
    let alpha = tr.challenge_fp2(hash);
    Challenges { beta, gamma, alpha }
}

pub fn begin<H: StepHash>(
    hash: &H, tr: &mut Transcript,
    a_root: &Digest, mask_root: &Digest, h_root: &Digest,
    a_shape: &SourceShape, h_shape: &SourceShape,
) -> Challenges {
    source(hash, tr, false, a_root, a_shape);
    tr.absorb(hash, b"M", mask_root);
    let result = draws(hash, tr);
    source(hash, tr, true, h_root, h_shape);
    result
}
