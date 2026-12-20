//! A verifier position tag from two draws on a discarded transcript copy.
use crate::{Digest, Fp2, StepHash, Transcript};

pub fn join(first: &[u8; 16], second: &[u8; 16]) -> Digest {
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(first);
    out[16..].copy_from_slice(second);
    out
}

pub fn pack(first: Fp2, second: Fp2) -> Digest {
    join(&first.to_bytes(), &second.to_bytes())
}

pub fn tag<H: StepHash>(hash: &H, tr: &Transcript) -> Digest {
    let mut copy = Transcript { state: tr.state, counter: tr.counter, key: tr.key };
    let first = copy.challenge_fp2(hash);
    let second = copy.challenge_fp2(hash);
    pack(first, second)
}
