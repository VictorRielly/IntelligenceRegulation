//! Verifier-side Fiat-Shamir transcript from `zkp-core/src/transcript.rs`
//! (lines 17-202), omitting only prover-only `RoundMask` (`dyn Trait`) and
//! opt-in `rayon` parallel absorb (`par_absorb`, off by default).

use crate::blake3;
use crate::field::{Fp, Fp2, P};

pub struct Transcript {
    state: [u8; 32],
    counter: u64,
    key: Option<[u8; 32]>,
}

impl Transcript {
    pub fn new(domain: &[u8]) -> Transcript {
        let mut h = blake3::Hasher::new();
        h.update(b"hashline-v1/");
        h.update(domain);
        Transcript { state: *h.finalize().as_bytes(), counter: 0, key: None }
    }

    pub fn new_tagged(domain: &[u8], key: [u8; 32]) -> Transcript {
        let mut h = crate::hashtag::hasher(Some(&key));
        h.update(b"hashline-v1/");
        h.update(domain);
        Transcript { state: *h.finalize().as_bytes(), counter: 0, key: Some(key) }
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        let mut h = crate::hashtag::hasher(self.key.as_ref());
        h.update(&self.state);
        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label);
        h.update(&(data.len() as u64).to_le_bytes());
        h.update(data);
        self.state = *h.finalize().as_bytes();
    }

    pub fn absorb_u64(&mut self, label: &[u8], v: u64) {
        self.absorb(label, &v.to_le_bytes());
    }

    pub fn absorb_fp(&mut self, label: &[u8], vals: &[Fp]) {
        let mut bytes = Vec::with_capacity(vals.len() * 8);
        let mut i = 0;
        while i < vals.len() {
            let b = vals[i].to_bytes();
            let mut j = 0;
            while j < 8 {
                bytes.push(b[j]);
                j += 1;
            }
            i += 1;
        }
        self.absorb(label, &bytes);
    }

    pub fn absorb_fp2(&mut self, label: &[u8], vals: &[Fp2]) {
        let mut bytes = Vec::with_capacity(vals.len() * 16);
        let mut i = 0;
        while i < vals.len() {
            let b = vals[i].to_bytes();
            let mut j = 0;
            while j < 16 {
                bytes.push(b[j]);
                j += 1;
            }
            i += 1;
        }
        self.absorb(label, &bytes);
    }

    fn squeeze_bytes(&mut self) -> [u8; 32] {
        let mut h = crate::hashtag::hasher(self.key.as_ref());
        h.update(&self.state);
        h.update(b"squeeze");
        h.update(&self.counter.to_le_bytes());
        self.counter += 1;
        let out = *h.finalize().as_bytes();
        self.state = out;
        out
    }

    pub fn challenge_fp(&mut self) -> Fp {
        let b = self.squeeze_bytes();
        let lo = [
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
        ];
        Fp::from_u128(u128::from_le_bytes(lo))
    }

    pub fn challenge_fp2(&mut self) -> Fp2 {
        let b = self.squeeze_bytes();
        let lo = [
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
        ];
        let hi = [
            b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23],
            b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31],
        ];
        let c0 = Fp::from_u128(u128::from_le_bytes(lo));
        let c1 = Fp::from_u128(u128::from_le_bytes(hi));
        Fp2::new(c0, c1)
    }

    pub fn challenge_fp2_vec(&mut self, n: usize) -> Vec<Fp2> {
        let mut out = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            out.push(self.challenge_fp2());
            i += 1;
        }
        out
    }

    pub fn challenge_indices(&mut self, n: usize, bound: usize) -> Vec<usize> {
        assert!(bound.is_power_of_two());
        let mut out = Vec::with_capacity(n);
        while out.len() < n {
            let b = self.squeeze_bytes();
            let mut c = 0;
            while c < 4 {
                if out.len() == n { break; }
                let off = c * 8;
                let chunk = [
                    b[off], b[off + 1], b[off + 2], b[off + 3],
                    b[off + 4], b[off + 5], b[off + 6], b[off + 7],
                ];
                let v = u64::from_le_bytes(chunk);
                out.push((v as usize) & (bound - 1));
                c += 1;
            }
        }
        out
    }

    pub fn state(&self) -> [u8; 32] {
        self.state
    }

    pub fn counter(&self) -> u64 {
        self.counter
    }

    pub fn fs_key(&self) -> Option<[u8; 32]> {
        self.key
    }

    pub fn try_clone_state(tr: &Transcript) -> Option<Transcript> {
        Some(Transcript { state: tr.state, counter: tr.counter, key: tr.key })
    }
}

#[allow(dead_code)]
const _ASSERT_P: u64 = P;
