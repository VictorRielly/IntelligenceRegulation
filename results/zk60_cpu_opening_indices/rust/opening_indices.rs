use crate::{Digest, StepHash, Transcript};

pub fn squeeze<H: StepHash>(tr: &mut Transcript, hash: &H) -> Digest {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&tr.state);
    bytes.extend_from_slice(b"squeeze");
    bytes.extend_from_slice(&tr.counter.to_le_bytes());
    tr.counter += 1;
    tr.state = hash.digest(tr.key, &bytes);
    tr.state
}

pub fn inner(n: usize, bound: usize, mut out: Vec<usize>, bytes: &Digest, mut c: usize) -> Vec<usize> {
    while c < 4 {
        if out.len() == n {
            break;
        }
        let off = c * 8;
        let v = u64::from_le_bytes([
            bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3],
            bytes[off + 4], bytes[off + 5], bytes[off + 6], bytes[off + 7],
        ]);
        out.push((v as usize) & (bound - 1));
        c += 1;
    }
    out
}

pub fn indices<H: StepHash>(tr: &mut Transcript, hash: &H, n: usize, bound: usize) -> Vec<usize> {
    assert!(bound.is_power_of_two());
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let bytes = squeeze(tr, hash);
        out = inner(n, bound, out, &bytes, 0);
    }
    out
}
