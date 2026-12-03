//! Minimal pure-Rust surface shim matching `blake3::{Hasher, Hash}` as used
//! by `zkp-core/src/transcript.rs` (`new`, `new_keyed`, `update`, `finalize`,
//! `Hash::as_bytes`). In Lean (`FunsExternal.lean`), `blake3_hash` is bound
//! concretely to `ZK60.Exec.blake3H` (zero opaque hash axioms).

#[inline(never)]
pub fn blake3_hash(key: Option<[u8; 32]>, msg: &[u8]) -> [u8; 32] {
    let _ = (key, msg);
    [0u8; 32]
}

pub struct Hash([u8; 32]);

impl Hash {
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

pub struct Hasher {
    key: Option<[u8; 32]>,
    buf: Vec<u8>,
}

impl Hasher {
    pub fn new() -> Hasher {
        Hasher { key: None, buf: Vec::new() }
    }

    pub fn new_keyed(key: &[u8; 32]) -> Hasher {
        Hasher { key: Some(*key), buf: Vec::new() }
    }

    pub fn update(&mut self, input: &[u8]) {
        let mut i = 0;
        while i < input.len() {
            self.buf.push(input[i]);
            i += 1;
        }
    }

    pub fn finalize(&self) -> Hash {
        Hash(blake3_hash(self.key, &self.buf))
    }
}
