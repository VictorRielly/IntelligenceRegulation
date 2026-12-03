//! Exact `zkp-core/src/hashtag.rs::hasher` seam (lines 154-159).

#[inline]
pub fn hasher(key: Option<&[u8; 32]>) -> crate::blake3::Hasher {
    match key {
        None => crate::blake3::Hasher::new(),
        Some(k) => crate::blake3::Hasher::new_keyed(k),
    }
}
