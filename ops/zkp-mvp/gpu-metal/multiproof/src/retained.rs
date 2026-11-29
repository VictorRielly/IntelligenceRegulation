//! Native classifier openings carried alongside the A/H tower. The clear
//! vectors precede the canonical frontier. Decode requires the commitment
//! root already bound by the verifier, including the previous stage's root.

use super::{expand, leaf, pack, take, Columns, Result};
use zkp_core::hashtag::HashTag;
use zkp_core::merkle::{hash_pair_keyed, Digest};

#[derive(Clone, Copy)]
pub struct Opening {
    pub clear_bytes: usize,
    pub columns: Columns,
}

impl Opening {
    pub fn native_len(self) -> Result<usize> {
        self.columns
            .native_len()?
            .checked_add(self.clear_bytes)
            .ok_or("opening bound overflow")
    }

    /// During asynchronous frame writing, the previous root lives on the
    /// prover thread. Reconstruct it from one producer path and check every
    /// other record against it. No root is added to the receipt.
    fn producer_root(self, mut original: &[u8], tag: &HashTag) -> Result<Digest> {
        let at = self.columns.index(&mut original)?;
        let mut value = leaf(take(&mut original, self.columns.payload_len()?)?, tag)?;
        for level in 0..self.columns.depth {
            let other: &Digest = take(&mut original, 32)?.try_into().unwrap();
            value = if (at >> level) & 1 == 0 {
                hash_pair_keyed(&value, other, tag.node_key())
            } else {
                hash_pair_keyed(other, &value, tag.node_key())
            };
        }
        Ok(value)
    }

    pub fn encode(self, out: &mut Vec<u8>, mut native: &[u8], tag: &HashTag) -> Result<()> {
        let columns_len = self.columns.native_len()?;
        let clear = take(&mut native, self.clear_bytes)?;
        if native.len() != columns_len {
            return Err("native opening length");
        }
        let root = self.producer_root(native, tag)?;
        let compact = pack(self.columns, native, &root, tag)?;
        let n = u32::try_from(compact.len()).map_err(|_| "oversized compact opening")?;
        out.extend_from_slice(clear);
        out.extend_from_slice(&n.to_le_bytes());
        out.extend_from_slice(&compact);
        Ok(())
    }

    pub fn decode(self, wire: &mut &[u8], root: &Digest, tag: &HashTag) -> Result<Vec<u8>> {
        let limit = self.columns.native_len()?;
        let clear = take(wire, self.clear_bytes)?;
        let n = u32::from_le_bytes(take(wire, 4)?.try_into().unwrap()) as usize;
        if n > limit {
            return Err("compact opening exceeds geometry");
        }
        let records = expand(self.columns, take(wire, n)?, root, tag)?;
        let mut out = Vec::with_capacity(
            self.clear_bytes
                .checked_add(limit)
                .ok_or("opening too large")?,
        );
        out.extend_from_slice(clear);
        out.extend_from_slice(&records);
        Ok(out)
    }
}

/// Input or output segment with one closing opening, in native wire order.
/// The native verifier subsequently checks the statement, transcript and all
/// equations. Each opening is reconstructed against the expected root.
pub struct EndpointFrame {
    pub prefix_bytes: usize,
    pub commits_boundary: bool,
    pub openings: [Opening; 4],
}

const ENDPOINT_MAGIC: &[u8; 8] = b"HLB6BE01";

impl EndpointFrame {
    pub fn encode(&self, mut raw: &[u8], tag: &HashTag) -> Result<Vec<u8>> {
        let mut out = ENDPOINT_MAGIC.to_vec();
        out.extend_from_slice(take(&mut raw, self.prefix_bytes)?);
        for item in self.openings {
            item.encode(&mut out, take(&mut raw, item.native_len()?)?, tag)?;
        }
        out.extend_from_slice(take(&mut raw, 32)?);
        if !raw.is_empty() {
            return Err("trailing endpoint bytes");
        }
        Ok(out)
    }

    pub fn decode(&self, mut wire: &[u8], incoming: &Digest, tag: &HashTag) -> Result<Vec<u8>> {
        if take(&mut wire, 8)? != ENDPOINT_MAGIC {
            return Err("compact endpoint version");
        }
        let prefix = take(&mut wire, self.prefix_bytes)?;
        let root_offset = 88 + usize::from(self.commits_boundary) * 32;
        let mut roots = prefix
            .get(root_offset..)
            .ok_or("truncated endpoint roots")?;
        let a: &Digest = take(&mut roots, 32)?.try_into().unwrap();
        let h: &Digest = take(&mut roots, 32)?.try_into().unwrap();
        let m: &Digest = take(&mut roots, 32)?.try_into().unwrap();
        let mut native = prefix.to_vec();
        for (item, root) in self.openings.into_iter().zip([m, a, h, incoming]) {
            native.extend_from_slice(&item.decode(&mut wire, root, tag)?);
        }
        native.extend_from_slice(take(&mut wire, 32)?);
        if !wire.is_empty() {
            return Err("trailing endpoint bytes");
        }
        Ok(native)
    }
}
