//! Full-path wire for the single attached J opening. Its root is not a
//! field of this payload. The run verifier already bound it from segment 0.

use super::{columns, read_base, take, write_base, Columns, LaterWire, Result};
use zk60_b6b_opening_dev::row_fold::native::{JointProof, JointTower};

const MAGIC: &[u8; 8] = b"HLB6BJ01";

pub struct JointWire {
    rungs: [LaterWire; 3],
    base: Columns,
    message_words: usize,
    pad_words: usize,
    bytes: usize,
}

impl JointWire {
    pub fn new(tower: &JointTower) -> Result<Self> {
        let shapes = tower.wire_shapes();
        let [first, second, third] = [shapes.source, shapes.w2, shapes.w3];
        let [a, b, c] = shapes.fold_rounds;
        let bytes = usize::try_from(tower.ordinary_payload_bytes()).map_err(|_| "J payload size")?
            .checked_add(MAGIC.len()).ok_or("J payload size")?;
        Ok(Self {
            rungs: [
                LaterWire { columns: columns(first), rounds: a },
                LaterWire { columns: columns(second), rounds: b },
                LaterWire { columns: columns(third), rounds: c },
            ],
            base: columns(shapes.w4),
            message_words: shapes.w4.width(),
            pad_words: shapes.w4.pads(),
            bytes,
        })
    }

    pub fn encoded_len(&self) -> usize { self.bytes }

    pub fn encode(&self, proof: &JointProof) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        out.try_reserve_exact(self.bytes).map_err(|_| "J payload allocation")?;
        out.extend_from_slice(MAGIC);
        for (wire, rung) in self.rungs.iter().zip([&proof.first, &proof.second, &proof.third]) {
            wire.write(&mut out, rung)?;
        }
        write_base(&mut out, &proof.base, self.base, self.message_words, self.pad_words)?;
        if out.len() != self.bytes { return Err("J payload length disagrees with geometry"); }
        Ok(out)
    }

    /// All allocations come from the private fixed geometry. Neither the
    /// proof nor the version prefix supplies a row, depth, or sample count.
    /// This decoder is not the verifier. It does not authenticate columns.
    pub fn decode(&self, mut input: &[u8]) -> Result<JointProof> {
        if input.len() != self.bytes { return Err("wrong J payload length"); }
        if take(&mut input, MAGIC.len())? != MAGIC { return Err("J version"); }
        let [a, b, c] = &self.rungs;
        let first = a.read(&mut input)?;
        let second = b.read(&mut input)?;
        let third = c.read(&mut input)?;
        let base = read_base(&mut input, self.base, self.message_words, self.pad_words)?;
        if !input.is_empty() { return Err("trailing J bytes"); }
        Ok(JointProof { first, second, third, base })
    }
}
