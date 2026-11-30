//! Joint classifier frames are never parsed by a sequential codec. Interior
//! frames have no boundary root or close, only the same compact block core.

use super::*;
use super::super::{joint_boundary::BLOCKS, protocol::{CoreProof, CoreView}};

pub(crate) const MAGIC: &[u8; 8] = b"HLB6JR01";
pub(crate) const TOTAL: usize = BLOCKS + 2;
pub(crate) const OUT_INDEX: usize = TOTAL - 1;

pub(crate) fn take<'a>(remaining: &mut &'a [u8], bytes: usize) -> Result<&'a [u8], String> {
    let (head, tail) = remaining.split_at_checked(bytes).ok_or("truncated joint classifier frame")?;
    *remaining = tail;
    Ok(head)
}

pub(crate) fn write_header(out: &mut Vec<u8>, index: usize, binding: &Digest, start: &Digest) {
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(binding);
    out.extend_from_slice(&(TOTAL as u64).to_le_bytes());
    out.extend_from_slice(&(index as u64).to_le_bytes());
    out.extend_from_slice(start);
}

/// The receipt supplies neither the stage number nor a new transcript tag.
pub(crate) fn header<'a>(bytes: &'a [u8], index: usize, binding: &Digest, start: &Digest) -> Result<&'a [u8], String> {
    if index >= TOTAL { return Err("joint classifier stage outside schedule".into()); }
    let mut tail = bytes;
    if take(&mut tail, 8)? != MAGIC || take(&mut tail, 32)? != binding
        || take(&mut tail, 8)? != (TOTAL as u64).to_le_bytes()
        || take(&mut tail, 8)? != (index as u64).to_le_bytes()
        || take(&mut tail, 32)? != start {
        return Err("joint classifier frame header disagrees with run and transcript".into());
    }
    Ok(tail)
}

pub(crate) struct BlockFrame {
    pub a_root: Digest,
    pub h_root: Digest,
    pub mask_root: Digest,
    pub slots: Vec<SlotProof>,
    pub mask_open: MaskOpening,
    pub tower: Vec<u8>,
}

impl BlockFrame {
    pub(crate) fn from_core(core: CoreProof) -> Result<Self, String> {
        if core.io_claims.iter().any(|parts| !parts.is_empty()) || !compact::is_empty(&core.a_open) || !compact::is_empty(&core.h_open) {
            return Err("joint block emitted a sequential opening".into());
        }
        Ok(Self { a_root: core.a_root, h_root: core.h_root, mask_root: core.mask_root, slots: core.slots,
                  mask_open: core.mask_open, tower: core.b6b_open.ok_or("missing compact tower")? })
    }

    pub(crate) fn view<'a>(&'a self, empty: &'a OpeningZk) -> CoreView<'a> {
        CoreView { a_root: self.a_root, h_root: self.h_root, mask_root: self.mask_root, slots: &self.slots,
            mask_open: &self.mask_open, b6b_open: Some(&self.tower), a_open: empty, h_open: empty }
    }

    fn validates(&self, lay: &Layout) -> Result<(), String> {
        validate_slots(&self.slots, lay)?;
        let m = &self.mask_open;
        if m.q.len() != MASK_VEC || m.prox.len() != MASK_VEC || m.columns.len() != MASK_CHECKS
            || m.columns.iter().any(|(pos, data, _, path)| *pos >= MASK_DOM || data.len() != lay.m_rows() || path.len() != MASK_PATH)
            || self.tower.is_empty() || self.tower.len() > compact::MAX_TOWER {
            return Err("joint compact block opening shape".into());
        }
        Ok(())
    }

    pub(crate) fn limit(lay: &Layout, index: usize) -> Result<usize, String> {
        if !(1..=BLOCKS).contains(&index) || !super::super::block_compact::revision2(lay.shape()) {
            return Err("joint classifier block geometry".into());
        }
        let slots: usize = (0..lay.n_slots()).map(|i| {
            let (n, e, d) = lay.slots()[i];
            (1 + (n + e) * (d + 1) + lay.slot_terms(i)) * 16
        }).sum();
        let mask = 2 * MASK_VEC * 16 + MASK_CHECKS * (8 + lay.m_rows() * 8 + 32 + MASK_PATH * 32);
        let limit = RUN_HEADER + 3 * 32 + slots + mask + compact::MAX_TOWER + 8 + RUN_TRAILER;
        if limit > wire_ceiling(lay.shape()) { return Err("joint classifier block exceeds wire ceiling".into()); }
        Ok(limit)
    }

    pub(crate) fn encode(&self, lay: &Layout, index: usize, binding: &Digest, start: &Digest, end: &Digest) -> Result<Vec<u8>, String> {
        let limit = Self::limit(lay, index)?;
        self.validates(lay)?;
        let mut out = Vec::new();
        write_header(&mut out, index, binding, start);
        for root in [&self.a_root, &self.h_root, &self.mask_root] { out.extend_from_slice(root); }
        write_slots(&mut out, &self.slots);
        compact::write_mask_and_tower(&mut out, &self.mask_open, &self.tower, lay)?;
        out.extend_from_slice(end);
        if out.len() > limit { return Err("joint classifier block exceeds expected extent".into()); }
        Ok(out)
    }

    pub(crate) fn decode(bytes: &[u8], lay: &Layout, index: usize, binding: &Digest, start: &Digest) -> Result<(Self, Digest), String> {
        if bytes.len() > Self::limit(lay, index)? { return Err("joint classifier block exceeds expected extent".into()); }
        header(bytes, index, binding, start)?;
        let mut r = Reader { bytes, pos: RUN_HEADER };
        let (a_root, h_root, mask_root) = (r.take::<32>()?, r.take::<32>()?, r.take::<32>()?);
        let slots = read_slots(&mut r, lay)?;
        let (mask_open, tower) = compact::read_mask_and_tower(&mut r, lay, &mask_root)?;
        let end = r.take::<32>()?;
        if r.pos != bytes.len() { return Err("trailing joint classifier block bytes".into()); }
        let frame = Self { a_root, h_root, mask_root, slots, mask_open, tower };
        frame.validates(lay)?;
        Ok((frame, end))
    }
}
