// Included after envelope.rs in the wire Reader extraction harness.

pub struct FrameSlotProof {
    pub scalar: Fp2,
    pub rounds: Vec<Vec<Fp2>>,
    pub terms: Vec<Fp2>,
}

pub struct FrameMaskOpening {
    pub q: Vec<Fp2>,
    pub prox: Vec<Fp2>,
    pub columns: Vec<Column>,
}

pub struct JointBlockFrame {
    pub a_root: Digest,
    pub h_root: Digest,
    pub mask_root: Digest,
    pub slots: Vec<FrameSlotProof>,
    pub mask_open: FrameMaskOpening,
    pub tower: Vec<u8>,
}

/// Retained column expansion at the root and geometry selected by the verifier.
pub trait MaskExpansion {
    fn expand(&self, mask_rows: usize, root: &Digest, wire: &[u8]) -> Result<Vec<u8>, String>;
}

fn mask_column_extent(rows: usize) -> Result<usize, String> {
    if rows == 0 {
        return Err("unsupported tree geometry".into());
    }
    let words = rows.checked_mul(8).ok_or("column too large")?;
    let payload = words.checked_add(32).ok_or("column too large")?;
    let record = payload.checked_add(8 + MASK_PATH * 32).ok_or("opening too large")?;
    record.checked_mul(MASK_CHECKS).ok_or("opening too large".into())
}

impl Reader<'_> {
    fn frame_rounds(&mut self, count: usize, width: usize) -> Result<Vec<Vec<Fp2>>, String> {
        let mut rounds = Vec::with_capacity(count);
        let mut round = 0;
        while round < count {
            rounds.push(self.proposed_fp2_vec(width)?);
            round += 1;
        }
        Ok(rounds)
    }

    fn frame_slot(&mut self, shape: SlotWireShape) -> Result<FrameSlotProof, String> {
        let scalar = self.fp2()?;
        let round_count = shape.main_rounds + shape.extension_rounds;
        let rounds = self.frame_rounds(round_count, shape.degree + 1)?;
        let terms = self.proposed_fp2_vec(shape.term_count)?;
        Ok(FrameSlotProof { scalar, rounds, terms })
    }

    fn frame_slots(&mut self, shapes: &[SlotWireShape]) -> Result<Vec<FrameSlotProof>, String> {
        let mut slots = Vec::with_capacity(shapes.len());
        let mut slot_index = 0;
        while slot_index < shapes.len() {
            slots.push(self.frame_slot(shapes[slot_index])?);
            slot_index += 1;
        }
        Ok(slots)
    }

    fn frame_mask_columns(&mut self, rows: usize) -> Result<Vec<Column>, String> {
        let mut columns = Vec::with_capacity(MASK_CHECKS);
        let mut i = 0;
        while i < MASK_CHECKS {
            columns.push(self.proposed_column(rows, MASK_DOM, MASK_PATH)?);
            i += 1;
        }
        Ok(columns)
    }

    fn frame_mask_opening(&mut self, rows: usize) -> Result<FrameMaskOpening, String> {
        let q = self.proposed_fp2_vec(MASK_VEC)?;
        let prox = self.proposed_fp2_vec(MASK_VEC)?;
        let columns = self.frame_mask_columns(rows)?;
        Ok(FrameMaskOpening { q, prox, columns })
    }
}

fn take_mask_wire<'a>(wire: &mut &'a [u8], length: usize) -> Result<&'a [u8], String> {
    let (head, tail) = wire.split_at_checked(length).ok_or("truncated column opening")?;
    *wire = tail;
    Ok(head)
}

fn take_mask_length(wire: &mut &[u8]) -> Result<usize, String> {
    let raw = take_mask_wire(wire, 4)?;
    Ok(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as usize)
}

fn restore_mask<E: MaskExpansion>(
    r: &mut Reader<'_>, rows: usize, root: &Digest, expander: &E,
) -> Result<Vec<u8>, String> {
    let limit = mask_column_extent(rows)?;
    let clear_bytes = 2 * MASK_VEC * 16;
    let mut wire = &r.bytes[r.pos..];
    let clear = take_mask_wire(&mut wire, clear_bytes)?;
    let length = take_mask_length(&mut wire)?;
    if length > limit {
        return Err("compact opening exceeds geometry".into());
    }
    let compact = take_mask_wire(&mut wire, length)?;
    let records = expander.expand(rows, root, compact)?;
    let mut restored = Vec::with_capacity(clear_bytes.checked_add(limit).ok_or("opening too large")?);
    restored.extend_from_slice(clear);
    restored.extend_from_slice(&records);
    r.pos = r.bytes.len() - wire.len();
    Ok(restored)
}

fn frame_mask_tower<E: MaskExpansion>(
    r: &mut Reader<'_>, rows: usize, root: &Digest, expander: &E,
) -> Result<(FrameMaskOpening, Vec<u8>), String> {
    let restored = restore_mask(r, rows, root, expander)?;
    let mut reader = Reader { bytes: &restored, pos: 0 };
    let mask_open = reader.frame_mask_opening(rows)?;
    let tower = r.frame_tower()?;
    if reader.pos != restored.len() {
        return Err("compact opening disagrees with native geometry".into());
    }
    Ok((mask_open, tower))
}

fn round_lengths_match(rounds: &[Vec<Fp2>], width: usize) -> bool {
    let mut round = 0;
    let mut equal = true;
    while round < rounds.len() && equal {
        equal = rounds[round].len() == width;
        round += 1;
    }
    equal
}

fn frame_slot_shape_matches(proof: &FrameSlotProof, shape: SlotWireShape) -> bool {
    proof.rounds.len() == shape.main_rounds + shape.extension_rounds
        && round_lengths_match(&proof.rounds, shape.degree + 1)
        && proof.terms.len() == shape.term_count
}

fn frame_slot_shapes_match(proofs: &[FrameSlotProof], shapes: &[SlotWireShape]) -> bool {
    let mut i = 0;
    let mut equal = true;
    while i < proofs.len() && equal {
        equal = frame_slot_shape_matches(&proofs[i], shapes[i]);
        i += 1;
    }
    equal
}

fn frame_mask_shapes_match(columns: &[Column], rows: usize) -> bool {
    let mut i = 0;
    let mut equal = true;
    while i < columns.len() && equal {
        let (index, column, _, path) = &columns[i];
        equal = *index < MASK_DOM && column.len() == rows && path.len() == MASK_PATH;
        i += 1;
    }
    equal
}

fn frame_validates(frame: &JointBlockFrame, layout: &FrameLayout<'_>) -> Result<(), String> {
    if frame.slots.len() != layout.slots.len() {
        return Err("private run wire: slot count".into());
    }
    if !frame_slot_shapes_match(&frame.slots, layout.slots) {
        return Err("private run wire: argument shape".into());
    }
    let mask = &frame.mask_open;
    if mask.q.len() != MASK_VEC
        || mask.prox.len() != MASK_VEC
        || mask.columns.len() != MASK_CHECKS
        || !frame_mask_shapes_match(&mask.columns, layout.mask_rows)
        || frame.tower.is_empty()
        || frame.tower.len() > MAX_TOWER
    {
        return Err("joint compact block opening shape".into());
    }
    Ok(())
}

pub fn decode_joint_block<E: MaskExpansion>(
    bytes: &[u8], layout: &FrameLayout<'_>, index: usize, binding: &Digest, start: &Digest, expander: &E,
) -> Result<(JointBlockFrame, Digest), String> {
    let (a_root, h_root, mask_root, pos) = frame_start(bytes, layout, index, binding, start)?;
    let mut r = Reader { bytes, pos };
    let slots = r.frame_slots(layout.slots)?;
    let (mask_open, tower) = frame_mask_tower(&mut r, layout.mask_rows, &mask_root, expander)?;
    let end = r.frame_end()?;
    let frame = JointBlockFrame { a_root, h_root, mask_root, slots, mask_open, tower };
    frame_validates(&frame, layout)?;
    Ok((frame, end))
}
