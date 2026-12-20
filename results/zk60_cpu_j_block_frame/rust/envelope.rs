// Included with the existing wire Reader in the extraction harness.

const JOINT_MAGIC: [u8; 8] = *b"HLB6JR01";
const BLOCKS: usize = 26;
const TOTAL: usize = BLOCKS + 2;
const RUN_HEADER: usize = 8 + 32 + 8 + 8 + 32;
const RUN_TRAILER: usize = 32;
const MAX_TOWER: usize = 1 << 20;
const MASK_VEC: usize = 1024;
const MASK_CHECKS: usize = 256;
const MASK_DOM: usize = 4096;
const MASK_PATH: usize = 12;

#[derive(Clone, Copy)]
pub struct SlotWireShape {
    pub main_rounds: usize,
    pub extension_rounds: usize,
    pub degree: usize,
    pub term_count: usize,
}

pub struct FrameLayout<'a> {
    pub revision2: bool,
    pub slots: &'a [SlotWireShape],
    pub mask_rows: usize,
    pub ceiling: usize,
}

fn slot_wire_bytes(shapes: &[SlotWireShape]) -> usize {
    let mut cursor = 0;
    let mut slot_bytes = 0;
    while cursor < shapes.len() {
        let shape = shapes[cursor];
        let rounds = shape.main_rounds + shape.extension_rounds;
        slot_bytes += (1 + rounds * (shape.degree + 1) + shape.term_count) * 16;
        cursor += 1;
    }
    slot_bytes
}

pub fn frame_limit(layout: &FrameLayout<'_>, index: usize) -> Result<usize, String> {
    if index < 1 || index > BLOCKS || !layout.revision2 {
        return Err("joint classifier block geometry".into());
    }
    let slot_bytes = slot_wire_bytes(layout.slots);
    let mask_bytes = 2 * MASK_VEC * 16 + MASK_CHECKS * (8 + layout.mask_rows * 8 + 32 + MASK_PATH * 32);
    let limit = RUN_HEADER + 3 * 32 + slot_bytes + mask_bytes + MAX_TOWER + 8 + RUN_TRAILER;
    if limit > layout.ceiling {
        return Err("joint classifier block exceeds wire ceiling".into());
    }
    Ok(limit)
}

fn equal_header_bytes<const N: usize>(head: &[u8], expected: &[u8; N]) -> bool {
    let mut i = 0;
    let mut equal = true;
    while i < N && equal {
        equal = head[i] == expected[i];
        i += 1;
    }
    equal
}

fn take_header_field<'a, const N: usize>(tail: &'a [u8], expected: &[u8; N]) -> Result<&'a [u8], String> {
    let (head, rest) = tail.split_at_checked(N).ok_or("truncated joint classifier frame")?;
    if !equal_header_bytes(head, expected) {
        return Err("joint classifier frame header disagrees with run and transcript".into());
    }
    Ok(rest)
}

pub fn joint_header(bytes: &[u8], index: usize, binding: &Digest, start: &Digest) -> Result<(), String> {
    if index >= TOTAL {
        return Err("joint classifier stage outside schedule".into());
    }
    let tail = take_header_field(bytes, &JOINT_MAGIC)?;
    let tail = take_header_field(tail, binding)?;
    let tail = take_header_field(tail, &(TOTAL as u64).to_le_bytes())?;
    let tail = take_header_field(tail, &(index as u64).to_le_bytes())?;
    take_header_field(tail, start)?;
    Ok(())
}

pub fn frame_start(
    bytes: &[u8], layout: &FrameLayout<'_>, index: usize, binding: &Digest, start: &Digest,
) -> Result<(Digest, Digest, Digest, usize), String> {
    if bytes.len() > frame_limit(layout, index)? {
        return Err("joint classifier block exceeds expected extent".into());
    }
    joint_header(bytes, index, binding, start)?;
    let mut r = Reader { bytes, pos: RUN_HEADER };
    let (a_root, h_root, mask_root) = r.frame_roots()?;
    Ok((a_root, h_root, mask_root, r.pos))
}

impl Reader<'_> {
    fn frame_roots(&mut self) -> Result<(Digest, Digest, Digest), String> {
        let a_root = self.take::<32>()?;
        let h_root = self.take::<32>()?;
        let mask_root = self.take::<32>()?;
        Ok((a_root, h_root, mask_root))
    }

    fn frame_tower(&mut self) -> Result<Vec<u8>, String> {
        let len = u32::from_le_bytes(self.take::<4>()?) as usize;
        if len == 0 || len > MAX_TOWER {
            return Err("compact A/H opening exceeds limit".into());
        }
        self.take_tower_payload(len)
    }

    fn take_tower_payload(&mut self, len: usize) -> Result<Vec<u8>, String> {
        let end = self.pos.checked_add(len).ok_or("compact A/H extent overflow")?;
        let tower = self.bytes.get(self.pos..end).ok_or("truncated compact A/H opening")?.to_vec();
        self.pos = end;
        Ok(tower)
    }

    fn frame_end(&mut self) -> Result<Digest, String> {
        let expected = self.take::<32>()?;
        if self.pos != self.bytes.len() {
            return Err("trailing joint classifier block bytes".into());
        }
        Ok(expected)
    }
}
