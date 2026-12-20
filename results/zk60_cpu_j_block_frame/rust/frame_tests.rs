use super::*;

const SLOT: SlotWireShape = SlotWireShape { main_rounds: 1, extension_rounds: 0, degree: 1, term_count: 1 };
const BINDING: Digest = [4; 32];
const START: Digest = [5; 32];
const END: Digest = [9; 32];

struct Expansion {
    extra: bool,
}

impl MaskExpansion for Expansion {
    fn expand(&self, rows: usize, root: &Digest, wire: &[u8]) -> Result<Vec<u8>, String> {
        if rows != 1 || *root != [3; 32] || wire != [23] {
            return Err("fixture rejected retained opening".into());
        }
        let record_len = 8 + 8 + 32 + MASK_PATH * 32;
        let mut result = vec![0; MASK_CHECKS * record_len];
        if self.extra {
            result.push(0);
        }
        Ok(result)
    }
}

fn layout() -> FrameLayout<'static> {
    FrameLayout { revision2: true, slots: &[SLOT], mask_rows: 1, ceiling: 2 << 20 }
}

fn fixture() -> (Vec<u8>, usize, usize, usize) {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&JOINT_MAGIC);
    bytes.extend_from_slice(&BINDING);
    bytes.extend_from_slice(&(TOTAL as u64).to_le_bytes());
    bytes.extend_from_slice(&1u64.to_le_bytes());
    bytes.extend_from_slice(&START);
    bytes.extend_from_slice(&[1; 32]);
    bytes.extend_from_slice(&[2; 32]);
    bytes.extend_from_slice(&[3; 32]);

    let slot_at = bytes.len();
    bytes.extend_from_slice(&[0; 64]);
    bytes[slot_at] = 7;
    bytes[slot_at + 48] = 11;

    let mask_at = bytes.len();
    bytes.extend_from_slice(&[0; 2 * MASK_VEC * 16]);
    bytes.extend_from_slice(&1u32.to_le_bytes());
    bytes.push(23);
    let tower_at = bytes.len();
    bytes.extend_from_slice(&3u32.to_le_bytes());
    bytes.extend_from_slice(b"ABC");
    bytes.extend_from_slice(&END);
    (bytes, slot_at, mask_at, tower_at)
}

fn decode(bytes: &[u8], extra: bool) -> Result<(JointBlockFrame, Digest), String> {
    decode_joint_block(bytes, &layout(), 1, &BINDING, &START, &Expansion { extra })
}

#[test]
fn exposes_roots_slot_values_mask_tower_and_expected_end_tag() {
    let (bytes, _, _, _) = fixture();
    let (frame, marker) = decode(&bytes, false).ok().expect("valid block");
    assert_eq!(frame.a_root, [1; 32]);
    assert_eq!(frame.h_root, [2; 32]);
    assert_eq!(frame.mask_root, [3; 32]);
    assert_eq!(frame.slots[0].scalar.c0.0, 7);
    assert_eq!(frame.slots[0].terms[0].c0.0, 11);
    assert_eq!(frame.mask_open.q.len(), MASK_VEC);
    assert_eq!(frame.mask_open.prox.len(), MASK_VEC);
    assert_eq!(frame.mask_open.columns[255].3.len(), MASK_PATH);
    assert_eq!(frame.tower, b"ABC");
    assert_eq!(marker, END);
}

#[test]
fn preserves_header_refusal_order_and_checks_the_trailer() {
    let (mut bytes, _, _, _) = fixture();
    assert_eq!(decode(&bytes[..4], false).err().as_deref(), Some("truncated joint classifier frame"));
    bytes[0] = 0;
    assert_eq!(
        decode(&bytes[..8], false).err().as_deref(),
        Some("joint classifier frame header disagrees with run and transcript")
    );
    bytes[0] = JOINT_MAGIC[0];
    assert_eq!(
        decode(&bytes[..bytes.len() - 1], false).err().as_deref(),
        Some("private block wire: truncated frame")
    );
    bytes.push(0);
    assert_eq!(decode(&bytes, false).err().as_deref(), Some("trailing joint classifier block bytes"));
}

#[test]
fn preserves_the_inner_refusals() {
    let (bytes, slot, mask, tower) = fixture();
    let mut wrong = bytes.clone();
    wrong[slot..slot + 8].copy_from_slice(&P.to_le_bytes());
    assert_eq!(decode(&wrong, false).err().as_deref(), Some("private block wire: noncanonical field word"));
    let mut wrong = bytes.clone();
    wrong[mask..mask + 8].copy_from_slice(&P.to_le_bytes());
    assert_eq!(decode(&wrong, false).err().as_deref(), Some("private block wire: noncanonical field word"));
    let mut wrong = bytes.clone();
    wrong[tower..tower + 4].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(
        decode(&wrong, true).err().as_deref(),
        Some("compact A/H opening exceeds limit")
    );
    assert_eq!(decode(&bytes, true).err().as_deref(), Some("compact opening disagrees with native geometry"));
    assert_eq!(decode(&bytes[..tower + 5], false).err().as_deref(), Some("truncated compact A/H opening"));
}
