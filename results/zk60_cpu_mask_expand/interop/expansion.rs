use native_multiproof::{Columns, expand, pack};
use slot_ir_eval::{Digest, StepHash};
use zkp_core::hashtag::{HashTag, LeafRule};

struct NativeHash;
impl StepHash for NativeHash {
    fn digest(&self, key: Option<Digest>, bytes: &[u8]) -> Digest {
        match key {
            Some(key) => *blake3::keyed_hash(&key, bytes).as_bytes(),
            None => *blake3::hash(bytes).as_bytes(),
        }
    }
}

fn fixture(tag: &HashTag, rows: usize, depth: u32, positions: &[usize]) -> (Vec<u8>, Digest) {
    let leaves = 1usize << depth;
    let payloads: Vec<Vec<u8>> = (0..leaves).map(|index| {
        let mut bytes = Vec::new();
        for row in 0..rows { bytes.extend_from_slice(&((index * rows + row + 1) as u64).to_le_bytes()); }
        bytes.extend_from_slice(&[index as u8 + 7; 32]);
        bytes
    }).collect();
    let leaf_hashes = payloads.iter().map(|payload| {
        let (words, salt) = payload.split_at(rows * 8);
        NativeHash.digest(tag.leaf_key().copied(), &[salt, words].concat())
    }).collect::<Vec<_>>();
    let mut levels = vec![leaf_hashes];
    for level in 0..depth as usize {
        let parents = levels[level].chunks_exact(2).map(|pair| {
            NativeHash.digest(tag.node_key().copied(), &[pair[0].as_slice(), pair[1].as_slice()].concat())
        }).collect();
        levels.push(parents);
    }
    let mut original = Vec::new();
    for &position in positions {
        original.extend_from_slice(&(position as u64).to_le_bytes());
        original.extend_from_slice(&payloads[position]);
        for level in 0..depth as usize {
            original.extend_from_slice(&levels[level][(position >> level) ^ 1]);
        }
    }
    (original, levels[depth as usize][0])
}

#[test]
fn shipped_salted_profiles_restore_identical_original_bytes() {
    let profiles = [
        "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/3",
        "hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/3",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/source-a",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/source-h",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/source-joint-classifier-boundary",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/switch-w2",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/switch-w3",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/switch-w4",
        "hashline-zk-mr1/b6b-wide-opening-dev-only/2/switch-base-mask",
    ];
    let cases: &[(usize, u32, &[usize])] = &[
        (1, 0, &[0, 0]), (2, 1, &[1, 0, 1]), (3, 3, &[6, 0, 3, 6, 2]),
    ];
    for profile in profiles {
        let tag = HashTag::for_profile(profile);
        assert_eq!(tag.leaf_rule(), LeafRule::SaltedColumn);
        for &(rows, depth, positions) in cases {
            let geometry = Columns { count: positions.len(), rows, depth };
            let (original, root) = fixture(&tag, rows, depth, positions);
            let compact = pack(geometry, &original, &root, &tag).unwrap();
            assert_eq!(expand(geometry, &compact, &root, &tag), Ok(original.clone()));
            let translated = slot_ir_eval::frontier_wire::expand(&NativeHash,
                tag.leaf_key().copied(), tag.node_key().copied(), positions.len(), rows,
                depth as usize, root, &compact);
            assert_eq!(translated, Ok(original.clone()));
            assert_eq!(original.len(), geometry.native_len().unwrap());
            for bytes in [&compact[..compact.len() - 1], &[compact.as_slice(), &[0]].concat()] {
                let shipped = expand(geometry, bytes, &root, &tag).map_err(str::to_owned);
                let translated = slot_ir_eval::frontier_wire::expand(&NativeHash,
                    tag.leaf_key().copied(), tag.node_key().copied(), positions.len(), rows,
                    depth as usize, root, bytes);
                assert!(shipped.is_err());
                assert_eq!(translated, shipped);
            }
        }
    }
}
