use super::*;

fn fixture(indices: &[u64]) -> (Columns, Vec<u8>, Digest, HashTag) {
    let tag = HashTag::for_profile("astra-frontier-unit");
    let data: Vec<_> = (0u64..8)
        .map(|i| [i.to_le_bytes().as_slice(), &[i as u8; 32]].concat())
        .collect();
    let mut levels = vec![data
        .iter()
        .map(|v| leaf(v, &tag).unwrap())
        .collect::<Vec<_>>()];
    for _ in 0..3 {
        let parents = levels
            .last()
            .unwrap()
            .chunks_exact(2)
            .map(|x| hash_pair_keyed(&x[0], &x[1], tag.node_key()))
            .collect();
        levels.push(parents);
    }
    let mut native = Vec::new();
    for &idx in indices {
        native.extend_from_slice(&idx.to_le_bytes());
        native.extend_from_slice(&data[idx as usize]);
        for (height, layer) in levels[..3].iter().enumerate() {
            native.extend_from_slice(&layer[((idx as usize) >> height) ^ 1]);
        }
    }
    (
        Columns {
            count: indices.len(),
            rows: 1,
            depth: 3,
        },
        native,
        levels[3][0],
        tag,
    )
}

#[test]
fn all_query_subsets_with_repetitions_and_nonmonotonic_order() {
    for mask in 1u16..256 {
        let mut indices: Vec<_> = (0u64..8).rev().filter(|i| mask & (1 << i) != 0).collect();
        indices.push(indices[0]);
        let (g, native, root, tag) = fixture(&indices);
        let compact = pack(g, &native, &root, &tag).unwrap();
        assert_eq!(expand(g, &compact, &root, &tag).unwrap(), native);
        if mask == 255 {
            assert_eq!(compact.len(), indices.len() * 8 + 8 * 40);
        }
    }
}

#[test]
fn exact_root_canonical_words_paths_and_extent() {
    let (g, native, root, tag) = fixture(&[7, 3, 3, 1]);
    let compact = pack(g, &native, &root, &tag).unwrap();
    let mut changed = compact.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(expand(g, &changed, &root, &tag).is_err());
    assert!(expand(g, &compact, &[0; 32], &tag).is_err());
    assert!(expand(g, &compact, &root, &HashTag::for_profile("another")).is_err());
    assert!(expand(g, &compact[..compact.len() - 1], &root, &tag).is_err());
    let mut extra = compact.clone();
    extra.push(0);
    assert!(expand(g, &extra, &root, &tag).is_err());
    let mut noncanonical = compact.clone();
    noncanonical[8 * g.count..8 * g.count + 8].copy_from_slice(&P.to_le_bytes());
    assert!(expand(g, &noncanonical, &root, &tag).is_err());
    let mut out_of_domain = compact;
    out_of_domain[..8].copy_from_slice(&8u64.to_le_bytes());
    assert!(expand(g, &out_of_domain, &root, &tag).is_err());
    let mut inconsistent = native;
    let record_size = g.native_len().unwrap() / g.count;
    inconsistent[2 * record_size + 8] ^= 1;
    assert!(pack(g, &inconsistent, &root, &tag).is_err());
}

#[test]
fn compact_endpoint_replays_the_verifiers_incoming_root() {
    use crate::retained::{EndpointFrame, Opening};

    let (columns, records, root, tag) = fixture(&[7, 3, 3, 1]);
    for incoming_stage in [true, false] {
        let mut prefix = vec![0; 88 + 32 * usize::from(incoming_stage)];
        for _ in 0..3 {
            prefix.extend_from_slice(&root);
        }
        prefix.extend_from_slice(&[0x55; 16]);
        let frame = EndpointFrame {
            prefix_bytes: prefix.len(),
            commits_boundary: incoming_stage,
            openings: [Opening {
                clear_bytes: 16,
                columns,
            }; 4],
        };
        let mut original = prefix;
        for _ in 0..4 {
            original.extend_from_slice(&[0; 16]);
            original.extend_from_slice(&records);
        }
        original.extend_from_slice(&[0x3c; 32]);
        let wire = frame.encode(&original, &tag).unwrap();
        assert_eq!(frame.decode(&wire, &root, &tag).unwrap(), original);
        assert!(frame.decode(&wire, &[0xcc; 32], &tag).is_err());
        let mut changed = wire;
        let i = changed.len() - 33;
        changed[i] ^= 1;
        assert!(frame.decode(&changed, &root, &tag).is_err());
    }
}
