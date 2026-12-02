//! Compare the J5 corpus's exact copy with the production wire adapter, without
//! making the wide crate depend on its consumer or compiling the copy in production.

use astra_column_multiproof::wide::{JointWire, TowerWire};
use zk60_b6b_opening_dev::{
    EvalSite, Layout, LogicalPart, RowUnion,
    row_fold::{FoldProof, PadPolicy, native::{
        BaseColumn, BaseProof, Code, Coins, Column, CpuWideRowEncoder, Geometry,
        JointProof, JointTower, LaterRung, OpenedColumn, Shape, SourceClaims, SourceSchedule,
        Tower, TowerProof,
    }},
};
use zkp_core::{field::{Fp, Fp2, P}, ntt::NttTables, transcript::Transcript};

#[path = "../../wide/row_fold/native/tower/j5_block_fixture.rs"]
mod block_fixture;
#[path = "../../wide/row_fold/native/tower/j5_wire_copy.rs"]
mod wire_copy;

fn cases(bytes: &[u8], later: usize, rounds: usize, depth: u32) -> Vec<(&'static str, bool, Vec<u8>)> {
    let mut out = vec![("honest", true, bytes.to_vec())];
    let mut mask_path = bytes.to_vec();
    *mask_path.last_mut().unwrap() ^= 1;
    out.push(("changed BASE mask path remains decodable", true, mask_path));
    let word = later + 32;
    let index = word + 16 + 32 * rounds;
    for (name, at, value) in [("noncanonical field limb", word, P), ("invalid index", index, 1u64 << depth)] {
        let mut damaged = bytes.to_vec();
        damaged[at..at + 8].copy_from_slice(&value.to_le_bytes());
        out.push((name, false, damaged));
    }
    let mut magic = bytes.to_vec();
    magic[0] ^= 1;
    out.push(("wrong magic", false, magic));
    out.push(("truncated", false, bytes[..bytes.len() - 1].to_vec()));
    let mut trailing = bytes.to_vec();
    trailing.push(0);
    out.push(("trailing bytes", false, trailing));
    out
}

#[test]
fn j5_copied_block_codec_matches_multiproof_after_the_first_frame() {
    let block_fixture::BlockFixture { tower, proof, a_root, h_root, .. } = block_fixture::block();
    let wire = TowerWire::new(&tower);
    let canonical = wire.encode(&proof, &a_root, &h_root).unwrap();
    let copied = wire_copy::encode_tower(&proof);
    let skip_first = |b: &[u8]| 12 + u32::from_le_bytes(b[8..12].try_into().unwrap()) as usize;
    let (a, b) = (skip_first(&canonical), skip_first(&copied));
    assert_eq!(&canonical[..8], &copied[..8]);
    assert_eq!(&canonical[a..], &copied[b..]);

    let shape = tower.wire_shapes();
    for (name, accepted, changed) in cases(&copied, b, shape.fold_rounds[1], shape.w2.depth()) {
        // J5 deliberately replaces FirstWire's authenticated bytes with a
        // stand-in. Keep each codec's own first frame and compare the suffix.
        let mut actual = changed[..8].to_vec();
        actual.extend_from_slice(&canonical[8..a]);
        actual.extend_from_slice(&changed[b..]);
        let copy_decode = wire_copy::decode_tower(&tower, &proof, &changed);
        let actual_decode = wire.decode(&actual, &a_root, &h_root);
        assert_eq!(copy_decode.is_ok(), accepted, "J5 block {name}");
        assert_eq!(actual_decode.is_ok(), accepted, "multiproof block {name}");
        if accepted {
            let (copy_proof, actual_proof) = (copy_decode.unwrap(), actual_decode.unwrap());
            assert_eq!(wire_copy::encode_tower(&actual_proof), changed, "block {name}");
            assert_eq!(wire.encode(&copy_proof, &a_root, &h_root).unwrap(), actual, "block {name}");
        }
    }
}

#[test]
fn j5_copied_joint_codec_matches_multiproof() {
    let policy = PadPolicy { words_per_row: 3, sample_count: 3 };
    let layout = Layout::new(3, 24, 2).unwrap();
    let rung = Code { width: 8, policy, code_log: 5 };
    let base = Code { width: 32, policy, code_log: 6 };
    let tower = JointTower::new(layout, policy, 5, rung, rung, base).unwrap();
    let words = (1..=24).map(Fp::new).collect();
    let masks = [[Fp::new(29), Fp::new(41)], [Fp::new(61), Fp::new(97)]];
    let packed = layout.pack_owned(words, &masks, || Fp::ZERO).unwrap();
    let at = [Fp2::new(Fp::new(17), Fp::new(3))];
    let parts = [0, 10].map(|offset| [LogicalPart { offset, log: 1, coefficient: Fp2::ONE, point: Some(&at) }]);
    let sites = std::array::from_fn::<_, 2, _>(|ordinal| EvalSite { ordinal, parts: &parts[ordinal], mask_coefficient: Fp2::ONE });
    let sites: Vec<_> = layout.eval_claims(&sites).unwrap().into_iter().map(|claim| {
        let value = claim.evaluate(&packed).unwrap();
        (claim, value)
    }).collect();
    let ntt = NttTables::new(6);
    let mut coins = Coins::from_os().unwrap();
    let source = tower.commit_owned(packed, &ntt, &mut coins, &CpuWideRowEncoder).unwrap();
    let mut parent = Transcript::new_tagged(b"j5-joint-codec-drift/1", [9; 32]);
    parent.absorb(b"J", &source.root());
    let proof = tower.prove_attached(source, &sites, &mut parent, &ntt, &mut coins).unwrap();

    let wire = JointWire::new(&tower).unwrap();
    let canonical = wire.encode(&proof).unwrap();
    assert_eq!(wire_copy::encode_joint(&proof), canonical);
    let shape = tower.wire_shapes();
    for (name, accepted, changed) in cases(&canonical, 8, shape.fold_rounds[0], shape.source.depth()) {
        let copy_decode = wire_copy::decode_joint(&tower, &changed);
        let actual_decode = wire.decode(&changed);
        assert_eq!(copy_decode.is_ok(), accepted, "J5 joint {name}");
        assert_eq!(actual_decode.is_ok(), accepted, "multiproof joint {name}");
        if accepted {
            let (copy_proof, actual_proof) = (copy_decode.unwrap(), actual_decode.unwrap());
            assert_eq!(wire_copy::encode_joint(&actual_proof), changed, "joint {name}");
            assert_eq!(wire.encode(&copy_proof).unwrap(), changed, "joint {name}");
        }
    }
}
