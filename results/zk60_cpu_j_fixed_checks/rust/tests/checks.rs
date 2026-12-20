use block_fixed_checks::*;

const EMPTY: OpeningLengths = OpeningLengths { groups: 0, proximity: 0, columns: 0 };

#[test]
fn entry_checks_and_order() {
    let nonempty = OpeningLengths { groups: 1, ..EMPTY };
    assert_eq!(entry(true, true, true, &EMPTY, &EMPTY, 4, &[4, 4], true), Ok(()));
    assert_eq!(entry(false, false, false, &nonempty, &EMPTY, 4, &[3], false), Err(CheckError::Revision));
    assert_eq!(entry(true, false, false, &nonempty, &EMPTY, 4, &[3], false), Err(CheckError::Parameters));
    assert_eq!(entry(true, true, false, &nonempty, &EMPTY, 4, &[3], false), Err(CheckError::CompactMissing));
    for opening in [nonempty, OpeningLengths { proximity: 1, ..EMPTY }, OpeningLengths { columns: 1, ..EMPTY }] {
        assert_eq!(entry(true, true, true, &opening, &EMPTY, 4, &[3], false), Err(CheckError::LegacyOpening));
        assert_eq!(entry(true, true, true, &EMPTY, &opening, 4, &[3], false), Err(CheckError::LegacyOpening));
    }
    assert_eq!(entry(true, true, true, &EMPTY, &EMPTY, 4, &[4, 3, 2], false), Err(CheckError::MaskPath(1)));
    assert_eq!(entry(true, true, true, &EMPTY, &EMPTY, 4, &[4, 4], false), Err(CheckError::Tower));
}

#[test]
fn path_positions_and_empty() {
    assert_eq!(paths_depth(4, &[]), Ok(()));
    for position in 0..256 {
        let mut paths = vec![4; 256];
        paths[position] = 3;
        assert_eq!(paths_depth(4, &paths), Err(CheckError::MaskPath(position)));
    }
}

#[test]
fn finish_checks_every_byte_and_both_claim_lists() {
    let actual = core::array::from_fn(|i| i as u8);
    assert_eq!(finish(0, 0, &actual, &actual), Ok(()));
    assert_eq!(finish(1, 0, &actual, &actual), Err(CheckError::LeftoverClaims));
    assert_eq!(finish(0, 1, &actual, &actual), Err(CheckError::LeftoverClaims));
    for position in 0..32 {
        let mut expected = actual;
        expected[position] ^= 1;
        assert_eq!(finish(0, 0, &actual, &expected), Err(CheckError::Trailer));
        assert_eq!(finish(0, 1, &actual, &expected), Err(CheckError::LeftoverClaims));
    }
}

#[test]
fn functional_count_handles_both_lists_without_wraparound() {
    assert_eq!(functional_count(23, 7, 30), Ok(()));
    assert_eq!(functional_count(23, 6, 30), Err(CheckError::FunctionalCount));
    assert_eq!(functional_count(23, 8, 30), Err(CheckError::FunctionalCount));
    assert_eq!(functional_count(31, 0, 30), Err(CheckError::FunctionalCount));
    assert_eq!(functional_count(usize::MAX, 1, 0), Err(CheckError::FunctionalCount));
}
