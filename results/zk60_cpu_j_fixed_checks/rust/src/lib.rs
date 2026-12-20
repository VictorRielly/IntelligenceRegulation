//! Proposed serial checking slice. Supplied counts are projections of decoded
//! native objects; profile, parameter and tower validation are external adapters.
//! No deployed verifier code is changed by this record.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckError {
    Revision,
    Parameters,
    CompactMissing,
    LegacyOpening,
    MaskPath(usize),
    Tower,
    FunctionalCount,
    LeftoverClaims,
    Trailer,
}

#[derive(Clone, Copy, Debug)]
pub struct OpeningLengths {
    pub groups: usize,
    pub proximity: usize,
    pub columns: usize,
}

pub fn legacy_empty(o: &OpeningLengths) -> bool {
    o.groups == 0 && o.proximity == 0 && o.columns == 0
}

// First mismatching column, preserving native first-refusal order. Carry the
// result through the loop because the pinned translator rejects loop returns.
pub fn paths_depth(depth: usize, paths: &[usize]) -> Result<(), CheckError> {
    let mut i = 0;
    let mut result = Ok(());
    while i < paths.len() && result.is_ok() {
        if paths[i] != depth {
            result = Err(CheckError::MaskPath(i));
        }
        i += 1;
    }
    result
}

pub fn entry(
    revision2: bool,
    parameters_ok: bool,
    compact_present: bool,
    a: &OpeningLengths,
    h: &OpeningLengths,
    mask_depth: usize,
    mask_paths: &[usize],
    tower_ok: bool,
) -> Result<(), CheckError> {
    if !revision2 { return Err(CheckError::Revision); }
    if !parameters_ok { return Err(CheckError::Parameters); }
    if !compact_present { return Err(CheckError::CompactMissing); }
    if !legacy_empty(a) || !legacy_empty(h) { return Err(CheckError::LegacyOpening); }
    paths_depth(mask_depth, mask_paths)?;
    if !tower_ok { return Err(CheckError::Tower); }
    Ok(())
}

// The native trailer compares two digests. This indexed equality replaces the
// array PartialEq adapter; the digest computation remains a separate obligation.
pub fn digest_eq(actual: &[u8; 32], expected: &[u8; 32]) -> bool {
    let mut i = 0;
    let mut equal = true;
    while i < 32 && equal {
        equal = actual[i] == expected[i];
        i += 1;
    }
    equal
}

pub fn finish(
    input_claims: usize,
    output_claims: usize,
    actual: &[u8; 32],
    expected: &[u8; 32],
) -> Result<(), CheckError> {
    if input_claims != 0 || output_claims != 0 {
        return Err(CheckError::LeftoverClaims);
    }
    if !digest_eq(actual, expected) { return Err(CheckError::Trailer); }
    Ok(())
}

// Counts are compared without a potentially overflowing addition. Under the
// decoded-vector representation this is exactly fs.len() + host_fs.len().
pub fn functional_count(fs: usize, host_fs: usize, expected: usize) -> Result<(), CheckError> {
    if fs > expected { return Err(CheckError::FunctionalCount); }
    if host_fs != expected - fs { return Err(CheckError::FunctionalCount); }
    Ok(())
}
