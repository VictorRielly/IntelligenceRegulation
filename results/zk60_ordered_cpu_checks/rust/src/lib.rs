// Proposed serial scheduler for the independent checks in kernel::launch_ordered_checks.

pub fn proposed_ordered_checks<T, E, F>(
    count: usize,
    body: F,
) -> Result<Vec<T>, E>
where
    F: Fn(usize) -> Result<T, E>,
{
    let mut results = Vec::new();
    let mut i = 0;
    while i < count {
        let item = body(i)?;
        results.push(item);
        i += 1;
    }
    Ok(results)
}

// Probe only the position preflight and per-column ordinal test from verify_base.
#[derive(Debug, PartialEq, Eq)]
pub enum OrdinalError {
    Geometry,
    Authentication,
}

pub fn proposed_base_ordinals(
    positions: &[usize],
    opened_ordinals: &[usize],
) -> Result<(), OrdinalError> {
    if positions.len() != opened_ordinals.len() {
        return Err(OrdinalError::Geometry);
    }
    proposed_ordered_checks(positions.len(), |i| {
        let (at, opened_at) = (positions[i], opened_ordinals[i]);
        if at != opened_at {
            return Err(OrdinalError::Authentication);
        }
        Ok(())
    })?;
    Ok(())
}
