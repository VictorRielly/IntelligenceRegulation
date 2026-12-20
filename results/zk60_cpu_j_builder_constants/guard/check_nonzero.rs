
pub enum DefinitionRefusal {
    ZeroBatchingChallenge,
}

/// The caller evaluates the slot's nonzero expressions in their stored order.
pub fn check_nonzero(values: &[Fp2]) -> Result<(), DefinitionRefusal> {
    let mut index = 0;
    while index < values.len() {
        if values[index].is_zero() {
            return Err(DefinitionRefusal::ZeroBatchingChallenge);
        }
        index += 1;
    }
    Ok(())
}
