/// Reverse exactly log low bits by reading them least-significant first.
pub fn proposed_bit_reversed_slot(mut position: usize, mut log: u32) -> usize {
    let mut reversed = 0usize;
    while log != 0 {
        reversed = 2 * reversed + position % 2;
        position /= 2;
        log -= 1;
    }
    reversed
}

/// One prepared CPU BAT coefficient lane, in the original sparse input order.
pub fn proposed_bit_reversed_scatter(row: &mut [Fp], pairs: &[(usize, Fp)], log: u32) {
    let mut j = 0;
    while j < pairs.len() {
        let (at, value) = pairs[j];
        let index = proposed_bit_reversed_slot(at, log);
        row[index] = row[index].add(value);
        j += 1;
    }
}
