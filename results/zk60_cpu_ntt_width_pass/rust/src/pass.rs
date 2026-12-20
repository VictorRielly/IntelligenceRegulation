/// Serial out-of-place form of forward_butterflies for a group or tile fragment.
pub fn proposed_forward_width_pass(
    lo: &[Fp], hi: &[Fp], tw: &[Fp], stride: usize, offset: usize,
) -> (Vec<Fp>, Vec<Fp>) {
    let count = if lo.len() < hi.len() { lo.len() } else { hi.len() };
    let mut low = Vec::with_capacity(count);
    let mut high = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let u = lo[j];
        let v = hi[j].mul(tw[(offset + j) * stride]);
        low.push(u.add(v));
        high.push(u.sub(v));
        j += 1;
    }
    (low, high)
}
