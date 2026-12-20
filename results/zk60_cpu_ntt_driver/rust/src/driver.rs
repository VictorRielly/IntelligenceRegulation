/// Read a dense source row in bit-reversed order into width-one groups.
fn initial_groups(source: &[Fp], log: u32) -> Vec<Vec<Fp>> {
    let count = source.len();
    let mut groups = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let at = proposed_bit_reversed_slot(j, log);
        let mut group = Vec::with_capacity(1);
        group.push(source[at]);
        groups.push(group);
        j += 1;
    }
    groups
}

/// One complete width, grouping the outputs in natural within-group order.
fn merge_groups(groups: &[Vec<Fp>], twiddles: &[Fp], stride: usize) -> Vec<Vec<Fp>> {
    let count = groups.len() / 2;
    let mut next = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let (mut low, high) = proposed_forward_width_pass(
            &groups[2 * j], &groups[2 * j + 1], twiddles, stride, 0,
        );
        low.extend_from_slice(&high);
        next.push(low);
        j += 1;
    }
    next
}

/// A dense, power-of-two row, with its known log and a sufficient table log.
pub fn proposed_forward(source: &[Fp], log: u32, max_log: u32) -> Vec<Fp> {
    let twiddles = proposed_forward_twiddles(max_log);
    let max_n = 1usize << max_log;
    let mut groups = initial_groups(source, log);
    let mut width = 1usize;
    let mut s = 0u32;
    while s < log {
        width *= 2;
        groups = merge_groups(&groups, &twiddles, max_n / width);
        s += 1;
    }
    groups[0].clone()
}
