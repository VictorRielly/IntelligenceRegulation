/// Forward projection of NttTables::new, using a serial while loop.
pub fn proposed_forward_twiddles(max_log: u32) -> Vec<Fp> {
    let w = Fp::two_adic_root(max_log);
    let half = (1usize << max_log) / 2;
    let count = if half < 1 { 1 } else { half };
    let mut twiddles = Vec::with_capacity(count);
    let mut cur = Fp::ONE;
    let mut j = 0;
    while j < count {
        twiddles.push(cur);
        cur = cur.mul(w);
        j += 1;
    }
    twiddles
}
