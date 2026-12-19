// Proposed serial width-two pass after the shipped verifier has selected large CPU BAT
// and scattered coefficients into bit-reversed order. The shipped pass runs in Rayon.

pub fn cpu_butterfly(lo: Fp, hi: Fp, twiddle: Fp) -> (Fp, Fp) {
    let u = lo;
    let v = hi.mul(twiddle);
    (u.add(v), u.sub(v))
}

pub fn proposed_cpu_first_pass(rows: &[Fp], first_twiddle: Fp) -> Vec<Fp> {
    let pairs = rows.len() / 2;
    let mut output = Vec::new();
    let mut pair = 0;
    while pair < pairs {
        let index = 2 * pair;
        let (lo, hi) = cpu_butterfly(rows[index], rows[index + 1], first_twiddle);
        output.push(lo);
        output.push(hi);
        pair += 1;
    }
    output
}
