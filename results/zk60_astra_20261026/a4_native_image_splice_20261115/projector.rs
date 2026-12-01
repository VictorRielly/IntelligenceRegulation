//! Exact N16 projector and deterministic local/field relation checker.
//! No commitment, succinct verifier, privacy or task-quality claim.
use crate::field::Fp2;
pub const T: usize = 256;
pub const D: usize = 1024;
pub const R: usize = 64;
pub const MERGED: usize = 4096;
pub const OUT_D: usize = 3072;
pub const W: usize = T * D;
pub const OUT_W: usize = R * OUT_D;
pub const WITNESS_WORDS: usize = 3_081_216;
pub const NAMES: [&str; 21] = [
    "norm_ss",
    "norm_d",
    "norm_lo",
    "norm_hi",
    "norm",
    "norm_rho",
    "norm_sigma",
    "merged",
    "merge_acc",
    "merge_output",
    "merge_rem",
    "merge_comp",
    "linear1_acc",
    "linear1_output",
    "linear1_rem",
    "linear1_comp",
    "activated",
    "linear2_acc",
    "output",
    "linear2_rem",
    "linear2_comp",
];
pub const SS: usize = 0;
pub const ROOT: usize = 1;
pub const LO: usize = 2;
pub const HI: usize = 3;
pub const NORM: usize = 4;
pub const RHO: usize = 5;
pub const SIGMA: usize = 6;
pub const MERGE: usize = 7;
pub const M_ACC: usize = 8;
pub const M_OUT: usize = 9;
pub const L1_ACC: usize = 12;
pub const L1_OUT: usize = 13;
pub const ACT: usize = 16;
pub const L2_ACC: usize = 17;
pub const OUTPUT: usize = 18;
pub type Result<T> = std::result::Result<T, &'static str>;
fn require(v: bool, why: &'static str) -> Result<()> {
    if v {
        Ok(())
    } else {
        Err(why)
    }
}
fn f(x: i64) -> Fp2 {
    Fp2::from_i64(x)
}
fn zero(v: Fp2, why: &'static str) -> Result<()> {
    require(v == Fp2::ZERO, why)
}
fn i16_ok(v: i64) -> bool {
    (-32768..=32767).contains(&v)
}
fn i8_ok(v: i64) -> bool {
    (-128..=127).contains(&v)
}
fn u24_ok(v: i64) -> bool {
    (0..1 << 24).contains(&v)
}
pub fn plane_len(i: usize) -> usize {
    match i {
        0..=3 => T,
        4..=7 => W,
        8..=11 => R * D,
        12..=20 => OUT_W,
        _ => panic!("projector plane"),
    }
}
#[derive(Clone)]
pub struct Model {
    pub cn: i64,
    pub tn: u32,
    pub eps: i64,
    pub shifts: [u32; 3],
    pub norm_wrho: u32,
    pub input_scale: i32,
    pub output_unit_bits: u64,
    pub calibration: [u8; 32],
    pub gamma: Vec<i8>,
    pub merger: Vec<i8>,
    pub linear1: Vec<i8>,
    pub linear2: Vec<i8>,
    pub activation: Vec<i16>,
}
impl Model {
    pub fn validate(&self) -> Result<()> {
        require(
            self.gamma.len() == D
                && self.merger.len() == D * MERGED
                && self.linear1.len() == OUT_D * D
                && self.linear2.len() == OUT_D * OUT_D
                && self.activation.len() == 256,
            "projector model geometry",
        )?;
        require(
            [&self.gamma, &self.merger, &self.linear1, &self.linear2]
                .iter()
                .all(|v| v.iter().all(|&v| v != -128)),
            "projector signed table domain",
        )?;
        require(
            (1..=1 << 20).contains(&self.cn)
                && self.tn <= 2
                && (1..1 << 40).contains(&self.eps)
                && self.norm_wrho == 24,
            "projector norm constants",
        )?;
        require(
            self.shifts[0] <= 16 && self.shifts[1] <= 16 && self.shifts[2] <= 24,
            "projector shift window",
        )?;
        let unit = f64::from_bits(self.output_unit_bits);
        require(
            self.input_scale == -1 && unit.is_finite() && unit > 0.0 && self.calibration != [0; 32],
            "projector scale/calibration metadata",
        )?;
        require(self.activation[128] == 0, "projector GELU zero/padding")?;
        let max_d = (self.eps as u64 + D as u64 * 32768u64.pow(2)).isqrt();
        require(
            2 * (max_d << self.tn) < 1 << 24,
            "projector norm remainder bound",
        )
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub p: Vec<Vec<i64>>,
}
impl Witness {
    pub fn zero() -> Self {
        Self {
            p: (0..21).map(|i| vec![0; plane_len(i)]).collect(),
        }
    }
}
fn input(x: &[i64]) -> Result<()> {
    require(
        x.len() == W && x.iter().all(|&v| i16_ok(v)),
        "projector input extent/range",
    )
}
pub fn merge_index(r: usize, c: usize) -> usize {
    ((2 * (r / 8) + (c % 4) / 2) * 16 + 2 * (r % 8) + c % 2) * D + c / 4
}
fn norm(m: &Model, x: &[i64], w: &mut Witness) -> Result<()> {
    for t in 0..T {
        let ss = m.eps + x[t * D..(t + 1) * D].iter().map(|&v| v * v).sum::<i64>();
        let d = (ss as u64).isqrt() as i64;
        let lo = ss - d * d;
        let hi = 2 * d - lo;
        require(
            d > 0 && [d, lo, hi].iter().all(|&v| u24_ok(v)),
            "projector isqrt domain",
        )?;
        w.p[SS][t] = ss;
        w.p[ROOT][t] = d;
        w.p[LO][t] = lo;
        w.p[HI][t] = hi;
        let dv = d << m.tn;
        let den = 2 * dv;
        for j in 0..D {
            let k = t * D + j;
            let num = 2 * x[k] * i64::from(m.gamma[j]) * m.cn + dv;
            let q = num.div_euclid(den);
            let rho = num.rem_euclid(den);
            let sigma = den - 1 - rho;
            require(
                i16_ok(q) && u24_ok(rho) && u24_ok(sigma),
                "projector norm output/range",
            )?;
            w.p[NORM][k] = q;
            w.p[RHO][k] = rho;
            w.p[SIGMA][k] = sigma;
        }
    }
    Ok(())
}
fn quant(acc: i64, shift: u32) -> (i64, i64, i64) {
    let den = 1i64 << shift;
    let centered = acc + den / 2;
    let q = centered.div_euclid(den);
    let rem = centered.rem_euclid(den);
    (q, rem, den - 1 - rem)
}
fn mat(
    w: &mut Witness,
    src: usize,
    acc: usize,
    cols: usize,
    out: usize,
    weights: &[i8],
    shift: u32,
    bits: u32,
) -> Result<()> {
    for t in 0..R {
        for j in 0..out {
            let dot = w.p[src][t * cols..(t + 1) * cols]
                .iter()
                .zip(&weights[j * cols..(j + 1) * cols])
                .map(|(&x, &v)| x * i64::from(v))
                .sum::<i64>();
            let (q, rem, comp) = quant(dot, shift);
            require(
                if bits == 8 { i8_ok(q) } else { i16_ok(q) },
                "projector matrix output range",
            )?;
            let z = t * out + j;
            w.p[acc][z] = dot;
            w.p[acc + 1][z] = q;
            w.p[acc + 2][z] = rem;
            w.p[acc + 3][z] = comp;
        }
    }
    Ok(())
}
pub fn forward(m: &Model, x: &[i64]) -> Result<Witness> {
    m.validate()?;
    input(x)?;
    let mut w = Witness::zero();
    norm(m, x, &mut w)?;
    for r in 0..R {
        for c in 0..MERGED {
            w.p[MERGE][r * MERGED + c] = w.p[NORM][merge_index(r, c)];
        }
    }
    mat(&mut w, MERGE, M_ACC, MERGED, D, &m.merger, m.shifts[0], 8)?;
    mat(&mut w, M_OUT, L1_ACC, D, OUT_D, &m.linear1, m.shifts[1], 8)?;
    for z in 0..OUT_W {
        w.p[ACT][z] = i64::from(m.activation[(w.p[L1_OUT][z] + 128) as usize]);
    }
    mat(
        &mut w,
        ACT,
        L2_ACC,
        OUT_D,
        OUT_D,
        &m.linear2,
        m.shifts[2],
        16,
    )?;
    Ok(w)
}
fn check_quotient(
    w: &Witness,
    acc: usize,
    shift: u32,
    input_max: i64,
    cols: usize,
    bits: u32,
) -> Result<()> {
    let den = 1i64 << shift;
    let bound = cols as i64 * input_max * 127;
    for z in 0..w.p[acc].len() {
        let a = w.p[acc][z];
        let q = w.p[acc + 1][z];
        let r = w.p[acc + 2][z];
        let c = w.p[acc + 3][z];
        require(
            (-bound..=bound).contains(&a) && if bits == 8 { i8_ok(q) } else { i16_ok(q) },
            "projector quotient signed domains",
        )?;
        require(
            (0..den).contains(&r) && (0..den).contains(&c),
            "projector quotient remainder domain",
        )?;
        zero(
            f(a).add(f(den / 2)).sub(f(q).mul(f(den))).sub(f(r)),
            "projector quotient relation",
        )?;
        zero(
            f(r).add(f(c)).sub(f(den - 1)),
            "projector quotient complement",
        )?;
    }
    Ok(())
}
fn check_mat(
    w: &Witness,
    src: usize,
    acc: usize,
    cols: usize,
    out: usize,
    weights: &[i8],
) -> Result<()> {
    for t in 0..R {
        for j in 0..out {
            let dot = w.p[src][t * cols..(t + 1) * cols]
                .iter()
                .zip(&weights[j * cols..(j + 1) * cols])
                .map(|(&x, &v)| x * i64::from(v))
                .sum::<i64>();
            zero(
                f(w.p[acc][t * out + j]).sub(f(dot)),
                "projector matrix definition",
            )?;
        }
    }
    Ok(())
}
pub fn check(m: &Model, x: &[i64], w: &Witness) -> Result<()> {
    m.validate()?;
    input(x)?;
    require(
        w.p.len() == 21 && (0..21).all(|i| w.p[i].len() == plane_len(i)),
        "projector witness geometry",
    )?;
    for t in 0..T {
        let ss = m.eps + x[t * D..(t + 1) * D].iter().map(|&v| v * v).sum::<i64>();
        require(w.p[SS][t] == ss, "projector square sum")?;
        let d = w.p[ROOT][t];
        let lo = w.p[LO][t];
        let hi = w.p[HI][t];
        require(
            d > 0 && [d, lo, hi].iter().all(|&v| u24_ok(v)),
            "projector root/gap ranges",
        )?;
        zero(
            f(ss).sub(f(d).mul(f(d))).sub(f(lo)),
            "projector isqrt lower",
        )?;
        zero(f(2 * d).sub(f(lo)).sub(f(hi)), "projector isqrt upper")?;
        let dv = d << m.tn;
        let den = 2 * dv;
        for j in 0..D {
            let z = t * D + j;
            let y = w.p[NORM][z];
            let rho = w.p[RHO][z];
            let sigma = w.p[SIGMA][z];
            require(
                i16_ok(y) && u24_ok(rho) && u24_ok(sigma),
                "projector norm domains",
            )?;
            zero(
                f(2).mul(f(x[z]))
                    .mul(f(i64::from(m.gamma[j])))
                    .mul(f(m.cn))
                    .add(f(dv))
                    .sub(f(y).mul(f(den)))
                    .sub(f(rho)),
                "projector norm quotient",
            )?;
            zero(
                f(rho).add(f(sigma)).sub(f(den - 1)),
                "projector norm complement",
            )?;
        }
    }
    for r in 0..R {
        for c in 0..MERGED {
            require(
                w.p[MERGE][r * MERGED + c] == w.p[NORM][merge_index(r, c)],
                "projector patch permutation",
            )?;
        }
    }
    check_quotient(w, M_ACC, m.shifts[0], 32768, MERGED, 8)?;
    check_quotient(w, L1_ACC, m.shifts[1], 128, D, 8)?;
    for z in 0..OUT_W {
        require(
            w.p[ACT][z] == i64::from(m.activation[(w.p[L1_OUT][z] + 128) as usize]),
            "projector GELU lookup",
        )?;
    }
    check_quotient(w, L2_ACC, m.shifts[2], 32768, OUT_D, 16)?;
    check_mat(w, MERGE, M_ACC, MERGED, D, &m.merger)?;
    check_mat(w, M_OUT, L1_ACC, D, OUT_D, &m.linear1)?;
    check_mat(w, ACT, L2_ACC, OUT_D, OUT_D, &m.linear2)
}

fn change(v: i64, hi: i64) -> i64 {
    if v < hi {
        v + 1
    } else {
        v - 1
    }
}
pub fn controls(m: &Model, x: &[i64], w: &Witness) -> Result<usize> {
    check(m, x, w)?;
    let mut count = 0;
    for p in 0..21 {
        for z in [0, w.p[p].len() / 2, w.p[p].len() - 1] {
            let mut bad = w.clone();
            bad.p[p][z] += 1;
            require(
                check(m, x, &bad).is_err(),
                "accepted altered projector plane",
            )?;
            count += 1;
        }
    }
    for z in [0, W / 2, W - 1] {
        let mut bad = x.to_vec();
        bad[z] = change(bad[z], 32767);
        require(
            check(m, &bad, w).is_err(),
            "accepted altered projector input",
        )?;
        count += 1;
    }
    for which in 0..3 {
        let mut other = m.clone();
        other.shifts[which] = if other.shifts[which] > 0 {
            other.shifts[which] - 1
        } else {
            1
        };
        require(
            check(&other, x, w).is_err(),
            "accepted altered projector shift",
        )?;
        count += 1;
    }
    let mut other = m.clone();
    other.cn += 1;
    require(
        check(&other, x, w).is_err(),
        "accepted altered projector cn",
    )?;
    count += 1;
    let mut other = m.clone();
    other.eps += 1;
    require(
        check(&other, x, w).is_err(),
        "accepted altered projector eps",
    )?;
    count += 1;
    let mut other = m.clone();
    let j = (0..D)
        .find(|&j| (0..T).any(|t| x[t * D + j] != 0))
        .ok_or("no live gain coordinate")?;
    other.gamma[j] = change(i64::from(other.gamma[j]), 127) as i8;
    require(
        check(&other, x, w).is_err(),
        "accepted altered projector gamma",
    )?;
    count += 1;
    let mut other = m.clone();
    other.tn = if other.tn > 0 { other.tn - 1 } else { 1 };
    require(
        check(&other, x, w).is_err(),
        "accepted altered projector tn",
    )?;
    count += 1;
    for (which, src, cols, out) in [
        (0, MERGE, MERGED, D),
        (1, M_OUT, D, OUT_D),
        (2, ACT, OUT_D, OUT_D),
    ] {
        let mut other = m.clone();
        let col = (0..cols)
            .find(|&j| (0..R).any(|t| w.p[src][t * cols + j] != 0))
            .ok_or("no live input for model control")?;
        let table = match which {
            0 => &mut other.merger,
            1 => &mut other.linear1,
            _ => &mut other.linear2,
        };
        let z = (out - 1) * cols + col;
        table[z] = change(i64::from(table[z]), 127) as i8;
        require(
            check(&other, x, w).is_err(),
            "accepted altered projector weight",
        )?;
        count += 1;
    }
    let mut other = m.clone();
    let index = (w.p[L1_OUT]
        .iter()
        .find(|&&v| v != 0)
        .ok_or("no live GELU index for control")?
        + 128) as usize;
    other.activation[index] = change(i64::from(other.activation[index]), 32767) as i16;
    require(
        check(&other, x, w).is_err(),
        "accepted altered literal GELU",
    )?;
    count += 1;
    Ok(count)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn model() -> Model {
        Model {
            cn: 1,
            tn: 0,
            eps: 1,
            shifts: [0; 3],
            norm_wrho: 24,
            input_scale: -1,
            output_unit_bits: 1f64.to_bits(),
            calibration: [1; 32],
            gamma: vec![1; D],
            merger: vec![0; D * MERGED],
            linear1: vec![0; OUT_D * D],
            linear2: vec![0; OUT_D * OUT_D],
            activation: vec![0; 256],
        }
    }
    #[test]
    fn half_up_uses_euclidean_remainders() {
        assert_eq!(quant(-4, 1), (-2, 1, 0));
        assert_eq!(quant(-3, 1), (-1, 0, 1));
        assert_eq!(quant(-2, 0), (-2, 0, 0));
        assert_eq!(quant(3, 1), (2, 0, 1));
    }
    #[test]
    fn all_patch_coordinates_are_a_bijection() {
        let mut seen = vec![false; W];
        for r in 0..R {
            for c in 0..MERGED {
                let i = merge_index(r, c);
                assert!(i < W && !seen[i]);
                seen[i] = true;
            }
        }
        assert!(seen.into_iter().all(|x| x));
        assert_eq!(merge_index(63, 4095), W - 1);
    }
    #[test]
    fn projector_norm_includes_negative_i16_endpoint() {
        let mut m = model();
        m.cn = 32768;
        let mut x = vec![0; W];
        x[0] = -32768;
        let mut w = Witness::zero();
        norm(&m, &x, &mut w).unwrap();
        assert_eq!(w.p[NORM][0], -32768);
        assert_eq!(w.p[RHO][0], 32768);
    }
    #[test]
    fn model_class_and_scale_refusals() {
        let mut m = model();
        m.validate().unwrap();
        m.gamma[0] = -128;
        assert!(m.validate().is_err());
        m.gamma[0] = 1;
        m.output_unit_bits = f64::NAN.to_bits();
        assert!(m.validate().is_err());
        m.output_unit_bits = 1f64.to_bits();
        m.shifts[2] = 25;
        assert!(m.validate().is_err());
        m.shifts[2] = 24;
        m.input_scale = 0;
        assert!(m.validate().is_err());
    }
    #[test]
    fn shapes_and_word_count() {
        assert_eq!((0..21).map(plane_len).sum::<usize>(), WITNESS_WORDS);
        assert_eq!(plane_len(OUTPUT), 196608);
    }
}
