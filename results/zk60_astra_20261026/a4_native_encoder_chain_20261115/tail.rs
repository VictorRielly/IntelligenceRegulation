//! Full first encoder tail: integer witness and deterministic field-relation oracle.
//! This is not a commitment, succinct verifier, or privacy proof. All model and
//! witness reads must later be authenticated, with range/table lookup arguments.
use crate::field::{Fp2, P};

pub const TOKENS: usize = 256;
pub const WIDTH: usize = 1024;
pub const FFN: usize = 4096;
pub const WORDS: usize = TOKENS * WIDTH;
pub const FWORDS: usize = TOKENS * FFN;
pub const WITNESS_WORDS: usize = 17_826_816;
pub const PLANE_NAMES: [&str; 33] = [
    "ao_acc",
    "ao",
    "ao_rem",
    "ao_comp",
    "x1",
    "norm_ss",
    "norm_d",
    "norm_lo",
    "norm_hi",
    "norm",
    "norm_rho",
    "norm_sigma",
    "gate_acc",
    "gate",
    "gate_rem",
    "gate_comp",
    "up_acc",
    "up",
    "up_rem",
    "up_comp",
    "act",
    "hidden_acc",
    "hidden",
    "hidden_rem",
    "hidden_comp",
    "down_acc",
    "down",
    "down_rem",
    "down_comp",
    "residual_acc",
    "output",
    "residual_rem",
    "residual_comp",
];
pub const AO_ACC: usize = 0;
pub const AO: usize = 1;
pub const X1: usize = 4;
pub const SS: usize = 5;
pub const D: usize = 6;
pub const LO: usize = 7;
pub const HI: usize = 8;
pub const NORM: usize = 9;
pub const RHO: usize = 10;
pub const SIGMA: usize = 11;
pub const GATE_ACC: usize = 12;
pub const GATE: usize = 13;
pub const UP_ACC: usize = 16;
pub const UP: usize = 17;
pub const ACT: usize = 20;
pub const HIDDEN_ACC: usize = 21;
pub const HIDDEN: usize = 22;
pub const DOWN_ACC: usize = 25;
pub const DOWN: usize = 26;
pub const RESIDUAL_ACC: usize = 29;
pub const OUTPUT: usize = 30;
pub type Result<T> = std::result::Result<T, &'static str>;
fn require(ok: bool, why: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(why)
    }
}
pub fn f(x: i64) -> Fp2 {
    Fp2::from_i64(x)
}
fn zero(x: Fp2, why: &'static str) -> Result<()> {
    require(x == Fp2::ZERO, why)
}
fn i16_ok(x: i64) -> bool {
    (-32768..=32767).contains(&x)
}
fn n16_ok(x: i64) -> bool {
    (-32767..=32767).contains(&x)
}
fn i8_ok(x: i64) -> bool {
    (-128..=127).contains(&x)
}
fn n8_ok(x: i64) -> bool {
    (-127..=127).contains(&x)
}
fn u24_ok(x: i64) -> bool {
    (0..1 << 24).contains(&x)
}
pub fn plane_len(p: usize) -> usize {
    match p {
        5..=8 => TOKENS,
        12..=24 => FWORDS,
        0..=32 => WORDS,
        _ => panic!("plane index"),
    }
}

#[derive(Clone)]
pub struct Model {
    pub gamma: Vec<i8>,
    pub act: Vec<i16>,
    /// Every matrix is output-major, including the transposed source FFN arrays.
    pub wo: Vec<i8>,
    pub wg: Vec<i8>,
    pub wu: Vec<i8>,
    pub wd: Vec<i8>,
    pub cn: i64,
    pub tn: u32,
    pub eps: i64,
    /// AO, gate, up, hidden product, down, residual2.
    pub shifts: [u32; 6],
    pub input_scale: i32,
    pub output_scale: i32,
    pub norm_wrho: u32,
    pub calibration: [u8; 32],
}
impl Model {
    pub fn validate(&self) -> Result<()> {
        require(
            self.gamma.len() == WIDTH
                && self.act.len() == 256
                && self.wo.len() == WIDTH * WIDTH
                && self.wg.len() == FFN * WIDTH
                && self.wu.len() == FFN * WIDTH
                && self.wd.len() == WIDTH * FFN,
            "model geometry",
        )?;
        require(
            [&self.gamma, &self.wo, &self.wg, &self.wu, &self.wd]
                .iter()
                .all(|v| v.iter().all(|&x| x != -128))
                && self.act.iter().all(|&x| x != -32768),
            "model table domain",
        )?;
        require(
            (1..=1 << 20).contains(&self.cn)
                && self.tn <= 2
                && (1..1 << 40).contains(&self.eps)
                && self.norm_wrho == 24,
            "normalization constants",
        )?;
        require(
            self.shifts[..5].iter().all(|&s| s <= 16) && self.shifts[5] <= 7,
            "requant constants",
        )?;
        require(
            (-31..=31).contains(&self.input_scale)
                && (-31..=31).contains(&self.output_scale)
                && self.output_scale == self.input_scale + self.shifts[5] as i32,
            "residual scale metadata",
        )?;
        require(self.calibration != [0; 32], "missing calibration binding")?;
        let max_d = (self.eps as u64 + WIDTH as u64 * 32768u64.pow(2)).isqrt();
        require(2 * (max_d << self.tn) < 1 << 24, "norm remainder bound")?;
        require(
            (1u128 << 50) < P as u128,
            "conditional integer lifting bound",
        )
    }
}
#[derive(Clone)]
pub struct Input {
    pub x: Vec<i64>,
    pub o: Vec<i64>,
}
impl Input {
    pub fn validate(&self) -> Result<()> {
        require(
            self.x.len() == WORDS && self.o.len() == WORDS,
            "input geometry",
        )?;
        require(
            self.x.iter().all(|&x| i16_ok(x)) && self.o.iter().all(|&x| n8_ok(x)),
            "input ranges",
        )
    }
}
#[derive(Debug, PartialEq, Eq)]
pub struct Witness {
    pub p: [Vec<i64>; 33],
}
impl Witness {
    pub fn zero() -> Self {
        Self {
            p: std::array::from_fn(|p| vec![0; plane_len(p)]),
        }
    }
}
pub fn requant_relations(acc: Fp2, out: Fp2, rem: Fp2, comp: Fp2, den: Fp2, half: Fp2) -> [Fp2; 2] {
    [
        acc.add(half).sub(out.mul(den)).sub(rem),
        rem.add(comp).sub(den).add(Fp2::ONE),
    ]
}
pub fn norm_relations(
    x: Fp2,
    y: Fp2,
    d: Fp2,
    rho: Fp2,
    sigma: Fp2,
    gamma: Fp2,
    cn: Fp2,
    pow_tn: Fp2,
) -> [Fp2; 2] {
    let dv = d.mul(pow_tn);
    let den = dv.add(dv);
    [
        x.mul(gamma)
            .mul(cn)
            .mul(f(2))
            .add(dv)
            .sub(y.mul(den))
            .sub(rho),
        rho.add(sigma).sub(den).add(Fp2::ONE),
    ]
}
fn dot(x: &[i64], w: &[i8]) -> i64 {
    x.iter().zip(w).map(|(&a, &b)| a * i64::from(b)).sum()
}
fn matmul(x: &[i64], w: &[i8], ni: usize, no: usize) -> Vec<i64> {
    let mut out = vec![0; TOKENS * no];
    for j in 0..no {
        let row = &w[j * ni..(j + 1) * ni];
        if row.iter().all(|&v| v == 0) {
            continue;
        }
        for t in 0..TOKENS {
            out[t * no + j] = dot(&x[t * ni..(t + 1) * ni], row);
        }
    }
    out
}
fn check_matrix(
    x: &[i64],
    weights: &[i8],
    ni: usize,
    no: usize,
    acc: &[i64],
    why: &'static str,
) -> Result<()> {
    for j in 0..no {
        let row = &weights[j * ni..(j + 1) * ni];
        let empty = row.iter().all(|&v| v == 0);
        for t in 0..TOKENS {
            let value = if empty {
                0
            } else {
                dot(&x[t * ni..(t + 1) * ni], row)
            };
            zero(f(acc[t * no + j]).sub(f(value)), why)?;
        }
    }
    Ok(())
}
fn requant(w: &mut Witness, p: usize, shift: u32, range: fn(i64) -> bool) -> Result<()> {
    let den = 1i64 << shift;
    for k in 0..w.p[p].len() {
        let num = w.p[p][k] + den / 2;
        let q = num.div_euclid(den);
        let rem = num.rem_euclid(den);
        require(range(q), "forward requant overflow")?;
        w.p[p + 1][k] = q;
        w.p[p + 2][k] = rem;
        w.p[p + 3][k] = den - 1 - rem;
    }
    Ok(())
}
pub fn forward(m: &Model, x: &Input) -> Result<Witness> {
    m.validate()?;
    x.validate()?;
    let mut w = Witness::zero();
    w.p[AO_ACC] = matmul(&x.o, &m.wo, WIDTH, WIDTH);
    requant(&mut w, AO_ACC, m.shifts[0], i16_ok)?;
    for k in 0..WORDS {
        w.p[X1][k] = x.x[k] + w.p[AO][k];
        require(i16_ok(w.p[X1][k]), "first residual overflow")?;
    }
    for t in 0..TOKENS {
        let ss = m.eps
            + w.p[X1][t * WIDTH..(t + 1) * WIDTH]
                .iter()
                .map(|&v| v * v)
                .sum::<i64>();
        let d = (ss as u64).isqrt() as i64;
        w.p[SS][t] = ss;
        w.p[D][t] = d;
        w.p[LO][t] = ss - d * d;
        w.p[HI][t] = 2 * d - w.p[LO][t];
        let dv = d << m.tn;
        let den = 2 * dv;
        for j in 0..WIDTH {
            let k = t * WIDTH + j;
            let num = 2 * w.p[X1][k] * i64::from(m.gamma[j]) * m.cn + dv;
            w.p[NORM][k] = num.div_euclid(den);
            w.p[RHO][k] = num.rem_euclid(den);
            w.p[SIGMA][k] = den - 1 - w.p[RHO][k];
            require(n16_ok(w.p[NORM][k]), "normalization output overflow")?;
        }
    }
    w.p[GATE_ACC] = matmul(&w.p[NORM], &m.wg, WIDTH, FFN);
    requant(&mut w, GATE_ACC, m.shifts[1], i8_ok)?;
    w.p[UP_ACC] = matmul(&w.p[NORM], &m.wu, WIDTH, FFN);
    requant(&mut w, UP_ACC, m.shifts[2], i16_ok)?;
    for k in 0..FWORDS {
        w.p[ACT][k] = i64::from(m.act[(w.p[GATE][k] + 128) as usize]);
        w.p[HIDDEN_ACC][k] = w.p[ACT][k] * w.p[UP][k];
    }
    requant(&mut w, HIDDEN_ACC, m.shifts[3], i16_ok)?;
    w.p[DOWN_ACC] = matmul(&w.p[HIDDEN], &m.wd, FFN, WIDTH);
    requant(&mut w, DOWN_ACC, m.shifts[4], i16_ok)?;
    for k in 0..WORDS {
        w.p[RESIDUAL_ACC][k] = w.p[X1][k] + (w.p[DOWN][k] << m.shifts[5]);
    }
    requant(&mut w, RESIDUAL_ACC, m.shifts[5], i16_ok)?;
    Ok(w)
}

/// Full witness checker. It validates all domains and inexpensive local equations
/// before matrix products, so a malformed coordinate never reaches unsafe arithmetic.
/// Each product is recomputed from the public matrix and supplied, checked input.
pub fn check(m: &Model, x: &Input, w: &Witness) -> Result<()> {
    m.validate()?;
    x.validate()?;
    require(
        (0..33).all(|p| w.p[p].len() == plane_len(p)),
        "witness geometry",
    )?;
    for p in [AO, X1, UP, HIDDEN, DOWN, OUTPUT] {
        require(w.p[p].iter().all(|&v| i16_ok(v)), "signed16 witness range")?;
    }
    require(w.p[NORM].iter().all(|&v| n16_ok(v)), "N16 witness range")?;
    require(w.p[GATE].iter().all(|&v| i8_ok(v)), "gate I8 range")?;
    require(w.p[ACT].iter().all(|&v| n16_ok(v)), "activation range")?;
    for p in [LO, HI, RHO, SIGMA] {
        require(
            w.p[p].iter().all(|&v| u24_ok(v)),
            "unsigned24 witness range",
        )?;
    }
    let max_ss = m.eps + WIDTH as i64 * 32768i64.pow(2);
    let max_d = (max_ss as u64).isqrt() as i64;
    require(
        w.p[SS].iter().all(|v| (m.eps..=max_ss).contains(v))
            && w.p[D].iter().all(|v| (1..=max_d).contains(v)),
        "normalization sum/root range",
    )?;
    let rq = [
        (AO_ACC, m.shifts[0], 1024 * 127 * 127),
        (GATE_ACC, m.shifts[1], 1024 * 32767 * 127),
        (UP_ACC, m.shifts[2], 1024 * 32767 * 127),
        (HIDDEN_ACC, m.shifts[3], 32767 * 32768),
        (DOWN_ACC, m.shifts[4], 4096i64 * 32768 * 127),
        (RESIDUAL_ACC, m.shifts[5], 32768 + (32768 << m.shifts[5])),
    ];
    for &(p, s, bound) in &rq {
        let den = 1i64 << s;
        require(
            w.p[p].iter().all(|v| (-bound..=bound).contains(v)),
            "accumulator range",
        )?;
        require(
            w.p[p + 2]
                .iter()
                .chain(&w.p[p + 3])
                .all(|v| (0..den).contains(v)),
            "requant remainder range",
        )?;
        for k in 0..w.p[p].len() {
            for equation in requant_relations(
                f(w.p[p][k]),
                f(w.p[p + 1][k]),
                f(w.p[p + 2][k]),
                f(w.p[p + 3][k]),
                f(den),
                f(den / 2),
            ) {
                zero(equation, "requant relation")?;
            }
        }
    }
    for t in 0..TOKENS {
        let d = w.p[D][t];
        let ss = w.p[SS][t];
        let sum = m.eps
            + w.p[X1][t * WIDTH..(t + 1) * WIDTH]
                .iter()
                .map(|&v| v * v)
                .sum::<i64>();
        zero(f(ss).sub(f(sum)), "normalization square sum relation")?;
        zero(
            f(ss).sub(f(d).mul(f(d))).sub(f(w.p[LO][t])),
            "isqrt relation",
        )?;
        zero(
            f(d).mul(f(d)).add(f(2 * d)).sub(f(ss)).sub(f(w.p[HI][t])),
            "isqrt relation",
        )?;
        for j in 0..WIDTH {
            let k = t * WIDTH + j;
            zero(
                f(w.p[X1][k]).sub(f(x.x[k])).sub(f(w.p[AO][k])),
                "first residual relation",
            )?;
            for equation in norm_relations(
                f(w.p[X1][k]),
                f(w.p[NORM][k]),
                f(d),
                f(w.p[RHO][k]),
                f(w.p[SIGMA][k]),
                f(i64::from(m.gamma[j])),
                f(m.cn),
                f(1 << m.tn),
            ) {
                zero(equation, "normalization relation")?;
            }
            zero(
                f(w.p[RESIDUAL_ACC][k])
                    .sub(f(w.p[X1][k]))
                    .sub(f(w.p[DOWN][k]).mul(f(1 << m.shifts[5]))),
                "second residual relation",
            )?;
        }
    }
    for k in 0..FWORDS {
        zero(
            f(w.p[ACT][k]).sub(f(i64::from(m.act[(w.p[GATE][k] + 128) as usize]))),
            "SiLU table relation",
        )?;
        zero(
            f(w.p[HIDDEN_ACC][k]).sub(f(w.p[ACT][k]).mul(f(w.p[UP][k]))),
            "hidden product relation",
        )?;
    }
    check_matrix(
        &x.o,
        &m.wo,
        WIDTH,
        WIDTH,
        &w.p[AO_ACC],
        "AO matrix relation",
    )?;
    check_matrix(
        &w.p[NORM],
        &m.wg,
        WIDTH,
        FFN,
        &w.p[GATE_ACC],
        "gate matrix relation",
    )?;
    check_matrix(
        &w.p[NORM],
        &m.wu,
        WIDTH,
        FFN,
        &w.p[UP_ACC],
        "up matrix relation",
    )?;
    check_matrix(
        &w.p[HIDDEN],
        &m.wd,
        FFN,
        WIDTH,
        &w.p[DOWN_ACC],
        "down matrix relation",
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    fn model() -> Model {
        Model {
            gamma: vec![1; WIDTH],
            act: vec![0; 256],
            wo: vec![0; WIDTH * WIDTH],
            wg: vec![0; FFN * WIDTH],
            wu: vec![0; FFN * WIDTH],
            wd: vec![0; WIDTH * FFN],
            cn: 4,
            tn: 2,
            eps: 1,
            shifts: [0; 6],
            input_scale: -11,
            output_scale: -11,
            norm_wrho: 24,
            calibration: [1; 32],
        }
    }
    fn input() -> Input {
        Input {
            x: vec![0; WORDS],
            o: vec![0; WORDS],
        }
    }
    #[test]
    fn negative_half_up_and_zero_shift() {
        let mut m = model();
        m.wo[0] = 1;
        m.shifts[0] = 1;
        let mut x = input();
        x.o[0] = -3;
        let w = forward(&m, &x).unwrap();
        assert_eq!((w.p[AO][0], w.p[2][0], w.p[3][0]), (-1, 0, 1));
        check(&m, &x, &w).unwrap();
        m.shifts[0] = 0;
        let w = forward(&m, &x).unwrap();
        assert_eq!((w.p[AO][0], w.p[2][0], w.p[3][0]), (-3, 0, 0));
        check(&m, &x, &w).unwrap();
    }
    #[test]
    fn exact_residual_and_later_layer_rescaling() {
        let mut m = model();
        let mut x = input();
        x.x[0] = -32768;
        x.x[1] = -5;
        x.x[2] = 32767;
        for s in [0, 3, 7] {
            m.shifts[5] = s;
            m.output_scale = m.input_scale + s as i32;
            let w = forward(&m, &x).unwrap();
            let den = 1i64 << s;
            for j in 0..3 {
                assert_eq!(w.p[OUTPUT][j], (x.x[j] + den / 2).div_euclid(den));
            }
            check(&m, &x, &w).unwrap();
        }
    }
    #[test]
    fn gate_minus128_uses_first_literal_table_entry() {
        let mut m = model();
        m.cn = 512;
        m.wg[0] = -1;
        m.act[0] = -7;
        m.wu[0] = 1;
        m.shifts[3] = 7;
        m.wd[0] = 1;
        let mut x = input();
        x.x[0] = 1;
        let w = forward(&m, &x).unwrap();
        assert_eq!((w.p[NORM][0], w.p[GATE][0], w.p[ACT][0]), (128, -128, -7));
        assert_eq!(w.p[UP][0], 128);
        assert_eq!(w.p[HIDDEN][0], -7);
        assert_eq!(w.p[OUTPUT][0], -6);
        check(&m, &x, &w).unwrap();
        m.act[0] = -6;
        assert_eq!(check(&m, &x, &w), Err("SiLU table relation"));
    }
    #[test]
    fn field_equalities_do_not_admit_compensated_out_of_range_values() {
        let m = model();
        let x = input();
        let mut w = forward(&m, &x).unwrap();
        w.p[AO][0] = 32768;
        w.p[2][0] = -32768;
        assert_eq!(
            requant_relations(f(0), f(32768), f(-32768), f(32768), f(1), f(0)),
            [Fp2::ZERO; 2]
        );
        assert_eq!(check(&m, &x, &w), Err("signed16 witness range"));
        w.p[AO][0] = 0;
        w.p[2][0] = 0;
        w.p[NORM][0] = -32768;
        assert_eq!(check(&m, &x, &w), Err("N16 witness range"));
        w.p[NORM][0] = i64::MIN;
        assert_eq!(check(&m, &x, &w), Err("N16 witness range"));
    }
    #[test]
    fn malformed_model_input_and_witness_fail_closed() {
        let mut m = model();
        m.wd[0] = -128;
        assert!(m.validate().is_err());
        m.wd[0] = 0;
        m.act[0] = -32768;
        assert!(m.validate().is_err());
        m.act[0] = 0;
        m.cn = i64::MAX;
        assert!(m.validate().is_err());
        m.cn = 4;
        m.tn = 3;
        assert!(m.validate().is_err());
        m.tn = 2;
        m.eps = 0;
        assert!(m.validate().is_err());
        m.eps = 1;
        m.norm_wrho = 23;
        assert!(m.validate().is_err());
        m.norm_wrho = 24;
        m.shifts[5] = 8;
        assert!(m.validate().is_err());
        m.shifts[5] = 0;
        m.output_scale = -10;
        assert!(m.validate().is_err());
        m.output_scale = -11;
        m.calibration = [0; 32];
        assert!(m.validate().is_err());
        m.calibration = [1; 32];
        let mut x = input();
        x.o[0] = -128;
        assert!(forward(&m, &x).is_err());
        x.o[0] = 0;
        let mut w = forward(&m, &x).unwrap();
        w.p[OUTPUT].pop();
        assert_eq!(check(&m, &x, &w), Err("witness geometry"));
        x.x.pop();
        assert_eq!(x.validate(), Err("input geometry"));
    }
    #[test]
    fn forward_refuses_intermediate_overflow() {
        let mut m = model();
        m.wo[0] = 127;
        m.wo[1] = 127;
        m.wo[2] = 127;
        let mut x = input();
        x.o[..3].fill(127);
        assert!(forward(&m, &x).is_err());
        m.wo.fill(0);
        m.wo[0] = 1;
        x.x[0] = 32767;
        assert_eq!(forward(&m, &x), Err("first residual overflow"));
        m.wo.fill(0);
        m.cn = 1 << 20;
        x.x[0] = 1;
        assert_eq!(forward(&m, &x), Err("normalization output overflow"));
    }
    #[test]
    fn all_planes_and_input_carry_are_checked() {
        let m = model();
        let mut x = input();
        let mut w = forward(&m, &x).unwrap();
        check(&m, &x, &w).unwrap();
        assert_eq!(w.p.iter().map(Vec::len).sum::<usize>(), WITNESS_WORDS);
        for p in 0..33 {
            *w.p[p].last_mut().unwrap() += 1;
            assert!(check(&m, &x, &w).is_err(), "plane {}", PLANE_NAMES[p]);
            *w.p[p].last_mut().unwrap() -= 1;
        }
        x.x[WORDS - 1] = 1;
        assert_eq!(check(&m, &x, &w), Err("first residual relation"));
    }
}
