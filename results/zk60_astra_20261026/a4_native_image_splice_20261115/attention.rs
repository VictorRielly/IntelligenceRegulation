//! Full noncausal image attention witness and field relations.
//! This deterministic oracle is not a succinct proof or a private verifier.
//! The committed stage must authenticate every plane/range and bind the model.
use crate::field::{Fp2, P};
pub const TOKENS: usize = 256;
pub const HEADS: usize = 16;
pub const HEAD_DIM: usize = 64;
pub const WIDTH: usize = HEADS * HEAD_DIM;
pub const WORDS: usize = TOKENS * WIDTH;
pub const ROWS: usize = HEADS * TOKENS;
pub const SCORES: usize = ROWS * TOKENS;
pub const PAIRS: usize = TOKENS * HEAD_DIM / 2;
pub type Result<T> = std::result::Result<T, &'static str>;
fn require(ok: bool, why: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(why)
    }
}
pub fn f(v: i64) -> Fp2 {
    Fp2::from_i64(v)
}
fn zero(v: Fp2, why: &'static str) -> Result<()> {
    require(v == Fp2::ZERO, why)
}
pub fn token_index(t: usize, h: usize, c: usize) -> usize {
    (t * HEADS + h) * HEAD_DIM + c
}
pub fn head_index(h: usize, t: usize, c: usize) -> usize {
    (h * TOKENS + t) * HEAD_DIM + c
}
pub fn score_index(h: usize, t: usize, j: usize) -> usize {
    (h * TOKENS + t) * TOKENS + j
}
fn n8(v: i64) -> bool {
    (-127..=127).contains(&v)
}
fn u24(v: i64) -> bool {
    (0..1 << 24).contains(&v)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    /// Public canonical axial tables: [token, paired channel], shared by heads.
    pub cos: Vec<i16>,
    pub sin: Vec<i16>,
    pub exp: Vec<u16>,
    pub rope_shift: u32,
    pub score_shift: u32,
    pub output_shift: u32,
    pub fractional_rope: u32,
    pub fractional_exp: u32,
    pub fractional_probability: u32,
    /// Same complete calibration metadata digest used by the preceding QKV stage.
    pub calibration: [u8; 32],
}
impl Model {
    pub fn validate(&self) -> Result<()> {
        require(
            self.cos.len() == PAIRS && self.sin.len() == PAIRS && self.exp.len() == 256,
            "attention model geometry",
        )?;
        require(
            self.fractional_rope == 7
                && self.rope_shift == 7
                && self.fractional_exp == 9
                && self.fractional_probability == 12
                && self.score_shift <= 16
                && self.output_shift <= 16,
            "attention numeric class",
        )?;
        require(
            self.cos
                .iter()
                .chain(&self.sin)
                .all(|&v| (-128..=128).contains(&v))
                && self.exp[0] == 512
                && self.exp.iter().all(|&v| v <= 512)
                && self.exp.windows(2).all(|w| w[0] >= w[1]),
            "attention public tables",
        )?;
        require(self.calibration != [0; 32], "attention calibration binding")?;
        require((1u128 << 36) < P as u128, "attention integer lifting bound")
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    /// Each vector is [token, head, channel], exactly the preceding QKV output.
    pub q: Vec<i64>,
    pub k: Vec<i64>,
    pub v: Vec<i64>,
}
impl Input {
    pub fn validate(&self) -> Result<()> {
        require(
            [&self.q, &self.k, &self.v]
                .iter()
                .all(|v| v.len() == WORDS && v.iter().all(|&x| n8(x))),
            "attention input geometry/range",
        )
    }
    pub fn from_packed(packed: &[i64]) -> Result<Self> {
        require(packed.len() == 4 * WORDS, "QKV boundary extent")?;
        require(
            packed[3 * WORDS..].iter().all(|&x| x == 0),
            "QKV boundary padding",
        )?;
        let x = Self {
            q: packed[..WORDS].to_vec(),
            k: packed[WORDS..2 * WORDS].to_vec(),
            v: packed[2 * WORDS..3 * WORDS].to_vec(),
        };
        x.validate()?;
        Ok(x)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// Wide planes are [head, token, channel], except output is token-major.
    pub q_raw: Vec<i64>,
    pub k_raw: Vec<i64>,
    pub qr: Vec<i64>,
    pub kr: Vec<i64>,
    pub q_rem: Vec<i64>,
    pub k_rem: Vec<i64>,
    pub q_comp: Vec<i64>,
    pub k_comp: Vec<i64>,
    /// Score planes are [head, query token, key token], with FULL support.
    pub score_acc: Vec<i64>,
    pub score: Vec<i64>,
    pub score_rem: Vec<i64>,
    pub score_comp: Vec<i64>,
    /// Row planes are [head, query token].
    pub maximum: Vec<i64>,
    pub selector: Vec<i64>,
    pub delta: Vec<i64>,
    pub exponential: Vec<i64>,
    pub total: Vec<i64>,
    pub probability: Vec<i64>,
    pub rho: Vec<i64>,
    pub sigma: Vec<i64>,
    pub pv_acc: Vec<i64>,
    pub output: Vec<i64>,
    pub output_rem: Vec<i64>,
    pub output_comp: Vec<i64>,
}
impl Witness {
    pub fn zero() -> Self {
        Self {
            q_raw: vec![0; WORDS],
            k_raw: vec![0; WORDS],
            qr: vec![0; WORDS],
            kr: vec![0; WORDS],
            q_rem: vec![0; WORDS],
            k_rem: vec![0; WORDS],
            q_comp: vec![0; WORDS],
            k_comp: vec![0; WORDS],
            score_acc: vec![0; SCORES],
            score: vec![0; SCORES],
            score_rem: vec![0; SCORES],
            score_comp: vec![0; SCORES],
            maximum: vec![0; ROWS],
            selector: vec![0; SCORES],
            delta: vec![0; SCORES],
            exponential: vec![0; SCORES],
            total: vec![0; ROWS],
            probability: vec![0; SCORES],
            rho: vec![0; SCORES],
            sigma: vec![0; SCORES],
            pv_acc: vec![0; WORDS],
            output: vec![0; WORDS],
            output_rem: vec![0; WORDS],
            output_comp: vec![0; WORDS],
        }
    }
    pub fn planes(&self) -> [&Vec<i64>; 24] {
        [
            &self.q_raw,
            &self.k_raw,
            &self.qr,
            &self.kr,
            &self.q_rem,
            &self.k_rem,
            &self.q_comp,
            &self.k_comp,
            &self.score_acc,
            &self.score,
            &self.score_rem,
            &self.score_comp,
            &self.maximum,
            &self.selector,
            &self.delta,
            &self.exponential,
            &self.total,
            &self.probability,
            &self.rho,
            &self.sigma,
            &self.pv_acc,
            &self.output,
            &self.output_rem,
            &self.output_comp,
        ]
    }
    pub fn plane_mut(&mut self, p: usize) -> &mut Vec<i64> {
        match p {
            0 => &mut self.q_raw,
            1 => &mut self.k_raw,
            2 => &mut self.qr,
            3 => &mut self.kr,
            4 => &mut self.q_rem,
            5 => &mut self.k_rem,
            6 => &mut self.q_comp,
            7 => &mut self.k_comp,
            8 => &mut self.score_acc,
            9 => &mut self.score,
            10 => &mut self.score_rem,
            11 => &mut self.score_comp,
            12 => &mut self.maximum,
            13 => &mut self.selector,
            14 => &mut self.delta,
            15 => &mut self.exponential,
            16 => &mut self.total,
            17 => &mut self.probability,
            18 => &mut self.rho,
            19 => &mut self.sigma,
            20 => &mut self.pv_acc,
            21 => &mut self.output,
            22 => &mut self.output_rem,
            23 => &mut self.output_comp,
            _ => panic!("unknown attention plane"),
        }
    }
    pub fn validate_geometry(&self) -> Result<()> {
        let lengths = [
            WORDS, WORDS, WORDS, WORDS, WORDS, WORDS, WORDS, WORDS, SCORES, SCORES, SCORES, SCORES,
            ROWS, SCORES, SCORES, SCORES, ROWS, SCORES, SCORES, SCORES, WORDS, WORDS, WORDS, WORDS,
        ];
        require(
            self.planes().iter().zip(lengths).all(|(v, n)| v.len() == n),
            "attention witness geometry",
        )
    }
}
pub const PLANE_NAMES: [&str; 24] = [
    "q_raw",
    "k_raw",
    "qr",
    "kr",
    "q_rem",
    "k_rem",
    "q_comp",
    "k_comp",
    "score_acc",
    "score",
    "score_rem",
    "score_comp",
    "maximum",
    "selector",
    "delta",
    "exponential",
    "total",
    "probability",
    "rho",
    "sigma",
    "pv_acc",
    "output",
    "output_rem",
    "output_comp",
];

/// Nonconstant public tables stay separate multilinear inputs in the stage.
pub fn rotation_relations(a: Fp2, b: Fp2, c: Fp2, s: Fp2, lo: Fp2, hi: Fp2) -> [Fp2; 2] {
    [
        c.mul(a).sub(s.mul(b)).sub(lo),
        s.mul(a).add(c.mul(b)).sub(hi),
    ]
}
pub fn requant_relation(acc: Fp2, q: Fp2, rem: Fp2, den: Fp2, half: Fp2) -> Fp2 {
    acc.add(half).sub(q.mul(den)).sub(rem)
}
pub fn complement_relation(rem: Fp2, comp: Fp2, den: Fp2) -> Fp2 {
    rem.add(comp).add(Fp2::ONE).sub(den)
}
pub fn maximum_relations(m: Fp2, score: Fp2, delta: Fp2, selected: Fp2) -> [Fp2; 3] {
    [
        m.sub(score).sub(delta),
        selected.mul(selected.sub(Fp2::ONE)),
        selected.mul(delta),
    ]
}
pub fn division_relations(
    e: Fp2,
    p: Fp2,
    total: Fp2,
    rho: Fp2,
    sigma: Fp2,
    scale: Fp2,
) -> [Fp2; 2] {
    [
        e.mul(scale).sub(p.mul(total)).sub(rho),
        rho.add(sigma).add(Fp2::ONE).sub(total),
    ]
}
fn requant(acc: i64, shift: u32) -> (i64, i64, i64) {
    let den = 1i64 << shift;
    let z = acc + den / 2;
    let rem = z.rem_euclid(den);
    (z.div_euclid(den), rem, den - 1 - rem)
}
pub fn forward(m: &Model, x: &Input) -> Result<Witness> {
    m.validate()?;
    x.validate()?;
    let mut w = Witness::zero();
    for h in 0..HEADS {
        for t in 0..TOKENS {
            for c in 0..HEAD_DIM / 2 {
                let tab = t * (HEAD_DIM / 2) + c;
                let co = i64::from(m.cos[tab]);
                let si = i64::from(m.sin[tab]);
                let a = token_index(t, h, c);
                let b = token_index(t, h, c + HEAD_DIM / 2);
                let lo = head_index(h, t, c);
                let hi = head_index(h, t, c + HEAD_DIM / 2);
                w.q_raw[lo] = co * x.q[a] - si * x.q[b];
                w.q_raw[hi] = si * x.q[a] + co * x.q[b];
                w.k_raw[lo] = co * x.k[a] - si * x.k[b];
                w.k_raw[hi] = si * x.k[a] + co * x.k[b];
                for z in [lo, hi] {
                    (w.qr[z], w.q_rem[z], w.q_comp[z]) = requant(w.q_raw[z], m.rope_shift);
                    (w.kr[z], w.k_rem[z], w.k_comp[z]) = requant(w.k_raw[z], m.rope_shift);
                    require(n8(w.qr[z]) && n8(w.kr[z]), "rotated value range")?;
                }
            }
        }
    }
    for h in 0..HEADS {
        for t in 0..TOKENS {
            let row = h * TOKENS + t;
            let first = row * TOKENS;
            let mut best = i64::MIN;
            let mut arg = 0;
            for j in 0..TOKENS {
                let z = first + j;
                let qt = head_index(h, t, 0);
                let kj = head_index(h, j, 0);
                let dot = (0..HEAD_DIM).map(|c| w.qr[qt + c] * w.kr[kj + c]).sum();
                w.score_acc[z] = dot;
                (w.score[z], w.score_rem[z], w.score_comp[z]) = requant(dot, m.score_shift);
                require(n8(w.score[z]), "attention score range")?;
                if w.score[z] > best {
                    best = w.score[z];
                    arg = j;
                }
            }
            w.maximum[row] = best;
            w.selector[first + arg] = 1;
            let mut total = 0;
            for j in 0..TOKENS {
                let z = first + j;
                w.delta[z] = best - w.score[z];
                w.exponential[z] = i64::from(m.exp[w.delta[z] as usize]);
                total += w.exponential[z];
            }
            require(
                (512..=TOKENS as i64 * 512).contains(&total),
                "attention denominator range",
            )?;
            w.total[row] = total;
            for j in 0..TOKENS {
                let z = first + j;
                let num = w.exponential[z] << m.fractional_probability;
                w.probability[z] = num / total;
                w.rho[z] = num % total;
                w.sigma[z] = total - 1 - w.rho[z];
            }
            for c in 0..HEAD_DIM {
                let z = head_index(h, t, c);
                let o = token_index(t, h, c);
                let dot = (0..TOKENS)
                    .map(|j| w.probability[first + j] * x.v[token_index(j, h, c)])
                    .sum();
                w.pv_acc[z] = dot;
                (w.output[o], w.output_rem[z], w.output_comp[z]) = requant(dot, m.output_shift);
                require(n8(w.output[o]), "attention output range")?;
            }
        }
    }
    Ok(w)
}

/// Full oracle: checks ranges, public table membership and reductions explicitly.
/// A succinct verifier must NEVER call this using an unauthenticated witness.
pub fn check(m: &Model, x: &Input, w: &Witness) -> Result<()> {
    m.validate()?;
    x.validate()?;
    w.validate_geometry()?;
    for (&q, &k) in w.qr.iter().zip(&w.kr) {
        require(n8(q) && n8(k), "rotated value range")?;
    }
    for &s in &w.score {
        require(n8(s), "attention score range")?;
    }
    for &p in &w.probability {
        require((0..=4096).contains(&p), "probability range")?;
    }
    for h in 0..HEADS {
        for t in 0..TOKENS {
            for c in 0..HEAD_DIM / 2 {
                let tab = t * (HEAD_DIM / 2) + c;
                let co = f(i64::from(m.cos[tab]));
                let si = f(i64::from(m.sin[tab]));
                let a = token_index(t, h, c);
                let b = token_index(t, h, c + HEAD_DIM / 2);
                let lo = head_index(h, t, c);
                let hi = head_index(h, t, c + HEAD_DIM / 2);
                for (input, raw, rot, rem, comp) in [
                    (&x.q, &w.q_raw, &w.qr, &w.q_rem, &w.q_comp),
                    (&x.k, &w.k_raw, &w.kr, &w.k_rem, &w.k_comp),
                ] {
                    require(
                        [raw[lo], raw[hi]]
                            .iter()
                            .all(|&x| (-32768..=32768).contains(&x)),
                        "rotation accumulator range",
                    )?;
                    for rel in
                        rotation_relations(f(input[a]), f(input[b]), co, si, f(raw[lo]), f(raw[hi]))
                    {
                        zero(rel, "axial rotation relation")?;
                    }
                    for z in [lo, hi] {
                        require(
                            (0..128).contains(&rem[z]) && (0..128).contains(&comp[z]),
                            "rotation remainder range",
                        )?;
                        zero(
                            requant_relation(f(raw[z]), f(rot[z]), f(rem[z]), f(128), f(64)),
                            "rotation quotient",
                        )?;
                        zero(
                            complement_relation(f(rem[z]), f(comp[z]), f(128)),
                            "rotation complement",
                        )?;
                    }
                }
            }
        }
    }
    for h in 0..HEADS {
        for t in 0..TOKENS {
            let row = h * TOKENS + t;
            let first = row * TOKENS;
            let den = w.total[row];
            require(
                n8(w.maximum[row]) && (512..=131072).contains(&den),
                "row range",
            )?;
            let mut selected = Fp2::ZERO;
            let mut total = Fp2::ZERO;
            for j in 0..TOKENS {
                let z = first + j;
                let qt = head_index(h, t, 0);
                let kj = head_index(h, j, 0);
                let bound = HEAD_DIM as i64 * 127 * 127;
                require(
                    (-bound..=bound).contains(&w.score_acc[z]),
                    "score accumulator range",
                )?;
                let dot = (0..HEAD_DIM)
                    .map(|c| w.qr[qt + c] * w.kr[kj + c])
                    .sum::<i64>();
                zero(f(dot).sub(f(w.score_acc[z])), "score product")?;
                let sd = 1i64 << m.score_shift;
                require(
                    (0..sd).contains(&w.score_rem[z]) && (0..sd).contains(&w.score_comp[z]),
                    "score remainder range",
                )?;
                zero(
                    requant_relation(
                        f(w.score_acc[z]),
                        f(w.score[z]),
                        f(w.score_rem[z]),
                        f(sd),
                        f(sd / 2),
                    ),
                    "score quotient",
                )?;
                zero(
                    complement_relation(f(w.score_rem[z]), f(w.score_comp[z]), f(sd)),
                    "score complement",
                )?;
                require(
                    (0..=254).contains(&w.delta[z]) && (0..=1).contains(&w.selector[z]),
                    "maximum range",
                )?;
                for rel in maximum_relations(
                    f(w.maximum[row]),
                    f(w.score[z]),
                    f(w.delta[z]),
                    f(w.selector[z]),
                ) {
                    zero(rel, "maximum relation")?;
                }
                selected = selected.add(f(w.selector[z]));
                require(
                    w.exponential[z] == i64::from(m.exp[w.delta[z] as usize]),
                    "exponential table relation",
                )?;
                total = total.add(f(w.exponential[z]));
                require(u24(w.rho[z]) && u24(w.sigma[z]), "division remainder range")?;
                for rel in division_relations(
                    f(w.exponential[z]),
                    f(w.probability[z]),
                    f(den),
                    f(w.rho[z]),
                    f(w.sigma[z]),
                    f(4096),
                ) {
                    zero(rel, "probability division")?;
                }
            }
            zero(selected.sub(Fp2::ONE), "maximum selector row sum")?;
            zero(total.sub(f(den)), "denominator reduction")?;
            for c in 0..HEAD_DIM {
                let z = head_index(h, t, c);
                let o = token_index(t, h, c);
                let od = 1i64 << m.output_shift;
                let bound = TOKENS as i64 * 4096 * 127;
                require(
                    (-bound..=bound).contains(&w.pv_acc[z]),
                    "output accumulator range",
                )?;
                require(
                    n8(w.output[o])
                        && (0..od).contains(&w.output_rem[z])
                        && (0..od).contains(&w.output_comp[z]),
                    "output range",
                )?;
                let dot = (0..TOKENS)
                    .map(|j| w.probability[first + j] * x.v[token_index(j, h, c)])
                    .sum::<i64>();
                zero(f(dot).sub(f(w.pv_acc[z])), "probability/value product")?;
                zero(
                    requant_relation(
                        f(w.pv_acc[z]),
                        f(w.output[o]),
                        f(w.output_rem[z]),
                        f(od),
                        f(od / 2),
                    ),
                    "output quotient",
                )?;
                zero(
                    complement_relation(f(w.output_rem[z]), f(w.output_comp[z]), f(od)),
                    "output complement",
                )?;
            }
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    fn model() -> Model {
        Model {
            cos: vec![128; PAIRS],
            sin: vec![0; PAIRS],
            exp: vec![512; 256],
            rope_shift: 7,
            score_shift: 8,
            output_shift: 12,
            fractional_rope: 7,
            fractional_exp: 9,
            fractional_probability: 12,
            calibration: [1; 32],
        }
    }
    fn input() -> Input {
        Input {
            q: vec![0; WORDS],
            k: vec![0; WORDS],
            v: vec![0; WORDS],
        }
    }
    #[test]
    fn full_support_sees_future_patch() {
        let m = model();
        let mut x = input();
        x.v[token_index(255, 0, 0)] = 127;
        let w = forward(&m, &x).unwrap();
        assert!(w.probability.iter().all(|&p| p == 16));
        assert_eq!(w.pv_acc[head_index(0, 0, 0)], 16 * 127);
        assert_eq!(w.rho[0], 0);
        assert_eq!(w.sigma[0], 131071);
        check(&m, &x, &w).unwrap();
    }
    #[test]
    fn maximum_ties_may_select_any_equal_key() {
        let m = model();
        let x = input();
        let mut w = forward(&m, &x).unwrap();
        w.selector[0] = 0;
        w.selector[255] = 1;
        check(&m, &x, &w).unwrap();
        w.selector[1] = 1;
        assert_eq!(check(&m, &x, &w), Err("maximum selector row sum"));
    }
    #[test]
    fn maximum_cannot_be_shifted_above_all_keys() {
        let m = model();
        let x = input();
        let mut w = forward(&m, &x).unwrap();
        w.maximum[0] = 1;
        for z in 0..TOKENS {
            w.delta[z] = 1;
        }
        assert_eq!(check(&m, &x, &w), Err("maximum relation"));
    }
    #[test]
    fn half_up_rounding_and_zero_shift() {
        assert_eq!(requant(-3, 1), (-1, 0, 1));
        assert_eq!(requant(-3, 0), (-3, 0, 0));
        let den = f(2);
        assert_eq!(requant_relation(f(-3), f(-1), f(0), den, f(1)), Fp2::ZERO);
    }
    #[test]
    fn rotation_uses_two_halves_and_public_row_table() {
        let mut m = model();
        let mut x = input();
        let t = 17;
        let h = 9;
        let c = 7;
        m.cos[t * 32 + c] = 0;
        m.sin[t * 32 + c] = 128;
        x.q[token_index(t, h, c)] = 3;
        x.q[token_index(t, h, c + 32)] = -5;
        let w = forward(&m, &x).unwrap();
        assert_eq!(w.qr[head_index(h, t, c)], 5);
        assert_eq!(w.qr[head_index(h, t, c + 32)], 3);
        assert_eq!(w.qr[head_index(h, 1, c)], 0);
        check(&m, &x, &w).unwrap();
    }
    #[test]
    fn exact_probability_endpoint_and_negative_output() {
        let mut m = model();
        m.exp[1..].fill(0);
        m.score_shift = 0;
        let mut x = input();
        for t in 0..TOKENS {
            x.q[token_index(t, 0, 0)] = 1;
        }
        x.k[token_index(0, 0, 0)] = 1;
        x.v[token_index(0, 0, 0)] = -127;
        let w = forward(&m, &x).unwrap();
        assert_eq!(w.probability[0], 4096);
        assert_eq!(w.probability[1], 0);
        assert_eq!(w.total[0], 512);
        assert_eq!(w.sigma[0], 511);
        assert_eq!(w.output[token_index(255, 0, 0)], -127);
        check(&m, &x, &w).unwrap();
    }
    #[test]
    fn input_padding_and_numeric_class_refuse() {
        let mut packed = vec![0; 4 * WORDS];
        packed[3 * WORDS] = 1;
        assert_eq!(Input::from_packed(&packed), Err("QKV boundary padding"));
        packed[3 * WORDS] = 0;
        packed[WORDS - 1] = -128;
        assert_eq!(
            Input::from_packed(&packed),
            Err("attention input geometry/range")
        );
        let mut m = model();
        m.fractional_probability = 16;
        assert!(m.validate().is_err());
        m = model();
        m.exp[0] = 511;
        assert!(m.validate().is_err());
        m = model();
        m.sin[PAIRS - 1] = 129;
        assert!(m.validate().is_err());
    }
}
