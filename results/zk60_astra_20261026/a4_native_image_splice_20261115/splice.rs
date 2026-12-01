//! Signed Hadamard/Q24 image adapter and canonical full-prompt splice.
//! Deterministic numerical/field oracle, not a commitment or succinct proof.
use crate::field::Fp2;
pub const D: usize = 3072;
pub const H: usize = 1024;
pub const IMAGES: usize = 64;
pub const W: usize = D * IMAGES;
pub const DEN: i64 = 1 << 24;
pub const MAX_H: i64 = H as i64 * 32768;
pub const NAMES: [&str; 5] = [
    "rotation_sum",
    "image_output",
    "remainder",
    "complement",
    "spliced",
];
pub type Result<T> = std::result::Result<T, &'static str>;
fn require(v: bool, e: &'static str) -> Result<()> {
    if v {
        Ok(())
    } else {
        Err(e)
    }
}
fn f(v: i64) -> Fp2 {
    Fp2::from_i64(v)
}
fn zero(v: Fp2, e: &'static str) -> Result<()> {
    require(v == Fp2::ZERO, e)
}
fn i16_ok(v: i64) -> bool {
    (-32768..=32767).contains(&v)
}
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
fn fraction(bits: u64) -> Result<(u128, u128)> {
    let e = ((bits >> 52) & 2047) as i32;
    let mant = bits & ((1u64 << 52) - 1);
    require(
        bits >> 63 == 0 && e != 2047 && (e != 0 || mant != 0),
        "adapter positive finite unit",
    )?;
    let n = if e == 0 {
        mant as u128
    } else {
        ((1u64 << 52) | mant) as u128
    };
    let power = if e == 0 { -1074 } else { e - 1023 - 52 };
    let (n, d) = if power >= 0 {
        let scale = 1u128
            .checked_shl(power as u32)
            .ok_or("adapter unit exponent")?;
        (n.checked_mul(scale).ok_or("adapter unit numerator")?, 1)
    } else {
        (
            n,
            1u128
                .checked_shl((-power) as u32)
                .ok_or("adapter unit denominator")?,
        )
    };
    let g = gcd(n, d);
    Ok((n / g, d / g))
}
pub fn ratio(projector_bits: u64, decoder_bits: u64) -> Result<(u128, u128, u128)> {
    let (mut an, mut ad) = fraction(projector_bits)?;
    let (mut bn, mut bd) = fraction(decoder_bits)?;
    let mut root = 32u128;
    let g = gcd(an, bn);
    an /= g;
    bn /= g;
    let g = gcd(bd, ad);
    bd /= g;
    ad /= g;
    let g = gcd(an, root);
    an /= g;
    root /= g;
    let g = gcd(bd, root);
    bd /= g;
    root /= g;
    let n = an.checked_mul(bd).ok_or("adapter ratio numerator")?;
    let d = ad
        .checked_mul(bn)
        .and_then(|v| v.checked_mul(root))
        .ok_or("adapter ratio denominator")?;
    let g = gcd(n, d);
    let (n, d) = (n / g, d / g);
    let top = n
        .checked_mul(1 << 25)
        .and_then(|v| v.checked_add(d))
        .ok_or("adapter coefficient numerator")?;
    let bottom = d.checked_mul(2).ok_or("adapter coefficient denominator")?;
    Ok((n, d, top / bottom))
}
#[derive(Clone)]
pub struct Model {
    pub projector_unit_bits: u64,
    pub decoder_unit_bits: u64,
    pub ratio_num: u64,
    pub ratio_den: u64,
    pub multiplier: u32,
    pub calibration: [u8; 32],
    pub signs: Vec<i8>,
    pub ids: Vec<u32>,
    pub public_rows: Vec<i16>,
}
pub fn positions(ids: &[u32]) -> Result<Vec<usize>> {
    require(
        (73..=256).contains(&ids.len()) && ids.iter().all(|&v| v < 131072),
        "adapter prompt extent/IDs",
    )?;
    let p: Vec<usize> = ids
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| if v == 10 { Some(i) } else { None })
        .collect();
    require(p.len() == 64, "adapter image position count")?;
    let start = p[0];
    require(start + 72 <= ids.len(), "adapter image layout extent")?;
    for j in 0..72 {
        let expected = if j == 71 {
            13
        } else if j % 9 == 8 {
            12
        } else {
            10
        };
        require(ids[start + j] == expected, "adapter image layout order")?;
    }
    require(
        ids.iter().filter(|&&v| v == 12).count() == 7
            && ids.iter().filter(|&&v| v == 13).count() == 1,
        "adapter break/end counts",
    )?;
    Ok(p)
}
impl Model {
    pub fn validate(&self) -> Result<Vec<usize>> {
        require(
            self.signs.len() == D && self.signs.iter().all(|&v| v == 1 || v == -1),
            "adapter sign table",
        )?;
        let pos = positions(&self.ids)?;
        require(
            self.public_rows.len() == self.ids.len() * D,
            "adapter public row geometry",
        )?;
        require(self.calibration != [0; 32], "adapter calibration binding")?;
        let (n, d, m) = ratio(self.projector_unit_bits, self.decoder_unit_bits)?;
        require(
            n == u128::from(self.ratio_num)
                && d == u128::from(self.ratio_den)
                && (1..1 << 31).contains(&self.multiplier)
                && m == u128::from(self.multiplier),
            "adapter exact ratio/Q24 coefficient",
        )?;
        Ok(pos)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub p: Vec<Vec<i64>>,
}
impl Witness {
    pub fn zero(tokens: usize) -> Self {
        Self {
            p: (0..5)
                .map(|i| vec![0; if i == 4 { tokens * D } else { W }])
                .collect(),
        }
    }
}
fn input(x: &[i64]) -> Result<()> {
    require(
        x.len() == W && x.iter().all(|&v| i16_ok(v)),
        "adapter projector input domain",
    )
}
fn quant(h: i64, m: u32) -> (i64, i64, i64) {
    let a = h * i64::from(m) + DEN / 2;
    let q = a.div_euclid(DEN);
    let r = a.rem_euclid(DEN);
    (q, r, DEN - 1 - r)
}
fn place(m: &Model, pos: &[usize], w: &mut Witness) {
    for (dst, &v) in w.p[4].iter_mut().zip(&m.public_rows) {
        *dst = i64::from(v);
    }
    for (r, &t) in pos.iter().enumerate() {
        for j in 0..D {
            w.p[4][t * D + j] = w.p[1][r * D + j];
        }
    }
}
pub fn forward(m: &Model, x: &[i64]) -> Result<Witness> {
    let pos = m.validate()?;
    input(x)?;
    let mut w = Witness::zero(m.ids.len());
    for z in 0..W {
        w.p[0][z] = x[z] * i64::from(m.signs[z % D]);
    }
    for a in w.p[0].chunks_exact_mut(H) {
        let mut step = 1;
        while step < H {
            for chunk in a.chunks_exact_mut(2 * step) {
                for j in 0..step {
                    let lo = chunk[j];
                    let hi = chunk[step + j];
                    chunk[j] = lo + hi;
                    chunk[step + j] = lo - hi;
                }
            }
            step *= 2;
        }
    }
    for z in 0..W {
        let (q, r, c) = quant(w.p[0][z], m.multiplier);
        require(i16_ok(q), "adapter converted output range")?;
        w.p[1][z] = q;
        w.p[2][z] = r;
        w.p[3][z] = c;
    }
    place(m, &pos, &mut w);
    Ok(w)
}
pub fn check(m: &Model, x: &[i64], w: &Witness) -> Result<()> {
    let pos = m.validate()?;
    input(x)?;
    require(
        w.p.len() == 5 && (0..5).all(|i| w.p[i].len() == if i == 4 { m.ids.len() * D } else { W }),
        "adapter witness geometry",
    )?;
    for z in 0..W {
        let h = w.p[0][z];
        let q = w.p[1][z];
        let r = w.p[2][z];
        let c = w.p[3][z];
        require(
            (-MAX_H..=MAX_H).contains(&h) && i16_ok(q),
            "adapter signed domains",
        )?;
        require(
            (0..DEN).contains(&r) && (0..DEN).contains(&c),
            "adapter remainder/complement ranges",
        )?;
        zero(
            f(h).mul(f(i64::from(m.multiplier)))
                .add(f(DEN / 2))
                .sub(f(q).mul(f(DEN)))
                .sub(f(r)),
            "adapter quotient relation",
        )?;
        zero(
            f(r).add(f(c)).sub(f(DEN - 1)),
            "adapter remainder complement",
        )?;
    }
    let mut image = 0;
    for t in 0..m.ids.len() {
        let is_image = image < 64 && pos[image] == t;
        for j in 0..D {
            let expected = if is_image {
                w.p[1][image * D + j]
            } else {
                i64::from(m.public_rows[t * D + j])
            };
            require(
                w.p[4][t * D + j] == expected,
                "adapter canonical splice/public row",
            )?;
        }
        if is_image {
            image += 1;
        }
    }
    // Independent closed-form H[i,j]=(-1)^popcount(i&j), not the forward butterfly.
    for t in 0..IMAGES {
        for block in 0..3 {
            let base = t * D + block * H;
            for i in 0..H {
                let mut sum = 0i64;
                for j in 0..H {
                    let v = x[base + j] * i64::from(m.signs[block * H + j]);
                    sum += if (i & j).count_ones() & 1 == 0 { v } else { -v };
                }
                zero(
                    f(w.p[0][base + i]).sub(f(sum)),
                    "adapter signed Hadamard definition",
                )?;
            }
        }
    }
    Ok(())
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
    let pos = m.validate()?;
    let mut count = 0;
    for p in 0..5 {
        for z in [0, w.p[p].len() / 2, w.p[p].len() - 1] {
            let mut bad = w.clone();
            bad.p[p][z] += 1;
            require(check(m, x, &bad).is_err(), "accepted altered adapter plane")?;
            count += 1;
        }
    }
    for z in [0, W / 2, W - 1] {
        let mut bad = x.to_vec();
        bad[z] = change(bad[z], 32767);
        require(check(m, &bad, w).is_err(), "accepted altered adapter input")?;
        count += 1;
    }
    let col = (0..D)
        .find(|&j| (0..IMAGES).any(|t| x[t * D + j] != 0))
        .ok_or("no active sign coordinate")?;
    let mut other = m.clone();
    other.signs[col] *= -1;
    require(check(&other, x, w).is_err(), "accepted wrong sign model")?;
    count += 1;
    let forged = forward(&other, x)?;
    require(
        check(m, x, &forged).is_err(),
        "accepted coherent wrong sign witness",
    )?;
    count += 1;
    let mut forged = w.clone();
    for z in 0..W {
        let (q, r, c) = quant(w.p[0][z], m.multiplier - 1);
        for (p, v) in [(1, q), (2, r), (3, c)] {
            forged.p[p][z] = v;
        }
    }
    place(m, &pos, &mut forged);
    require(
        check(m, x, &forged).is_err(),
        "accepted coherent wrong coefficient witness",
    )?;
    count += 1;
    let mut forged = w.clone();
    forged.p[1][0] += 1;
    forged.p[2][0] -= DEN;
    forged.p[3][0] += DEN;
    place(m, &pos, &mut forged);
    require(
        check(m, x, &forged).is_err(),
        "accepted compensated out-of-range remainder",
    )?;
    count += 1;
    let mut forged = w.clone();
    let sign = if w.p[0][0] <= 0 { 1 } else { -1 };
    forged.p[0][0] += sign * DEN;
    forged.p[1][0] += sign * i64::from(m.multiplier);
    place(m, &pos, &mut forged);
    require(
        check(m, x, &forged).is_err(),
        "accepted compensated false rotation",
    )?;
    count += 1;
    let public = (0..m.ids.len())
        .find(|i| !pos.contains(i))
        .ok_or("no public row")?;
    let mut other = m.clone();
    other.public_rows[public * D] = change(i64::from(other.public_rows[public * D]), 32767) as i16;
    require(check(&other, x, w).is_err(), "accepted foreign public row")?;
    count += 1;
    for which in 0..5 {
        let mut other = m.clone();
        match which {
            0 => other.ratio_num += 1,
            1 => other.multiplier += 1,
            2 => other.decoder_unit_bits += 1,
            3 => other.calibration = [0; 32],
            _ => other.signs[0] = 0,
        };
        require(
            check(&other, x, w).is_err(),
            "accepted invalid adapter metadata",
        )?;
        count += 1;
    }
    let start = pos[0];
    for which in 0..6 {
        let mut other = m.clone();
        match which {
            0 => other.ids[pos[63]] = 0,
            1 => other.ids[public] = 10,
            2 => other.ids.swap(start, start + 8),
            3 => other.ids[public] = 12,
            4 => other.ids[start + 71] = 0,
            _ => other.ids[public] = 13,
        };
        require(
            check(&other, x, w).is_err(),
            "accepted invalid image marker layout",
        )?;
        count += 1;
    }
    let b = (1..W)
        .find(|&z| w.p[1][z] != w.p[1][0])
        .ok_or("no distinct converted coordinates")?;
    let mut forged = w.clone();
    forged.p[4].swap(pos[0] * D, pos[b / D] * D + b % D);
    require(
        check(m, x, &forged).is_err(),
        "accepted reordered splice coordinates",
    )?;
    count += 1;
    let b = (1..W)
        .find(|&z| w.p[0][z] != w.p[0][0])
        .ok_or("no distinct rotation coordinates")?;
    let mut forged = w.clone();
    for p in 0..4 {
        forged.p[p].swap(0, b);
    }
    place(m, &pos, &mut forged);
    require(
        check(m, x, &forged).is_err(),
        "accepted coherent reordered image coordinates",
    )?;
    count += 1;
    for which in 0..3 {
        let mut other = m.clone();
        match which {
            0 => {
                other.signs.pop();
            }
            1 => {
                other.public_rows.pop();
            }
            _ => {
                other.ids.resize(257, 1);
                other.public_rows.resize(257 * D, 0);
            }
        }
        require(
            check(&other, x, w).is_err(),
            "accepted adapter geometry change",
        )?;
        count += 1;
    }
    let mut bad = x.to_vec();
    bad[0] = -32769;
    require(
        check(m, &bad, w).is_err(),
        "accepted adapter input outside I16",
    )?;
    count += 1;
    require(count == 41, "adapter control count")?;
    Ok(count)
}
#[cfg(test)]
mod tests {
    use super::*;
    fn model() -> Model {
        let mut ids = vec![1; 149];
        for j in 0..72 {
            ids[70 + j] = if j == 71 {
                13
            } else if j % 9 == 8 {
                12
            } else {
                10
            };
        }
        Model {
            projector_unit_bits: 1f64.to_bits(),
            decoder_unit_bits: 1f64.to_bits(),
            ratio_num: 1,
            ratio_den: 32,
            multiplier: 1 << 19,
            calibration: [1; 32],
            signs: vec![1; D],
            ids,
            public_rows: vec![7; 149 * D],
        }
    }
    #[test]
    fn exact_real_metadata_coefficient() {
        assert_eq!(
            ratio(
                9.789336234713772e-05f64.to_bits(),
                0.0035486477726047977f64.to_bits()
            )
            .unwrap(),
            (3611627603465129, 4189503825214729728, 14463)
        );
    }
    #[test]
    fn full_prompt_and_context_bound() {
        let m = model();
        let p = m.validate().unwrap();
        assert_eq!((p.len(), p[0], p[63]), (64, 70, 140));
        let mut bad = m.clone();
        bad.ids.resize(257, 1);
        bad.public_rows.resize(257 * D, 7);
        assert!(bad.validate().is_err());
        assert!(positions(&[1; 72]).is_err());
    }
    #[test]
    fn metadata_nonfinite_and_bad_ratio_refuse() {
        assert!(fraction(f64::NAN.to_bits()).is_err());
        assert!(fraction((-1f64).to_bits()).is_err());
        assert!(fraction(0).is_err());
        let mut m = model();
        m.ratio_den += 1;
        assert!(m.validate().is_err());
    }
    #[test]
    fn negative_half_up_and_remainders() {
        assert_eq!(quant(-1, 1 << 23), (0, 0, DEN - 1));
        assert_eq!(quant(-3, 1 << 23), (-1, 0, DEN - 1));
        assert_eq!(quant(-1, 1), (0, DEN / 2 - 1, DEN / 2));
    }
    #[test]
    fn negative_i16_endpoint_and_hadamard_order() {
        let mut m = model();
        m.signs[1] = -1;
        let mut x = vec![0; W];
        x[1] = -32768;
        let w = forward(&m, &x).unwrap();
        for j in 0..H {
            assert_eq!(w.p[0][j], if j & 1 == 0 { 32768 } else { -32768 });
            assert_eq!(w.p[1][j], if j & 1 == 0 { 1024 } else { -1024 });
        }
        assert_eq!(&w.p[4][..D], &vec![7; D]);
        check(&m, &x, &w).unwrap();
    }
    #[test]
    fn compensation_cannot_escape_remainder_range() {
        let m = model();
        let x = vec![0; W];
        let mut w = forward(&m, &x).unwrap();
        w.p[1][0] += 1;
        w.p[2][0] -= DEN;
        w.p[3][0] += DEN;
        assert!(check(&m, &x, &w).is_err());
    }
    #[test]
    fn malformed_markers_and_signs_refuse() {
        let mut m = model();
        m.ids.swap(70, 78);
        assert!(m.validate().is_err());
        let mut m = model();
        m.signs[0] = 0;
        assert!(m.validate().is_err());
    }
}
