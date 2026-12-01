//! Streaming numerical comparison of all 24 native encoder layers.
//! No commitments, succinct verifier, privacy or task-quality claim.
#![allow(dead_code)]
mod attention;
mod field;
mod projector;
mod splice;
mod tail;
use std::io::{Read, Write};
const T: usize = 256;
const D: usize = 1024;
const W: usize = T * D;
type Result<T> = std::result::Result<T, String>;
struct Reader<R: Read>(R);
impl<R: Read> Reader<R> {
    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut a = [0; N];
        self.0.read_exact(&mut a).map_err(|e| e.to_string())?;
        Ok(a)
    }
    fn magic(&mut self, want: &[u8; 8]) -> Result<()> {
        if &self.fixed::<8>()? == want {
            Ok(())
        } else {
            Err("stream magic".into())
        }
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }
    fn i32(&mut self) -> Result<i32> {
        Ok(i32::from_le_bytes(self.fixed()?))
    }
    fn i64(&mut self) -> Result<i64> {
        Ok(i64::from_le_bytes(self.fixed()?))
    }
    fn i8s(&mut self, n: usize) -> Result<Vec<i8>> {
        let mut v = vec![0u8; n];
        self.0.read_exact(&mut v).map_err(|e| e.to_string())?;
        Ok(v.into_iter().map(|v| v as i8).collect())
    }
    fn i16s(&mut self, n: usize) -> Result<Vec<i16>> {
        (0..n)
            .map(|_| Ok(i16::from_le_bytes(self.fixed()?)))
            .collect()
    }
    fn u16s(&mut self, n: usize) -> Result<Vec<u16>> {
        (0..n)
            .map(|_| Ok(u16::from_le_bytes(self.fixed()?)))
            .collect()
    }
    fn i64s(&mut self, n: usize) -> Result<Vec<i64>> {
        (0..n).map(|_| self.i64()).collect()
    }
    fn compare(&mut self, actual: &[i64], name: &str) -> Result<()> {
        let mut bytes = vec![0u8; 65536];
        let mut offset = 0;
        while offset < actual.len() {
            let count = (actual.len() - offset).min(bytes.len() / 8);
            self.0
                .read_exact(&mut bytes[..8 * count])
                .map_err(|e| e.to_string())?;
            for j in 0..count {
                let v = i64::from_le_bytes(bytes[8 * j..8 * j + 8].try_into().unwrap());
                if v != actual[offset + j] {
                    return Err(format!(
                        "{name}[{}] native={} reference={v}",
                        offset + j,
                        actual[offset + j]
                    ));
                }
            }
            offset += count;
        }
        Ok(())
    }
}
struct Encoder {
    cn: i64,
    tn: u32,
    eps: i64,
    shift: u32,
    calibration: [u8; 32],
    gamma: Vec<i8>,
    weights: [Vec<i8>; 3],
}
impl Encoder {
    fn read<R: Read>(r: &mut Reader<R>) -> Result<Self> {
        r.magic(b"AENCQK01")?;
        let cn = r.i64()?;
        let tn = r.u32()?;
        let eps = r.i64()?;
        let shift = r.u32()?;
        let calibration = r.fixed()?;
        let gamma = r.i8s(D)?;
        let weights = [r.i8s(D * D)?, r.i8s(D * D)?, r.i8s(D * D)?];
        if !(1..=1 << 20).contains(&cn)
            || tn > 2
            || !(1..1 << 40).contains(&eps)
            || shift > 16
            || calibration == [0; 32]
            || gamma
                .iter()
                .chain(weights.iter().flatten())
                .any(|&v| v == -128)
        {
            return Err("encoder model class".into());
        }
        Ok(Self {
            cn,
            tn,
            eps,
            shift,
            calibration,
            gamma,
            weights,
        })
    }
    fn forward(&self, x: &[i64]) -> Result<(Vec<i64>, attention::Input)> {
        if x.len() != W || x.iter().any(|v| !(-32768..=32767).contains(v)) {
            return Err("encoder input class".into());
        }
        let mut y = vec![0; W];
        for t in 0..T {
            let ss = self.eps + x[t * D..(t + 1) * D].iter().map(|&v| v * v).sum::<i64>();
            let d = (ss as u64).isqrt() as i64;
            let dv = d << self.tn;
            let den = 2 * dv;
            for j in 0..D {
                let k = t * D + j;
                let num = 2 * x[k] * i64::from(self.gamma[j]) * self.cn + dv;
                y[k] = num.div_euclid(den);
                if !(-32767..=32767).contains(&y[k]) {
                    return Err("encoder N16 output overflow".into());
                }
            }
        }
        let mut qkv: [Vec<i64>; 3] = std::array::from_fn(|_| vec![0; W]);
        let den = 1i64 << self.shift;
        for c in 0..3 {
            for j in 0..D {
                let weights = &self.weights[c][j * D..(j + 1) * D];
                for t in 0..T {
                    let dot: i64 = y[t * D..(t + 1) * D]
                        .iter()
                        .zip(weights)
                        .map(|(&v, &w)| v * i64::from(w))
                        .sum();
                    let q = (dot + den / 2).div_euclid(den);
                    if !(-127..=127).contains(&q) {
                        return Err("encoder QKV output overflow".into());
                    }
                    qkv[c][t * D + j] = q;
                }
            }
        }
        let [q, k, v] = qkv;
        Ok((y, attention::Input { q, k, v }))
    }
}
fn attention_model<R: Read>(r: &mut Reader<R>) -> Result<attention::Model> {
    r.magic(b"AATTNM01")?;
    let rope_shift = r.u32()?;
    let score_shift = r.u32()?;
    let output_shift = r.u32()?;
    let fractional_rope = r.u32()?;
    let fractional_exp = r.u32()?;
    let fractional_probability = r.u32()?;
    let calibration = r.fixed()?;
    let m = attention::Model {
        rope_shift,
        score_shift,
        output_shift,
        fractional_rope,
        fractional_exp,
        fractional_probability,
        calibration,
        cos: r.i16s(attention::PAIRS)?,
        sin: r.i16s(attention::PAIRS)?,
        exp: r.u16s(256)?,
    };
    m.validate()?;
    Ok(m)
}
fn tail_model<R: Read>(r: &mut Reader<R>) -> Result<tail::Model> {
    r.magic(b"ATAILM01")?;
    let cn = r.i64()?;
    let tn = r.u32()?;
    let eps = r.i64()?;
    let shifts = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
    let input_scale = r.i32()?;
    let output_scale = r.i32()?;
    let norm_wrho = r.u32()?;
    let calibration = r.fixed()?;
    let m = tail::Model {
        cn,
        tn,
        eps,
        shifts,
        input_scale,
        output_scale,
        norm_wrho,
        calibration,
        gamma: r.i8s(D)?,
        act: r.i16s(256)?,
        wo: r.i8s(D * D)?,
        wg: r.i8s(4096 * D)?,
        wu: r.i8s(4096 * D)?,
        wd: r.i8s(D * 4096)?,
    };
    m.validate()?;
    Ok(m)
}
fn projector_model<R: Read>(r: &mut Reader<R>) -> Result<projector::Model> {
    r.magic(b"APROJM01")?;
    let cn = r.i64()?;
    let tn = r.u32()?;
    let eps = r.i64()?;
    let shifts = [r.u32()?, r.u32()?, r.u32()?];
    let norm_wrho = r.u32()?;
    let input_scale = r.i32()?;
    let output_unit_bits = u64::from_le_bytes(r.fixed()?);
    let calibration = r.fixed()?;
    let m = projector::Model {
        cn,
        tn,
        eps,
        shifts,
        norm_wrho,
        input_scale,
        output_unit_bits,
        calibration,
        gamma: r.i8s(1024)?,
        merger: r.i8s(1024 * 4096)?,
        linear1: r.i8s(3072 * 1024)?,
        linear2: r.i8s(3072 * 3072)?,
        activation: r.i16s(256)?,
    };
    m.validate()?;
    Ok(m)
}
fn splice_model<R: Read>(r: &mut Reader<R>) -> Result<splice::Model> {
    r.magic(b"AIMGM001")?;
    let projector_unit_bits = u64::from_le_bytes(r.fixed()?);
    let decoder_unit_bits = u64::from_le_bytes(r.fixed()?);
    let ratio_num = u64::from_le_bytes(r.fixed()?);
    let ratio_den = u64::from_le_bytes(r.fixed()?);
    let multiplier = r.u32()?;
    let shift = r.u32()?;
    let block = r.u32()?;
    let width = r.u32()?;
    let images = r.u32()?;
    let tokens = r.u32()? as usize;
    if shift != 24
        || block != 1024
        || width != 3072
        || images != 64
        || !(73..=256).contains(&tokens)
    {
        return Err("adapter stream geometry".into());
    }
    let calibration = r.fixed()?;
    let signs = r.i8s(3072)?;
    let ids = (0..tokens).map(|_| r.u32()).collect::<Result<Vec<_>>>()?;
    let public_rows = r.i16s(tokens * 3072)?;
    let m = splice::Model {
        projector_unit_bits,
        decoder_unit_bits,
        ratio_num,
        ratio_den,
        multiplier,
        calibration,
        signs,
        ids,
        public_rows,
    };
    m.validate()?;
    Ok(m)
}
fn run() -> Result<()> {
    let stdin = std::io::stdin();
    let mut r = Reader(std::io::BufReader::new(stdin.lock()));
    r.magic(b"ACHN0001")?;
    let mut x = r.i64s(W)?;
    let mut scale = -11;
    let mut total = 0usize;
    for layer in 0..24 {
        if r.u32()? != layer {
            return Err("layer ordinal".into());
        }
        let e = Encoder::read(&mut r)?;
        let a = attention_model(&mut r)?;
        let m = tail_model(&mut r)?;
        if e.calibration != a.calibration
            || e.calibration != m.calibration
            || m.input_scale != scale
        {
            return Err("layer model binding/unit continuity".into());
        }
        let (y, qkv) = e.forward(&x)?;
        for (name, v) in [("norm_a", &y), ("Q", &qkv.q), ("K", &qkv.k), ("V", &qkv.v)] {
            r.compare(v, name)?;
            total += v.len();
        }
        drop(y);
        let mut aw = attention::forward(&a, &qkv)?;
        for (i, v) in aw.planes().iter().enumerate() {
            r.compare(v, attention::PLANE_NAMES[i])?;
            total += v.len();
        }
        let input = tail::Input {
            x,
            o: std::mem::take(&mut aw.output),
        };
        drop(aw);
        drop(qkv);
        let mut tw = tail::forward(&m, &input)?;
        for i in 0..33 {
            r.compare(&tw.p[i], tail::PLANE_NAMES[i])?;
            total += tw.p[i].len();
        }
        x = std::mem::take(&mut tw.p[tail::OUTPUT]);
        scale = m.output_scale;
        println!("{{\"layer\":{layer},\"matched\":true,\"output_scale\":{scale},\"cumulative_words\":{total}}}");
        std::io::stdout().flush().map_err(|e| e.to_string())?;
    }
    let m = projector_model(&mut r)?;
    if scale != m.input_scale {
        return Err("encoder/projector input scale continuity".into());
    }
    let w = projector::forward(&m, &x)?;
    let mut projector_words = 0;
    for i in 0..21 {
        r.compare(&w.p[i], projector::NAMES[i])?;
        projector_words += w.p[i].len();
    }
    if projector_words != projector::WITNESS_WORDS {
        return Err("projector word count".into());
    }
    let controls = projector::controls(&m, &x, &w)?;
    let adapter = splice_model(&mut r)?;
    if adapter.projector_unit_bits != m.output_unit_bits {
        return Err("projector/adapter exact unit continuity".into());
    }
    let sw = splice::forward(&adapter, &w.p[projector::OUTPUT])?;
    let mut splice_words = 0;
    for i in 0..5 {
        r.compare(&sw.p[i], splice::NAMES[i])?;
        splice_words += sw.p[i].len();
    }
    let splice_controls = splice::controls(&adapter, &w.p[projector::OUTPUT], &sw)?;
    let tokens = adapter.ids.len();
    r.magic(b"ACHNEND1")?;
    let mut rest = [0];
    if r.0.read(&mut rest).map_err(|e| e.to_string())? != 0 {
        return Err("trailing stream data".into());
    }
    if scale != -1 {
        return Err("final scale".into());
    }
    println!("{{\"passed\":true,\"encoder_layers\":24,\"encoder_matched_words\":{total},\"projector_matched_words\":{projector_words},\"mutation_controls\":{controls},\"splice_matched_words\":{splice_words},\"splice_controls\":{splice_controls},\"tokens\":{tokens},\"native_proof\":false}}");
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
