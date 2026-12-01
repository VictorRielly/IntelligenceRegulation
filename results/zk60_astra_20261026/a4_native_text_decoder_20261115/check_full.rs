#![allow(dead_code)]
mod controls;
mod decoder;
mod field;
mod relations;
use std::io::{Read, Write};
type Result<T> = std::result::Result<T, String>;
struct Reader<R: Read>(R);
impl<R: Read> Reader<R> {
    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut b = [0; N];
        self.0.read_exact(&mut b).map_err(|e| e.to_string())?;
        Ok(b)
    }
    fn magic(&mut self, want: &[u8; 8]) -> Result<()> {
        if &self.fixed::<8>()? == want {
            Ok(())
        } else {
            Err("decoder fixture magic".into())
        }
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.fixed()?))
    }
    fn i64(&mut self) -> Result<i64> {
        Ok(i64::from_le_bytes(self.fixed()?))
    }
    fn i8s(&mut self, n: usize) -> Result<Vec<i8>> {
        let mut b = vec![0; n];
        self.0.read_exact(&mut b).map_err(|e| e.to_string())?;
        Ok(b.into_iter().map(|v| v as i8).collect())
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
    fn u32s(&mut self, n: usize) -> Result<Vec<u32>> {
        (0..n).map(|_| self.u32()).collect()
    }
    fn end(&mut self) -> Result<()> {
        if self.0.read(&mut [0u8; 1]).map_err(|e| e.to_string())? == 0 {
            Ok(())
        } else {
            Err("trailing decoder fixture bytes".into())
        }
    }
}
fn open(path: &str) -> Result<Reader<std::io::BufReader<std::fs::File>>> {
    Ok(Reader(std::io::BufReader::new(
        std::fs::File::open(path).map_err(|e| e.to_string())?,
    )))
}
fn model(path: &str) -> Result<decoder::Model> {
    use decoder::*;
    let mut r = open(path)?;
    r.magic(b"ATXMOD01")?;
    let layer = r.u32()? as usize;
    let tokens = r.u32()? as usize;
    let tn = r.u32()?;
    let norm_window = r.u32()?;
    let rope_shift = r.u32()?;
    let score_shift = r.u32()?;
    let pv_shift = r.u32()?;
    let activation_denominator_bits = r.u32()?;
    let product_shift = r.u32()?;
    let groups = r.u32()? as usize;
    if layer >= 26 || !(1..=256).contains(&tokens) || !(1..=32).contains(&groups) {
        return Err("decoder model extent".into());
    }
    let unit_bits = r.u64()?;
    let eps = r.i64()?;
    let cn = [r.i64()?, r.i64()?];
    let calibration = r.fixed::<32>()?;
    let gamma = [r.i8s(D)?, r.i8s(D)?];
    let mut matrices = vec![];
    for (input, output) in [
        (D, QD),
        (D, KD),
        (D, KD),
        (QD, D),
        (D, FF),
        (D, FF),
        (FF, D),
    ] {
        if r.u32()? as usize != input || r.u32()? as usize != output {
            return Err("decoder matrix header".into());
        }
        matrices.push(Matrix {
            input,
            output,
            weights: r.i8s(input * output)?,
            multipliers: r.i64s(output)?,
            shifts: r.u32s(output)?,
        });
    }
    let rope_cos = r.i16s(tokens * 64)?;
    let rope_sin = r.i16s(tokens * 64)?;
    let exp = r.u16s(256)?;
    let group_ids = r.u32s(FF)?.into_iter().map(|v| v as usize).collect();
    let activation_shifts = r.u32s(FF)?;
    let activation_tables = (0..groups)
        .map(|_| r.i16s(4096))
        .collect::<std::result::Result<Vec<_>, String>>()?;
    r.magic(b"ATXMEND1")?;
    r.end()?;
    let m = Model {
        layer,
        tokens,
        unit_bits,
        calibration,
        cn,
        tn,
        eps,
        norm_window,
        gamma,
        matrices,
        rope_cos,
        rope_sin,
        rope_shift,
        score_shift,
        pv_shift,
        exp,
        group_ids,
        activation_tables,
        activation_shifts,
        activation_denominator_bits,
        product_shift,
    };
    m.validate().map_err(str::to_string)?;
    Ok(m)
}
fn input(path: &str, m: &decoder::Model) -> Result<Vec<i64>> {
    let mut r = open(path)?;
    r.magic(b"ATXINP01")?;
    if r.u32()? as usize != m.tokens || r.u32()? as usize != decoder::D {
        return Err("decoder input header".into());
    }
    let x = r.i64s(m.tokens * decoder::D)?;
    r.end()?;
    Ok(x)
}
fn compare(path: &str, w: &decoder::Witness) -> Result<usize> {
    let mut r = open(path)?;
    r.magic(b"ATXREF01")?;
    let planes = w.planes();
    if r.u32()? as usize != planes.len() || planes.len() != 72 {
        return Err("decoder reference plane count".into());
    }
    let mut count = 0;
    let mut bytes = vec![0u8; 65536];
    for (name, values) in planes {
        let n = u16::from_le_bytes(r.fixed()?) as usize;
        if n > 64 {
            return Err("decoder plane name extent".into());
        }
        let mut text = vec![0; n];
        r.0.read_exact(&mut text).map_err(|e| e.to_string())?;
        if text != name.as_bytes() || r.u64()? as usize != values.len() {
            return Err(format!("decoder reference geometry {name}"));
        }
        for (part, actual) in values.chunks(8192).enumerate() {
            r.0.read_exact(&mut bytes[..actual.len() * 8])
                .map_err(|e| e.to_string())?;
            for (j, &value) in actual.iter().enumerate() {
                let expected = i64::from_le_bytes(bytes[j * 8..j * 8 + 8].try_into().unwrap());
                if expected != value {
                    return Err(format!("decoder reference mismatch {name}[{}]: native={value} reference={expected}",part*8192+j));
                }
            }
        }
        count += values.len();
        println!(
            "TEXT_DECODER_PLANE name={name} words={} matched=true",
            values.len()
        );
    }
    r.magic(b"ATXRFIN1")?;
    r.end()?;
    Ok(count)
}
fn run() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 6 {
        return Err("usage: check CASE MODEL INPUT REFERENCE OUTPUT".into());
    }
    let mut m = model(&args[2])?;
    let x = input(&args[3], &m)?;
    let now = std::time::Instant::now();
    let mut w = decoder::forward(&m, &x).map_err(str::to_string)?;
    let seconds = now.elapsed().as_secs_f64();
    let checker_start = std::time::Instant::now();
    relations::Checker::new(&m)
        .map_err(str::to_string)?
        .check(&x, &w)
        .map_err(str::to_string)?;
    let checker_seconds = checker_start.elapsed().as_secs_f64();
    let controls = args[1] == "black";
    if controls {
        controls::run(&mut m, &x, &mut w).map_err(str::to_string)?;
    }
    let words = compare(&args[4], &w)?;
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&args[5])
        .map_err(|e| e.to_string())?;
    for part in w.output.chunks(8192) {
        let bytes: Vec<u8> = part.iter().flat_map(|v| v.to_le_bytes()).collect();
        file.write_all(&bytes).map_err(|e| e.to_string())?;
    }
    file.flush().map_err(|e| e.to_string())?;
    println!("TEXT_DECODER_RESULT case={} layer={} tokens={} planes=72 matched_words={words} output_words={} forward_seconds={seconds:.6} relation_checker=true controls={controls} checker_seconds={checker_seconds:.6} committed_proof=false",args[1],m.layer,m.tokens,w.output.len());
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
