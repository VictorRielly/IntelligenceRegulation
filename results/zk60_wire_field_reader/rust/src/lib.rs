// Production Reader bodies at the pin in emit_slice.py.
// The public wrappers expose the cursor for both Rust Result constructors.

pub const P: u64 = 0xFFFF_FFFF_0000_0001;
#[repr(transparent)]
pub struct Fp(pub u64);

pub struct Fp2 {
    pub c0: Fp,
    pub c1: Fp,
}

impl Fp2 {
    #[inline(always)]
    pub fn new(c0: Fp, c1: Fp) -> Fp2 { Fp2 { c0, c1 } }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Reader<'_> {
    fn take<const K: usize>(&mut self) -> Result<[u8; K], String> {
        let end = self.pos.checked_add(K).filter(|e| *e <= self.bytes.len()).ok_or("private block wire: truncated frame")?;
        let out: [u8; K] = self.bytes[self.pos..end].try_into().map_err(|_| "private block wire: truncated frame")?;
        self.pos = end;
        Ok(out)
    }
    fn fp(&mut self) -> Result<Fp, String> {
        let v = u64::from_le_bytes(self.take()?);
        if v >= P {
            return Err("private block wire: noncanonical field word".into());
        }
        Ok(Fp(v))
    }
    fn fp2(&mut self) -> Result<Fp2, String> {
        Ok(Fp2::new(self.fp()?, self.fp()?))
    }
}

pub fn reader_take8(bytes: &[u8], pos: usize) -> (Result<[u8; 8], String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.take::<8>();
    (result, reader.pos)
}

pub fn reader_fp(bytes: &[u8], pos: usize) -> (Result<Fp, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.fp();
    (result, reader.pos)
}

pub fn reader_fp2(bytes: &[u8], pos: usize) -> (Result<Fp2, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.fp2();
    (result, reader.pos)
}

include!("proposed.rs");

#[cfg(test)]
mod tests;
