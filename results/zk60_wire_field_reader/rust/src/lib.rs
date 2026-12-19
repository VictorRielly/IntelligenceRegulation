// Production Reader bodies at the pin in emit_slice.py.
// The public wrappers expose the cursor for both Rust Result constructors.

pub const P: u64 = 0xFFFF_FFFF_0000_0001;
#[repr(transparent)]
pub struct Fp(pub u64);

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
