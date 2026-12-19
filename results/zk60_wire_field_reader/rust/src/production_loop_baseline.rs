// Verbatim production methods for the Rust comparison tests.
impl Reader<'_> {
    fn fp2_vec(&mut self, n: usize) -> Result<Vec<Fp2>, String> {
        (0..n).map(|_| self.fp2()).collect()
    }
    fn column(&mut self, rows: usize, bound: usize, path: usize) -> Result<(usize, Vec<Fp>, [u8; 32], Vec<Digest>), String> {
        let j = u64::from_le_bytes(self.take()?);
        if j >= bound as u64 {
            return Err("private block wire: column index".into());
        }
        let col = (0..rows).map(|_| self.fp()).collect::<Result<Vec<Fp>, String>>()?;
        let salt = self.take::<32>()?;
        let path = (0..path).map(|_| self.take::<32>()).collect::<Result<Vec<Digest>, String>>()?;
        Ok((j as usize, col, salt, path))
    }
}
