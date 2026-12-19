// Proposed loops proved in this harness. The shipped verifier still uses map/collect for these readers.

type Digest = [u8; 32];
type Column = (usize, Vec<Fp>, Digest, Vec<Digest>);

impl Reader<'_> {
    fn proposed_fp2_vec(&mut self, n: usize) -> Result<Vec<Fp2>, String> {
        let mut values = Vec::new();
        let mut i = 0;
        while i < n {
            let value = self.fp2()?;
            values.push(value);
            i += 1;
        }
        Ok(values)
    }

    fn proposed_fp_vec(&mut self, n: usize) -> Result<Vec<Fp>, String> {
        let mut values = Vec::new();
        let mut i = 0;
        while i < n {
            let value = self.fp()?;
            values.push(value);
            i += 1;
        }
        Ok(values)
    }

    fn proposed_digest_vec(&mut self, n: usize) -> Result<Vec<Digest>, String> {
        let mut values = Vec::new();
        let mut i = 0;
        while i < n {
            let value = self.take::<32>()?;
            values.push(value);
            i += 1;
        }
        Ok(values)
    }

    fn proposed_column(&mut self, rows: usize, bound: usize, path: usize) -> Result<Column, String> {
        let j = u64::from_le_bytes(self.take()?);
        if j >= bound as u64 {
            return Err("private block wire: column index".into());
        }
        let col = self.proposed_fp_vec(rows)?;
        let salt = self.take::<32>()?;
        let path = self.proposed_digest_vec(path)?;
        Ok((j as usize, col, salt, path))
    }
}

pub fn read_proposed_fp2_vec(bytes: &[u8], pos: usize, n: usize) -> (Result<Vec<Fp2>, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.proposed_fp2_vec(n);
    (result, reader.pos)
}

pub fn read_proposed_column(
    bytes: &[u8], pos: usize, rows: usize, bound: usize, path: usize,
) -> (Result<Column, String>, usize) {
    let mut reader = Reader { bytes, pos };
    let result = reader.proposed_column(rows, bound, path);
    (result, reader.pos)
}
