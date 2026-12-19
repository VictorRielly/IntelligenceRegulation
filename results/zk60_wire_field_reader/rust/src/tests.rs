use super::*;

include!("production_loop_baseline.rs");

fn fp2_values(xs: Vec<Fp2>) -> Vec<(u64, u64)> {
    xs.into_iter().map(|x| (x.c0.0, x.c1.0)).collect()
}

type ObservedColumn = (usize, Vec<u64>, Digest, Vec<Digest>);

fn column_values((j, words, salt, path): Column) -> ObservedColumn {
    (j, words.into_iter().map(|x| x.0).collect(), salt, path)
}

fn compare_fp2(bytes: &[u8], pos: usize, n: usize) {
    let mut production = Reader { bytes, pos };
    let expected = (production.fp2_vec(n).map(fp2_values), production.pos);
    let (actual, next) = read_proposed_fp2_vec(bytes, pos, n);
    assert_eq!((actual.map(fp2_values), next), expected, "fp2_vec: len={}, pos={pos}, n={n}", bytes.len());
}

fn compare_column(bytes: &[u8], pos: usize, rows: usize, bound: usize, path: usize) {
    let mut production = Reader { bytes, pos };
    let expected = (production.column(rows, bound, path).map(column_values), production.pos);
    let (actual, next) = read_proposed_column(bytes, pos, rows, bound, path);
    assert_eq!((actual.map(column_values), next), expected,
        "column: len={}, pos={pos}, rows={rows}, bound={bound}, path={path}", bytes.len());
}

fn sample_words(n: usize, seed: u64) -> impl Iterator<Item = u64> {
    let mut current = seed;
    (0..n).map(move |i| {
        current = current.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        match i % 5 {
            0 => 0,
            1 => P - 1,
            _ => current % P,
        }
    })
}

#[test]
fn proposed_fp2_vec_matches_production_outputs_errors_and_cursor() {
    for n in 0..=16 {
        for pos in [0, 1, 7] {
            let mut bytes = vec![0xF3; pos];
            for word in sample_words(2 * n, n as u64) {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            bytes.extend_from_slice(&[9; 11]);
            for cut in 0..=bytes.len() {
                compare_fp2(&bytes[..cut], pos, n);
            }
            for index in 0..2 * n {
                for bad in [P, u64::MAX] {
                    let mut changed = bytes.clone();
                    let start = pos + index * 8;
                    changed[start..start + 8].copy_from_slice(&bad.to_le_bytes());
                    compare_fp2(&changed, pos, n);
                }
            }
        }
    }
    compare_fp2(&[], usize::MAX, 0);
    compare_fp2(&[], usize::MAX, 1);
}

#[test]
fn proposed_column_matches_production_outputs_errors_and_cursor() {
    for rows in [0, 1, 3, 9, 17] {
        for path_len in [0, 1, 4, 8] {
            for pos in [0, 1, 9] {
                let mut bytes = vec![0xC3; pos];
                bytes.extend_from_slice(&2u64.to_le_bytes());
                for word in sample_words(rows, path_len as u64) {
                    bytes.extend_from_slice(&word.to_le_bytes());
                }
                for j in 0..32 * (1 + path_len) {
                    bytes.push((j % 253) as u8);
                }
                bytes.extend_from_slice(&[99; 8]);
                for cut in 0..=bytes.len() {
                    compare_column(&bytes[..cut], pos, rows, 3, path_len);
                }
                for bound in [0, 1, 2, 3, usize::MAX] {
                    compare_column(&bytes, pos, rows, bound, path_len);
                }
                for row in 0..rows {
                    for bad in [P, u64::MAX] {
                        let mut changed = bytes.clone();
                        let start = pos + 8 + row * 8;
                        changed[start..start + 8].copy_from_slice(&bad.to_le_bytes());
                        compare_column(&changed, pos, rows, 3, path_len);
                    }
                }
                let mut invalid = bytes.clone();
                invalid[pos..pos + 8].copy_from_slice(&u64::MAX.to_le_bytes());
                compare_column(&invalid, pos, rows, usize::MAX, path_len);
            }
        }
    }
    compare_column(&[], usize::MAX, 1, 1, 1);
}
