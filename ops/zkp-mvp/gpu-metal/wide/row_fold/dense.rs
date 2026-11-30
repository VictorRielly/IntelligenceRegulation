//! CPU Message adapter using the tagged dense fold, including the first row materialization.

use super::{shrink, Batch, Fp, Fp2};

#[derive(Clone, Copy)]
pub(super) struct BaseRows<'a> {
    a: &'a [Fp],
    h: &'a [Fp],
    a_rows: usize,
    rows: usize,
    width: usize,
}

impl<'a> BaseRows<'a> {
    pub(super) fn new(a: &'a [Fp], h: &'a [Fp], a_rows: usize, rows: usize, width: usize) -> Self {
        debug_assert_eq!(a.len(), a_rows * width);
        debug_assert_eq!(h.len(), (rows - a_rows) * width);
        Self { a, h, a_rows, rows, width }
    }

    fn word(self, row: usize, col: usize) -> Fp2 {
        let v = if row < self.a_rows {
            self.a.get(row * self.width + col)
        } else {
            self.h.get((row - self.a_rows) * self.width + col)
        };
        Fp2::from_base(v.copied().unwrap_or(Fp::ZERO))
    }
}

pub(super) enum CpuMessage<'a> {
    Base(BaseRows<'a>),
    Dense { words: Vec<Fp2>, width: usize },
}

impl<'a> CpuMessage<'a> {
    pub(super) fn round(&self, batch: &Batch<'_>, prefix: &[Fp2]) -> [Fp2; 3] {
        match self {
            Self::Base(raw) => batch.round(prefix, |row, col| raw.word(row, col)),
            Self::Dense { words, width } => batch.round(prefix, |row, col| words[row * *width + col]),
        }
    }

    pub(super) fn fold(self, x: Fp2) -> Self {
        match self {
            Self::Base(raw) => {
                let half = raw.rows.next_power_of_two() / 2;
                let mut words = Vec::with_capacity(half * raw.width);
                for i in 0..half {
                    for j in 0..raw.width {
                        let l = raw.word(i, j);
                        let r = raw.word(i + half, j);
                        words.push(l.add(x.mul(r.sub(l))));
                    }
                }
                Self::Dense { words, width: raw.width }
            }
            Self::Dense { mut words, width } => {
                shrink(&mut words, x);
                Self::Dense { words, width }
            }
        }
    }

    pub(super) fn finish(self) -> Vec<Fp2> {
        match self {
            Self::Dense { words, width } => {
                debug_assert_eq!(words.len(), width);
                words
            }
            Self::Base(_) => unreachable!("terminal row without applying the fold challenges"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpu_adapter_materializes_the_full_dense_carry_at_the_first_round() {
        for (a_rows,h_rows,width) in [(1,1,1),(1,2,4),(3,4,9),(36,40,19),(64,64,4),(97,30,5)] {
            let rows: usize = a_rows+h_rows;
            let extent = rows.next_power_of_two();
            let source: Vec<_> = (0..rows*width).map(|i| Fp::new(67 * (i as u64) + 1)).collect();
            let (a,h) = source.split_at(a_rows*width);
            for first in [Fp2::ZERO,Fp2::ONE,Fp2::new(Fp::new(9), Fp::new(3))] {
                let mut msg = CpuMessage::Base(BaseRows::new(a,h,a_rows,rows,width));
                let mut dense = (0..extent*width).map(|i| Fp2::from_base(source.get(i).copied().unwrap_or(Fp::ZERO))).collect::<Vec<_>>();
                for x in std::iter::once(first).chain((1..extent.trailing_zeros()).map(|i|
                    Fp2::new(Fp::new(u64::from(i)+2),Fp::new(u64::from(i)+7)))) {
                    msg = msg.fold(x);
                    shrink(&mut dense,x);
                    let CpuMessage::Dense { words, width: row_width } = &msg else { panic!("dense materialization") };
                    assert_eq!(words,&dense);
                    assert_eq!(*row_width,width);
                }
                assert_eq!(msg.finish(),dense);
            }
        }
    }
}
