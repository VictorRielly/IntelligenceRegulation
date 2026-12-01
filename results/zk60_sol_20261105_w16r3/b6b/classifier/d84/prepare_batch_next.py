"""Stage the next shared prover/guest D84 kernel after the round candidate."""

import argparse
from pathlib import Path
import shutil

from prepare_batch_round import HERE, edit, prepare as prepare_round


def apply_batch_next(wide):
    """Add BAT to an otherwise unchanged detached wide crate."""
    native = wide / "row_fold/native"
    kernel = native / "bat_kernel.rs"
    if kernel.exists():
        raise ValueError("the D84 BAT kernel must not already exist")
    bat = native / "bat.rs"
    original = bat.read_text()
    start = original.index("/// Add one tensor without walking")
    stop = original.index("fn add_powers(", start)
    edit(bat, [
        ("use crate::{eq, row_fold::FoldError};", '''use crate::{eq, row_fold::FoldError};

#[path = "bat_kernel.rs"]
mod bat_kernel;'''),
        (original[start:stop], ""),
        ('''    let mut scratch = zero_words(source.domain(), Fp::ZERO)?;
    let coset = Fp::new(GENERATOR);
    for lane in 0..2 {
        scratch.fill(Fp::ZERO);
        for &(at, a, _) in &draws.pairs {
            let v = if lane == 0 { a.c0 } else { a.c1 };
            scratch[at] = scratch[at].add(v);
        }
        ntt.forward(&mut scratch);
        let mut h = Fp::ONE;
        for (dst, &word) in weights[..n].iter_mut().zip(&scratch) {
            let c = word.mul(h);
            if lane == 0 {
                dst.c0 = c;
            } else {
                dst.c1 = c;
            }
            h = h.mul(coset);
        }
    }
    drop(scratch);''', '''    let domain = source.domain();
    let mut scratch = zero_words(2 * domain, Fp::ZERO)?;
    let coset = Fp::new(GENERATOR);
    bat_kernel::generator_message(&mut weights[..n], &mut scratch, &draws.pairs, ntt, coset);
    drop(scratch);'''),
        ('''        for t in &self.batch.terms {
            let range = &mut weights[t.column..t.column + t.len];
            let w = scale.mul(t.coefficient).mul(eq(&self.scalar.point, t.row));
            if let Some(point) = t.point {
                add_eq(range, point, w);
            } else {
                for cell in range {
                    *cell = cell.add(w);
                }
            }
        }''', '''        let terms: Vec<_> = self.batch.terms.iter().map(|t| bat_kernel::Term {
            column: t.column,
            len: t.len,
            point: t.point,
            amount: scale.mul(t.coefficient).mul(eq(&self.scalar.point, t.row)),
        }).collect();
        bat_kernel::add_terms(&mut weights[..g.a.width], &terms);'''),
    ])
    shutil.copyfile(HERE / "bat_kernel.rs", kernel)


def prepare(work):
    hashline = prepare_round(work)
    apply_batch_next(hashline.parent / "wide")
    return hashline


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    print(prepare(parser.parse_args().work))
