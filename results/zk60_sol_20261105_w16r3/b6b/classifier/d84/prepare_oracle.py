"""Stage the row, keyed-column and salt kernels after the D84 round batch."""

import argparse
from pathlib import Path

from prepare_batch_round import edit, prepare as prepare_round


def add_fallible_tiles(core):
    edit(core / "kernel.rs", [
        ('''    assert!(tile_len > 0, "tile length is nonzero");
    out.par_chunks_mut(tile_len)
        .enumerate()
        .for_each(|(tile, out)| body(tile, out));
}''', '''    let Ok(()) = launch_try_tiles(out, tile_len, |tile, dst| {
        body(tile, dst);
        Ok::<(), std::convert::Infallible>(())
    });
}

/// Fixed tiles with shape-ordered error selection. Even if different
/// workers find errors, the first error by tile index is returned.
pub fn launch_try_tiles<T: Send, E: Send>(
    out: &mut [T],
    tile_len: usize,
    body: impl Fn(usize, &mut [T]) -> Result<(), E> + Sync,
) -> Result<(), E> {
    assert!(tile_len > 0, "tile length is nonzero");
    let outcomes: Vec<_> = out.par_chunks_mut(tile_len).enumerate()
        .map(|(tile, out)| body(tile, out)).collect();
    outcomes.into_iter().collect()
}'''),
        ('''    #[test]
    fn one_three_and_pool_workers_keep_tiles_and_combine_order()''', '''    #[test]
    fn fallible_tiles_report_lowest_failed_tile_at_every_worker_count() {
        for workers in [1, 3, rayon::current_num_threads()] {
            rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
                let mut out = [0usize; 19];
                let got = launch_try_tiles(&mut out, 4, |tile, dst| {
                    dst.fill(tile);
                    if tile == 1 || tile == 4 { Err(tile) } else { Ok(()) }
                });
                assert_eq!(got, Err(1));
                assert_eq!(out, std::array::from_fn(|i| i / 4));
            });
        }
    }

    #[test]
    fn one_three_and_pool_workers_keep_tiles_and_combine_order()'''),
    ])


def apply_oracle(native):
    """Apply only the CPU preparation/hash tiles to a detached native tree."""
    core = native / "zkp-core/src"
    add_fallible_tiles(core)
    pcs = core / "pcs.rs"
    raw = pcs.read_text()
    left = raw.index("pub fn hash_columns_keyed(")
    right = raw.index("/// Commit to `data`", left)
    old = raw[left:right]
    start = 'leaves.par_chunks_mut(tile).enumerate().for_each(|(ti, out)| {'
    assert old.count(start) == 1
    edit(pcs, [(old, old.replace(start, 'crate::kernel::launch_tiles(&mut leaves, tile, |ti, out| {'))])

    row_oracle = native / "wide/row_fold/native.rs"
    if "fn commit_with(" in row_oracle.read_text():
        # A/H/W2 on the speed branch keep exactly the same backend selection
        # and forward transform hook. Only preparation moves onto the pool.
        transforms = [('''    fn commit(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp,
        pads: impl Fn(usize, usize) -> Fp,''', '''    fn commit(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp + Sync,
        pads: impl Fn(usize, usize) -> Fp + Sync,'''),
        ('''    fn commit_with(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp,
        pads: impl Fn(usize, usize) -> Fp,''', '''    fn commit_with(
        shape: Shape,
        message: impl Fn(usize, usize) -> Fp + Sync,
        pads: impl Fn(usize, usize) -> Fp + Sync,'''),
        ('''        for (row, codeword) in encoded.chunks_exact_mut(size).enumerate() {
            prepare_coeffs(
                codeword,
                shape,
                &coset,
                |i| message(row, i),
                |i| pads(row, i),
            )?;
        }''', '''        launch_try_tiles(&mut encoded, size, |row, codeword| {
            prepare_coeffs(codeword, shape, &coset, |i| message(row, i), |i| pads(row, i))
        })?;''')]
    else:
        transforms = [('''        message: impl Fn(usize, usize) -> Fp,
        pads: impl Fn(usize, usize) -> Fp,''', '''        message: impl Fn(usize, usize) -> Fp + Sync,
        pads: impl Fn(usize, usize) -> Fp + Sync,'''),
        ('''        for (row, codeword) in encoded.chunks_exact_mut(size).enumerate() {
            encode(
                codeword,
                shape,
                &coset,
                ntt,
                |i| message(row, i),
                |i| pads(row, i),
            )?;
        }''', '''        launch_try_tiles(&mut encoded, size, |row, codeword| {
            encode(codeword, shape, &coset, ntt, |i| message(row, i), |i| pads(row, i))
        })?;''')]
    edit(row_oracle, [
        ("    hashtag::{hasher, HashTag},", "    hashtag::{hasher, HashTag},\n    kernel::{launch_tiles, launch_try_tiles},"),
        *transforms,
        ('''        for leaf in &mut leaves {
            let salt = coins.salt();
            *leaf = salt_leaf_keyed(leaf, &salt, tag.leaf_key());
            salts.push(salt);
        }''', '''        // Preserve the contiguous RNG draw stream. Salting and all column
        // hashes are pure once these words and the key are fixed.
        salts.resize_with(size, || coins.salt());
        const SALT_TILE: usize = 256;
        launch_tiles(&mut leaves, SALT_TILE, |tile, out| {
            let first = tile * SALT_TILE;
            for (i, leaf) in out.iter_mut().enumerate() {
                *leaf = salt_leaf_keyed(leaf, &salts[first + i], tag.leaf_key());
            }
        });'''),
    ])


def prepare(work):
    hashline = prepare_round(work)
    apply_oracle(hashline.parent)
    return hashline


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    print(prepare(parser.parse_args().work))
