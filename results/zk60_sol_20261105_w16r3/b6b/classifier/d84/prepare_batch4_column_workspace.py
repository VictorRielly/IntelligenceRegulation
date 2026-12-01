"""Stage only the CPU keyed-column allocation removal and its isolated test."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from prepare_batch3_checked_owner import BASE, NATIVE_REL, inputs, inventory, once, record_hash, require, stage

PCS = "zkp-core/src/pcs.rs"
NAME = "D84_4_COLUMN_WORKSPACE"
COMBINED_SHA256 = "d9f0c73a5678e45ad01f717b016feba5d0e302035f0be8d71f9c3f4b32427d30"

NEW = '''/// [ZK60 D19, ruling T-1] `hash_columns` under a tagged profile's COLUMN
/// key. Keep the same fixed column tiles and column byte order. Each parallel
/// stripe owns one flat scratch buffer and reuses it across all of its tiles.
/// The scratch is local to this call, with no data retained in the thread pool.
pub fn hash_columns_keyed(encoded: &[Fp], rows: usize, nn: usize, key: Option<&[u8; 32]>) -> Vec<Digest> {
    const TILE: usize = 64;
    let mut leaves = vec![[0u8; 32]; nn];
    if nn == 0 {
        return leaves;
    }
    let stride = rows.checked_mul(8).expect("column byte length");
    let tiles = nn.div_ceil(TILE);
    let stripe_cols = tiles.div_ceil(rayon::current_num_threads()) * TILE;
    leaves.par_chunks_mut(stripe_cols).enumerate().for_each(|(stripe_index, stripe)| {
        let mut scratch = vec![0u8; stride.checked_mul(stripe.len().min(TILE)).expect("column tile byte length")];
        for (tile_index, out) in stripe.chunks_mut(TILE).enumerate() {
            let c0 = stripe_index * stripe_cols + tile_index * TILE;
            let width = out.len();
            // All live column bytes are overwritten. A short last tile hashes
            // only its own columns. Zero rows hash the empty input for each column.
            if stride != 0 {
                let columns = &mut scratch[..width * stride];
                for i in 0..rows {
                    let start = i * nn + c0;
                    let row = &encoded[start..start + width];
                    let b0 = i * 8;
                    for (column, word) in columns.chunks_exact_mut(stride).zip(row) {
                        column[b0..b0 + 8].copy_from_slice(&word.to_bytes());
                    }
                }
            }
            for (j, leaf) in out.iter_mut().enumerate() {
                let b0 = j * stride;
                let mut hasher = crate::hashtag::hasher(key);
                hasher.update(&scratch[b0..b0 + stride]);
                *leaf = *hasher.finalize().as_bytes();
            }
        }
    });
    leaves
}

'''

TEST = '''    #[test]
    fn keyed_column_workspace_matches_single_columns_at_every_stripe_tail() {
        let keys = [None, Some(&[17u8; 32]), Some(&[31u8; 32])];
        for (rows, nn) in [(0usize, 0usize), (36, 0), (0, 131), (1, 1), (7, 63),
                          (8, 64), (9, 65), (36, 129), (42, 257), (68, 641),
                          (127, 129), (128, 129), (129, 130), (257, 131)] {
            let enc = vals(271, rows * nn);
            for key in keys {
                let expected: Vec<_> = (0..nn).map(|j| {
                    let words: Vec<_> = (0..rows).map(|i| enc[i * nn + j]).collect();
                    hash_column_keyed(&words, key)
                }).collect();
                for workers in [1, 3, 8] {
                    let actual = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap()
                        .install(|| hash_columns_keyed(&enc, rows, nn, key));
                    assert_eq!(actual, expected, "{rows} x {nn}, {workers} workers, keyed={}", key.is_some());
                }
            }
        }
    }

'''


def edit(source):
    path = source / PCS
    text = path.read_text()
    before = text.index("/// [ZK60 D19, ruling T-1] `hash_columns` under")
    after = text.index("/// Commit to `data`", before)
    require("Vec<Vec<u8>>" in text[before:after], "exact allocated CPU column body")
    text = text[:before] + NEW + text[after:]
    anchor = "    /// **[A26] the sparse column combination is the full loop's field element.**"
    text = once(text, anchor, TEST + anchor)
    path.write_text(text)


def compose(work, parent, combined, patch):
    require(sha256(combined.read_bytes()).hexdigest() == COMBINED_SHA256, "exact Antigravity combined Batch 3 source")
    paths = []
    baselines = []
    for index, sequence in enumerate(((combined, patch), (patch, combined))):
        replica = work / f"combined-{index}"
        tree = replica / NATIVE_REL
        shutil.copytree(parent, tree)
        for p in sequence:
            subprocess.run(["git", "apply", "--check", p], cwd=replica, check=True)
            subprocess.run(["git", "apply", p], cwd=replica, check=True)
        paths.append(record_hash(inventory(tree)))
        subprocess.run(["git", "apply", "--reverse", patch], cwd=replica, check=True)
        baselines.append(record_hash(inventory(tree)))
    require(len(set(paths)) == len(set(baselines)) == 1, "CPU-only change commutes with all reviewed Batch 3 source")
    return dict(combined_patch_sha256=COMBINED_SHA256, combined_before_sha256=baselines[0],
                combined_after_sha256=paths[0], reproduced_in_both_orders=True)


def prepare(work, combined):
    before = inputs(work)
    p = work / (NAME + ".patch")
    result = stage(work, before, edit, p.name, {PCS})
    result.update(base_commit=BASE, behavior="At most one allocation per active stripe, bounded by Rayon workers and tiles. No per-tile allocations or cross-call scratch.",
                  touched_runtime="Only hash_columns_keyed's CPU packing in pcs.rs. Single-column verifier hash unchanged.",
                  composition=compose(work, before, combined, p),
                  gate="Fixed-seed complete block/runtime parity plus independent CPU-only verification of frozen W16R2, /1 and /2. No qualification from source staging.")
    (work / (NAME+"_INPUTS.json")).write_text(json.dumps(result,indent=2)+"\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("combined", type=Path)
    args = parser.parse_args()
    print(json.dumps(prepare(args.work.resolve(), args.combined.resolve(strict=True)),indent=2))
