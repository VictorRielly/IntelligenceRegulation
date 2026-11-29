"""Stage the D84 launcher and the first measured hot kernel from tagged /1."""

import argparse
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from integrated_base import materialize
from overlay import edit

INTEGRATED_V1_BASE = "a9b7709603193dc90e29f856cf9ffd23d8ff9435"


def apply_batch_round(core, wide):
    """Apply to private crate copies, including a detached GPU experiment."""
    core_src = core / "src"
    source = wide / "row_fold.rs"
    raw = source.read_text()
    first = raw.index("    fn round(&self, prefix: &[Fp2], mut word: impl FnMut")
    last = raw.index("    /// Evaluate the terminal linear functional", first)
    if (core_src / "kernel.rs").exists() or (wide / "row_fold/round_kernel.rs").exists():
        raise ValueError("the D84 launcher and round sources must not already exist")
    edit(source, [
        ("pub mod switch;\n", "mod round_kernel;\npub mod switch;\n"),
        (raw[first:last], '''    fn round(&self, prefix: &[Fp2], word: impl Fn(usize, usize) -> Fp2 + Sync) -> [Fp2; 3] {
        use round_kernel::{add_partials, round_tile, TERMS_PER_TILE};
        let half = self.extent >> (prefix.len() + 1);
        let n_tiles = self.terms.len().div_ceil(TERMS_PER_TILE);
        let body = |i: usize| {
            let start = i * TERMS_PER_TILE;
            let end = (start + TERMS_PER_TILE).min(self.terms.len());
            round_tile(&self.terms[start..end], prefix, half, &word)
        };
        #[cfg(feature = "native")]
        {
            zkp_core::kernel::launch_reduce(n_tiles, body, add_partials, [Fp2::ZERO; 3])
        }
        // The dependency-free algebra harness has no Rayon or prover. It
        // reads the same fixed tiles and uses the same arithmetic body.
        #[cfg(not(feature = "native"))]
        {
            (0..n_tiles).map(body).fold([Fp2::ZERO; 3], add_partials)
        }
    }

'''),
    ])
    shutil.copyfile(HERE / "kernel.rs", core_src / "kernel.rs")
    shutil.copyfile(HERE / "round_kernel.rs", wide / "row_fold/round_kernel.rs")
    edit(core_src / "lib.rs", [("pub mod hashtag;\n", "pub mod hashtag;\npub mod kernel;\n")])


def prepare(work):
    hashline = materialize(work, INTEGRATED_V1_BASE)
    native = hashline.parent
    apply_batch_round(native / "zkp-core", native / "wide")
    return hashline


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    print(prepare(parser.parse_args().work))
