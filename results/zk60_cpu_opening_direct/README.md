# Direct evaluation of mask-opening polynomials

This proposed Rust component evaluates `ZK60.Exec.mEnc` at one point. It
uses the model's list operations and the existing field implementation.
It replaces the transform-based evaluation approach for this component;
it does not prove equivalence to the shipped inverse or forward transform
schedule.

`prepare_and_encode_refines` computes the 512 root powers once and retains
the resulting native vector. For every later point, the extracted evaluator
returns the model's complete weight-value vector, product-polynomial value
and proximity-polynomial value. The theorem takes no prepared-table,
evaluation-result, nonzero-difference or canonical-word premise.

The proof covers the actual loops for powers, left-to-right dot products,
reverse suffix products, batch inversion, pairwise multiplication,
barycentric differences and all weight rows. Dot products and pairwise
products preserve the model's truncation at the shorter input. Empty lists
and repeated entries are allowed. The batch inverse calls the model's total
power `x^(P-2)`, including its defined value at zero; it adds no refusal.
This is word-level implementation correspondence and does not require the
mathematical interpolation theorem's nonzero assumptions.

The native fixtures use known low-degree polynomials at a point outside the
512-point group, a point with a zero difference, nonuniform extension-field
values, repeated entries, empty lists and unequal list lengths. The two
source controls replace the total power by the asserting inverse, and reuse
weight zero at every dot-product position. Each must fail its corresponding
Lean proof after fresh extraction. Their diagnostics are kept separately
from accepted proof evidence.

This record does not yet prove ordered column checking, the salted leaf or
Merkle path, product/proximity acceptance, or the whole mask opening. Those
operations compose with this evaluator separately. There is no timing claim.
Hash correctness is outside this arithmetic component.

## Replay

Run from a checkout containing the recorded prerequisite commits:

```sh
bash results/zk60_cpu_opening_direct/replay.sh D102_TOOLS BUILT_FORMAL PREFIX
```

`PREFIX` is a successful saved replay of `zk60_cpu_mask_prefix`. Source bytes
are checked before copying; no old compiled proof is used for the newly
extracted Rust module. The compiler, translator, model sources, prerequisite
proofs and extraction outputs are pinned. The replay uses the shared build
guard with one live job, two Rust build jobs and a 12 GiB cap.

`proof-modules.txt` records the compilation order. `check_evidence.py`
requires every named positive report, permits only `propext`,
`Classical.choice` and `Quot.sound`, and checks native fixture completion
and both source controls. A resource failure cannot count as a rejected
control.

The existing field-word library, Aeneas translation and Lean kernel remain
the same implementation-verification boundaries as the prerequisite records.

## Recorded validation

Clean replay `59deb3c26540` completed successfully on 2026-12-20 in 93 s,
peaking at 3.45 GiB. Both extraction hashes matched. All 25 positive reports
(19 new and six prerequisite reports) used only the three permitted axioms;
all four native fixtures passed. Both altered-source copies failed their
intended proof, with no resource failure. Their logs are unaccepted control
evidence, not part of the positive proof reports.

The Rust and Lean bytes in this record match that replay. This receipt and
the additional `ExecField.lean`/`ExecOpening.lean` source hashes were added
afterward; both added pins were checked against the same built model tree.
