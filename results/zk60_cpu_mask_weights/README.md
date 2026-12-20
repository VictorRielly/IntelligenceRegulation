# Combined mask weights

`combined_refines` connects the native `combined_weights` slice to
`ExecOpeningM.combinedWeights`. It gives the complete matrix of field-word
views, the combined value, the original row count and width 512 for every row.
The original order and repeated terms are preserved. The first weight is
theta, including when theta is zero.

The sole input condition is `FunctionalShape`: each verifier-owned term names
an existing metadata row, its weight count is exactly `nvars * degree + 2`,
and that count fits the 512-word row. The proof derives the native indexing
and arithmetic bounds and the original weight-length assertion from this
condition. It constructs the initial zero rows and proves the row, term and
functional loops. No initial matrix, intermediate fold, scale sequence or
assertion-success premise is supplied by the caller.

This condition is deliberately explicit. The executable model adds a prefix
of the supplied weights, while production asserts their original coefficient
count. These are verifier-generated lists. Discharging their geometry from
the complete installed stage remains a caller obligation at this cut.

## Source and proof boundary

`NATIVE.json` pins production `zk.rs`, the coefficient-count definition in
`sumcheck.rs`, and the field implementation. `rust/mask_weights.rs` extracts
the same computation into indexed loops and small helpers using the existing
native `accumulator::Functional` representation; its `weights` field holds
the original `MaskFunctional.terms`. It keeps the coefficient assertion.
The production test-only alternate initial scale is excluded, as it is in
non-test builds. The diagnostic text of an assertion is not part of the
Aeneas assertion-failure result.

The reviewed slice-to-production correspondence, pinned translator and
existing field-library bridge remain explicit boundaries. No deployed code
changes. This is the weight-combination component used by the installed
`maskVerifyR lrV2`; transcript composition, receipt guards, transforms and
opened-column checks are separate. No privacy, cryptographic security or
performance claim is made here.

## Replay

```sh
bash results/zk60_cpu_mask_weights/replay.sh D102_TOOLS BUILT_FORMAL INDICES
```

`INDICES` is the retained successful replay of
[`zk60_cpu_opening_indices`](../zk60_cpu_opening_indices/README.md). The replay
checks its completion and source pins, reuses its offline package cache and
the existing formal/support libraries, then re-extracts and checks this small
dependency set. It does not rebuild the full stage/provider records. Utilities
are those of plain macOS plus the pinned Rust, Charon, Aeneas and Lean tools.

Three synthetic native fixtures cover nonuniform weights, repeated rows,
ordered functionals, theta-first weighting, zero theta, empty inputs and the
original coefficient-count assertion. Two altered source copies must fail
the intended proof: using the first weight at every position, and using the
first functional's value at every step. Each copy is re-extracted. Failed
control diagnostics stay separate; their `sorryAx` reports are never accepted
proof evidence. Only the positive replay's successful reports count.

The clean replay on 2026-12-20 passed under guard `49b5d06c1982` in 81 seconds,
with sampled peak RSS 3.40 GiB. Both generated Lean files matched their pins.
All three native fixtures and both controls completed. The positive replay
reported 19 declarations (18 from this record and one reused bridge), using
only `propext`, `Classical.choice` and `Quot.sound`, with no Lean errors or
`sorryAx`. The guard's resource measurements describe this replay only.
