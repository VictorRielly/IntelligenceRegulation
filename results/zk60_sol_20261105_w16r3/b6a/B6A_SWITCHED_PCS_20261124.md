# D82 B6a switched A/H opening

WP3 adds paired prover and verifier entry points to the isolated Wave-2 tree at
`9fbc85292e3fd3c240336f56907b0dae23187e8f`. The prover uses the native
evaluation-row source encoder and a plain two-level coefficient RS tower for
W and W2. [Switched opening](integration-9fbc85292/zkp-core/src/pcs/switched.rs) ·
[Tower](integration-9fbc85292/zkp-core/src/tower.rs)

The caller binds the A/H roots and supplies its existing `check_opening`
layout guard. The guard runs immediately before each source's live draws.
The H guard therefore sees the transcript after A's group and proximity
draws. W packs the A and H folded vectors into one row per vector, plus one
row holding their pad tails. Both source index lists are drawn after the W
root and geometry are absorbed. The prover gathers the original source
column records at those indices. The verifier authenticates the same records
and uses WP2's generator calculation to combine agreement, padding and
opening claims into the first BAT. W2's BAT includes the carried first-fold
inner product. [Packing and transcript](integration-9fbc85292/zkp-core/src/pcs/switched.rs#L264)

The original `pcs.rs` and `lib.rs` are exact prefixes of the corresponding
integration files. The test for the ordinary A/H opening also compares its
emitted bytes before and after using the switched entry points.

## Guarded qualification

The offline locked release suite ran against a fresh snapshot of 35 crate
files with two Cargo jobs and serial tests. Guard `e142aef25694` exited 0
after 32.82 seconds of child wall time. Peak sampled RSS was 0.92 GiB.
97 unit tests and four integration tests passed. The three ignored tests
were two existing benchmarks and the separate 1,000-draw WP2 qualification,
which already passed under guard `b9cb58cd0250`.
[Test log](qualification-wp3/attempt-00/crate.log) ·
[Guard](qualification-wp3/attempt-00/crate.guard.json) ·
[Source pins and result](qualification-wp3/attempt-00/result.json)

The six switched-opening tests cover transcript parity and guard order,
ordinary byte parity, table sums, source authentication and width checks,
pre-W query ordering, pad mismatch, a far source row, and a corrected claim
for a one-column-close source. The last control uses the small test geometry.
The exact W16R2 extremal case (f) still needs its profile-level control.
[Tests](integration-9fbc85292/zkp-core/src/pcs/switched_tests.rs)

The profile and stage wrapper, timed WP0 comparison, full classify and fork
receipts, and run-level soundness and hiding remain separate acceptance
work. [Build plan](../../../docs/zkmatrix-poc/ZK60_SIZE_B6A_BUILD_PLAN_20261124.md)
