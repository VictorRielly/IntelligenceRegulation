# Trained W16R3 opening geometry and fixed-challenge guards

The audit used the replayed public transcript to reconstruct all 103 regular PCS openings in the held-out 8B receipt. It checked 5,896 ordinary reserved mask pairs and 34 zero-sum claims, including the ordered producer and consumer claims at all 33 internal boundaries. It also checked all 10,528 block sumcheck recurrences. For each starting claim, the replay used the emitted scalar and the 384 source-derived host contributions, with the B2 batch weights and softmax row replication applied where the source uses them. [Replay report](D78_TRAINED_RUN_TRANSCRIPT_511.md) [Audit code](audit_trained_opening_geometry512.py) [Certificate](D78_TRAINED_OPENING_GEOMETRY_512.json)

## Opening groups and pairs

The source descriptors give each column key as a column interval and a tail of challenge coordinates. The tail coordinates are constants, challenge coordinates, or one minus a challenge coordinate. The audit constructed both this symbolic form and the concrete keys from the receipt's replayed coordinates. Every partition agreed with the source-declared group count. Claim values can be omitted from this test because the PCS groups by column keys. The data and mask slices in each claim share their column key. [Native claim construction](source-d78-heldout-exact501/hashline/src/private_block/argument.rs#L1812) [PCS grouping](source-d78-heldout-exact501/zkp-core/src/pcs.rs#L888) [Run boundary join](source-d78-heldout-exact501/hashline/src/private_block/token_io/run.rs#L1167)

For an ordinary reserved pair the owner weights are `cm` and `u·cm`, where `cm` is the corresponding extension coordinate times a product of `1-e` from later extensions. The native extension checks keep `cm` nonzero. The pair determinant is its base-field norm since $u^2=7$. The zero-sum pair uses `1` and `u`. The paired weight calculation uses the fixed descriptor and field responses. The separate proximity pair is subject to its own determinant check, with member coefficients and proximity weights read from the same transcript prefix as the opening. [Native schedule audit](source-d78-heldout-exact501/hashline/src/private_block/protocol.rs#L243) [Native field norm](../../../formal/ZK60Formal/ExecField.lean#L527)

Distinct potential column keys can merge only if their matching tails solve a compatible affine system. After deduplicating equal systems across the trained layout, the counts by extension-field rank are as follows.

| Rank | Distinct systems |
|---|---:|
| 1 | 65 |
| 2 | 32 |
| 3 | 64 |
| 7 | 64 |
| 12 | 165 |
| 14 | 9,441 |

For independent uniform extension-field coordinates, summing $p^{-2r}$ for these systems gives a group-count refusal bound below $2^{-121}$. This probability calculation concerns a fresh response tape. At fixed challenges a group merge depends only on the public descriptors, and the shared-oracle argument can compare the same refusal decision in both executions. The per-receipt test covers the listed symbolic families and their actual instantiation. [Compact affine solver](probe_compact_group_geometry399.py) [Shared-oracle comparison](D78_COMPACT_ADAPTIVE_LIFT_410.md)

## LogUp refusal and accepted masses

For a sealed admitted witness, the source checks lookup membership before the relevant compressors are used. The input queries are folds of the named embedding rows. The output queries are bytes. The block prover's pre-challenge helper histograms check byte and range membership, EXP equality with the table word, and membership in the registered ACT group. The subsequent table inversions cover every public entry before applying multiplicities, including the reused range inverse path. Any duplicate padding value is already in the supported table set. A private query denominator can vanish only at one of these public poles. This argument includes the native branches that invert private queries before reaching the public table helper. The trained block shape uses `dd_cap = 0`. [Stable sealing inputs](D78_TOKEN_FIXED_INPUT_AND_OBSERVER_496.md) [IN table test](source-d78-heldout-exact501/hashline/src/private_block/token_io/stage_in.rs#L371) [OUT table test](source-d78-heldout-exact501/hashline/src/private_block/token_io/stage_out.rs#L687) [Block membership](source-d78-heldout-exact501/hashline/src/private_block/protocol.rs#L2353) [Table inversions](source-d78-heldout-exact501/hashline/src/private_block/protocol.rs#L1964)

The pinned layout gives at most 4,159,776 public pole candidates across all 34 stages, including repeat values. This counts 128,256 embedding rows, 256 output bytes and the U8, EXP, ACT and range supports of each admitted block. The candidate count would give a fresh-alpha union bound of about $2^{-106.01}$. The source factorization makes these denominator failures common at fixed challenges. [Source geometry](d78_block_geometry230.py) [ACT group audit](ACT_PADDING_REVIEW_505.md)

Lean checks the public pole equivalence and the next probability step. Given a common guard, an equivalence between each accepted trace's two uniform-tape fibers gives equality of its fixed-challenge mass. The equivalences can depend on the trace. The source audit supplies geometry and guard evidence for this premise. The trained PCS and mask transports, full terminal identities, and the service observation contract still need to establish the actual accepted fibers. [Lean theorems](GuardedTraceFibers513.lean) [Axiom audit](GuardedTraceFibers513.log) [Adaptive replay](D78_ACCEPTED_REPLAY_508.md)
