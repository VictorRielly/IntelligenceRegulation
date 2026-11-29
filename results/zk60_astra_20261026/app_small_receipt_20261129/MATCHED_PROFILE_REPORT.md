# Shieldstral 3B compact proof test report

**The compact W16B6B/1 development profile met the 50 MB proof-size target on two runs of the same trained classifier request.** The original proof was **45,808,552 bytes**, or **45,844,480 bytes** packaged with its statement. The fresh proof was **45,832,464 bytes**, 93.15% smaller than W16R2. A separately built CPU verifier accepted all 28 frames in both runs and returned `not-flagged`. On the fresh run, generating the proof took **548.322 s** and verifying it took **42.758 s**. The matched W16R2 baseline took 11.308 s and 6.553 s respectively. [Frozen qualification and reproduction instructions](TEST_REPORT.md) · [Fresh receipt, timings and device counters](COMPACT_PHASES.json) · [Matched baselines](BASELINE_PHASES.json)

The timing run finished at 19:44 UTC on November 29, 2026. The tests used the installed Shieldstral 3B classifier, its sexual-content policy and a public 52-token garden post on an Apple M3 Ultra. Each receipt covers an input endpoint, 26 trained blocks, an output endpoint and all 27 links between them. The canonical frame encoding has a calculated ceiling of **46,754,112 bytes** for this configuration. The size measurements cover proof frames. The public model, checkpoint and verifier are provisioned separately. [Fixture, archive contents and reusable guest kit](TEST_REPORT.md#full-trained-w16b6b-receipt)

## Correctness and compatibility

| Test | Outcome |
| --- | --- |
| Trained receipt and input binding | The original CPU guest verified every frame. The input owner independently verified the receipt and opened the input commitment against all 52 original tokens. The fresh timing run rechecked the tokens and all 52 activation files and produced a second accepted receipt. [Original qualification](TRAINED_RESULT.json) · [Fresh receipt census](COMPACT_PHASES.json) |
| Regression and tamper suites | The corrected source passed **57/57** scoped security checks and **5/5** native tamper suites. An earlier source revision passed 31/35 inventory checks and hit a build failure on stale fixtures. The frozen report records the correction. [Gate history](TEST_REPORT.md#formal-checks-and-remaining-verifier-work) |
| Altered or incomplete receipts | The CPU guest refused three full-receipt mutations covering the mask path, boundary path and oversized opening. It also refused the wrong W16R2 selector and a missing public statement. It accepted and independently republished the supplied valid claim. [Mutation outcomes](TRAINED_RESULT.json) · [Selector and statement checks](SUPPLEMENTARY_CHECKS.json) |
| Wire encoding | All **3/3** wire regressions passed, including 255 nonempty query subsets of an eight-leaf tree. A separate W16B1 transport test reconstructed all 28 original frames byte for byte and the guest accepted them. [Wire checks](SUPPLEMENTARY_CHECKS.json) · [W16B1 reconstruction](BOUNDARY_RESULT.json) |
| Integrated release source | Checksums matched for **52 native source files**. All three profile, circuit-layout and seeded legacy-digest tests passed. Separate Metal-enabled and CPU-only builds each accepted both frozen receipts, giving **4/4 replays**. The tested native source is included in the development tag `w16b6b-dev-v1` at merge `a9b770960`. [Integration gate, binary hashes and run IDs](INTEGRATION_GATE.json) |
| Soundness accounting and hiding tests | Independent arithmetic gave **97.3749 bits** with the published conservative counts and **97.3774 bits** with the observed counts. Both floor to 97, above the 95-bit development minimum. The finite-field rank audit passed 29/29 prescribed configurations across three draws each. Production soundness and full-verifier privacy remain open. [Whole-run calculation](../../zk60_claude_size_20261129/W16B6B_RUN_ACCOUNTING_20261129.md) · [Rank audit](../../zk60_agy_audit_20261129/b6b_tower_and_joint_rank_audit.out.txt) |
| Legacy export and model | The W16R2 export passed 2,529/2,529 validity checks and detected 14/14 negative controls. The two model test prompts produced zero discrepancies across 21,239,808 integer values. [Formal and export results](TEST_REPORT.md#formal-checks-and-remaining-verifier-work) |
| Revision /2 | The detached preflight passed **27/27 native tower tests** and **63/63 classifier tests**. It emitted the approved 204-byte accounting clause, and the frame audit rejected a mismatched W2 geometry. Full trained proof generation, CPU replay and refusal in both directions between /1 and /2 await the final parameter choice. [Revision preflight](REVISION2_PREFLIGHT.json) |

## Same request on all three profiles

| Phase | W16R2 | W16B1 | W16B6B/1 |
| --- | ---: | ---: | ---: |
| Native proof generation, s | 11.308 | 12.423 | 548.322 |
| Native prover command including setup, s | 46.762 | 46.641 | 583.222 |
| Guarded prover process, s | 47.275 | 47.699 | 584.273 |
| CPU guest proof verification, s | 6.553 | 6.080 | 42.758 |
| Guarded CPU guest including setup, s | 38.675 | 38.150 | 74.593 |
| Proof frames, bytes | 669,561,472 | 659,442,304 | 45,832,464 |
| Peak prover RSS, GiB | 4.01 | 4.02 | 7.44 |
| Peak prover GPU memory, MiB | 4,872 | 4,799 | 2,471 |
| Input and output endpoints, s | 0.096 | 0.097 | 0.102 |
| All 27 sequential boundaries, s | 0.182 | 0.191 | 0.520 |
| 26 block cores, s | 9.304 | 9.975 | 545.403 |
| Time outside all stages, s | 1.726 | 2.160 | 2.296 |
| ↳ A commitments, total (mean/block), s | 0.560 (0.022) | 0.592 (0.023) | 57.294 (2.204) |
| ↳ H commitments | 0.555 (0.021) | 0.578 (0.022) | 66.576 (2.561) |
| ↳ Slot arguments | 3.373 (0.130) | 3.603 (0.139) | 4.720 (0.182) |
| ↳ Mask commitment and opening | 0.072 (0.003) | 0.078 (0.003) | 0.087 (0.003) |
| ↳ A/H openings, including compact tower serialization | 0.647 (0.025) | 0.674 (0.026) | 412.285 (15.857) |
| ↳ Other block work and framing | 4.098 (0.158) | 4.449 (0.171) | 4.441 (0.171) |

Each column is one fresh proof and a separate CPU replay. All three used release builds on one M3 Ultra and eight configured Rayon workers. The prover retokenized the pinned public text and rehashed all 52 activation planes. The compact prover and CPU guest used separate, instrumented copies of commit `74a4be97f`. Fresh proof randomness changed the sampled authentication paths. The earlier frozen qualification measured 611.750 s proving and 43.452 s native verification. [Original receipt and acceptance](TRAINED_RESULT.json) · [Host and source settings](COMPACT_PHASES.json)

Across 26 trained blocks, the seven claim-term rounds per first fold accounted for **304.953 s**, or **55.6% of proof generation**. Together the A and H source commitments took another **123.870 s**. One generated-input block had previously taken 0.577 s for its entire first fold. The trained blocks averaged **12.352 s** for that operation. These are single-run measurements and the timing instrumentation adds overhead. [Generated-input result](TOWER_RESULT.json) · [Trained timings](COMPACT_PHASES.json)

## What ran on the GPU

The two baseline profiles each dispatched all 52 A/H commits and 52 A/H sparse opening folds to Metal. The compact profile called its CPU encoder for A, H and W2 and its CPU tower for A/H openings. The successful Metal counters in its source-commit and tower intervals were zero. The compact encoder processes physical rows in sequence. Column and Merkle hashing can use the Rayon pool. The rest of the compact prover still used Metal for boundary and endpoint work and masked slot rounds. [Earlier backend counters](PHASE_COMPARISON.md) · [Measured compact counters](COMPACT_PHASES.json)

| Compact proving phase | Wall, s | Process CPU, s | Metal commits | Fused RS commits | Sparse folds | Metal batches | Device rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Source A | 57.294 | 78.902 | 0 | 0 | 0 | 0 | 0 |
| Source H | 66.576 | 89.921 | 0 | 0 | 0 | 0 | 0 |
| Slot arguments | 4.720 | 10.797 | 0 | 0 | 0 | 313 | 3774 |
| M | 0.087 | 0.289 | 0 | 0 | 0 | 0 | 0 |
| Attached tower | 412.179 | 430.639 | 0 | 0 | 0 | 0 | 0 |
| Tower wire | 0.107 | 0.108 | 0 | 0 | 0 | 0 | 0 |
| Sequential boundaries | 0.520 | — | 27 | 0 | 27 | 0 | 0 |

For the block slot-table optimization (A12), the device recorded **0 resident-data hits** and **286 declines to the host**. It recorded 0 device builds. Sumcheck rounds are a separate dispatch, counted above. Process CPU seconds sum CPU time across process threads during a marked interval, including any concurrent writer activity. The two endpoint boundary intervals lacked a matching process-CPU bracket, so their inclusive boundary CPU total is omitted. The independently built CPU guest has the Metal feature disabled.

## Where the trained tower spends time

| Prover measurement, summed across 26 blocks | Seconds | Mean s/block |
| --- | ---: | ---: |
| First stage including the W2 tree and reads | 371.090 | 14.273 |
| ↳ First fold | 321.155 | 12.352 |
| 　↳ Seven claim-term rounds per block | 304.953 | 11.729 |
| ↳ Pack switched rows | 0.024 | 0.001 |
| ↳ W2 commitment | 49.894 | 1.919 |
| ↳ First sampled columns | 0.014 | 0.001 |
| Recheck first fold and batch W2 claims | 35.899 | 1.381 |
| Second fold and W3 commitment | 2.869 | 0.110 |
| Replay second fold and batch W3 claims | 1.579 | 0.061 |
| Third fold and W4 commitment | 0.361 | 0.014 |
| Replay third fold and batch W4 claims | 0.055 | 0.002 |
| BASE including final masked openings | 0.311 | 0.012 |

| CPU tree construction, seconds | A | H | W2 |
| --- | ---: | ---: | ---: |
| Allocate encoded buffer | 0.102 | 0.814 | 0.664 |
| Generate coset powers | 0.185 | 0.190 | 0.094 |
| All row encoding | 47.692 | 55.451 | 43.647 |
| ↳ NTT within encoding | 45.541 | 52.937 | 42.150 |
| ↳ U rows within encoding | 0.000 | 2.630 | 1.264 |
| Hash columns | 2.635 | 2.968 | 2.289 |
| Salt leaves | 5.654 | 5.665 | 2.925 |
| Build Merkle tree | 0.501 | 0.506 | 0.269 |
| Total tree | 56.774 | 65.600 | 49.894 |

Preparing and packing source words before the trees took 0.515 s for A and 0.969 s for H. Encoding the 26 tower proofs into block wire payloads took 0.107 s. Packing the complete block frames took 0.066 s summed across writer calls, which can overlap the prover. Indented rows are included in their parent measurement. [Timing instrumentation](compact_profile_overlay.py) · [Per-phase, per-slot counters](COMPACT_PHASES.json)

## CPU guest verification

| Guest phase | Seconds, all 26 blocks unless stated |
| --- | ---: |
| Input and output endpoint work | 0.075 |
| Sequential boundary checks | 0.059 |
| All block cores | 40.602 |
| ↳ Slots | 1.235 |
| ↳ M | 0.092 |
| ↳ Decode compact tower wire | 0.089 |
| ↳ Verify attached tower | 37.015 |
| 　↳ Replay first fold | 0.069 |
| 　↳ Batch W2 claims | 35.228 |
| 　↳ Replay second fold and W3 batch | 1.551 |
| 　↳ Replay third fold and W4 batch | 0.053 |
| 　↳ Verify BASE | 0.106 |
| ↳ Block framing | 0.054 |
| ↳ Remaining block work including unmarked time | 2.117 |
| Outside the 28 stages | 2.022 |
| Native proof verification | 42.758 |

**Batching W2 claims took 35.228 s, or 82.4% of native guest verification.** Replaying the first fold took 0.069 s. The guarded guest took 74.593 s including setup and work outside the native verification timer, with peak RSS of 1.81 GiB. These timings identify distinct optimization targets for the prover and the guest. A matched run of a byte-equivalent optimized build is still needed to measure the speedup. [Timed runner](run_compact_profile.py) · [Source of timing totals](compact_phase_results.py)

## Scope of the results

The first proposed CPU optimization passed 24/24 standalone algebra checks, including an incomplete final tile. Its ordered reduction also passed independent checks at one, three and four workers. The trained comparison at one, three and eight workers and replay of the retained receipts are separate acceptance tests. The measured times above come from the integrated /1 implementation before optimization. [Kernel tests](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/round_kernel.rs) · [Acceptance criteria](../../../docs/zkmatrix-poc/ZK60_CPU_KERNEL_CONTRACT_20261129.md)

The 50 MB result covers one policy and one public text proved twice. Earlier baseline tests covered four receipts, all accepted. In a separate classifier-quality study, checking every window in 56 selected longer posts raised known-positive detections from 54/61 to 60/61 and false positives from 1/63 to 12/63. That selected cohort cannot establish accuracy for general traffic. [Four-receipt pilot](TEST_REPORT.md#baseline-end-to-end-guest-verification) · [Classifier-quality study](../app_multichunk_quality_20261128/README.md)

The proposed 8B configuration and joint-boundary design still lack a trained compact receipt. The original qualification report includes the size estimates, earlier candidates, historical failures, test commands and frozen receipt replay instructions. [Earlier experiments and reproduction](TEST_REPORT.md)

## Guard records

The prover and guest timing trees matched across all 303 Rust sources in the four native crates. Their combined SHA-256 was `3244ec6ddfd9535242f0a6bc412ef68d0be9ec25b7afc43a245dff8650dbcc26`. The source digest recorded at build time covers the 269 files in the two instrumented crates, `hashline` and `wide`. The run record also contains the two executable hashes, all 28 public frame hashes and the statement hash. [Build and receipt records](COMPACT_PHASES.json)

| Step | Run ID |
| --- | --- |
| prover-build | `0e0ffceb441e` |
| guest-build | `21e464020999` |
| prove | `a62b83b3bb53` |
| verify | `05157d863698` |
