# Shieldstral 3B classifier proof tests

November 29, 2026 · Results through 23:32 UTC · Development tag `w16b6b-dev-v2` · Apple M3 Ultra

**Revision /2 passed all 1,351 active release tests.** A separately built CPU verifier accepted all 28 frames of a trained proof, and the input owner verified all 52 tokens. The proof occupied **46,175,696 bytes**, leaving **3,824,304 bytes** under the 50 MB target. It took **88.437 s** to generate and **12.190 s** to verify on CPU. The eight release suites had **zero failures and 161 ignored cases**. The follow-up GPU changes have separate test records below. [Exact-commit suite results](REVISION2_INTEGRATION_GATE.json) · [Trained proof and verification records](REVISION2_TRAINED_RESULT.json)

## What was tested

The release ran the installed 26-layer Shieldstral 3B T128 classifier on a public 52-token garden post under its sexual-content policy. The original token sequence and all 52 activation files matched across revisions. A Metal-enabled prover produced the input frame, 26 trained block frames and the output frame. The independent guest derived the expected model identity from its own public export before checking the receipt. It returned `not-flagged`. The owner separately verified every frame and opened the input commitment against token positions 0 through 51. [Qualification procedure and input comparisons](REVISION2_QUALIFICATION_REPORT.md)

The suite ran on commit `a865af8d4d0ce4ce07bafa5a18f2e32ea842379d`. Its 349 native files across six crates matched the qualified sources. The development tag points to merge `e77e6cf4eeb479b6fc3f3631fab609e11239aa47`. For this report, the eight suite totals were recomputed from the saved integration record. The retained /2 archive, CPU executable, canonical statement and each of the 28 frame sizes and SHA-256 digests were checked again. [Integration manifest](REVISION2_INTEGRATION_GATE.json) · [Independent metrics and archive audit](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/TEST_METRICS_RECHECK_20261129.json)

## Native regression results

| Release suite | Passed | Failed | Ignored |
| --- | ---: | ---: | ---: |
| Hashline library and binaries | 1,060 | 0 | 156 |
| Hashline integration | 148 | 0 | 2 |
| Hashline documentation | 5 | 0 | 0 |
| Wide native | 31 | 0 | 0 |
| ZKP core | 88 | 0 | 2 |
| Multiproof | 3 | 0 | 0 |
| Private block kernel | 10 | 0 | 1 |
| Shaped private block kernel | 6 | 0 | 0 |
| **Total** | **1,351** | **0** | **161** |

All 27 original integration test files were retained. The seven additional /2 regression cases covered one-read slot masks, exact parameter wording, opening counts, tower size accounting, distinct revision selectors, packed source words and draw order, and the revision-specific zero-draw rule. The ignored set includes opt-in fixture, heavy proof and benchmark cases. Earlier release totals overlap this run. [Suite counts, test targets and guard records](REVISION2_INTEGRATION_GATE.json) · [Earlier suite history](D84_SPEED_INTEGRATION_REPORT.md)

## End-to-end proof size, time and memory

Each row below represents one trained proof of the same request. Proving and CPU verification are the native operation times. The separate prover-command column includes model setup. Sizes count encoded proof frames in bytes, with 1 MB equal to 1,000,000 bytes.

| Profile and run | Proof bytes | Proving (s) | Prover command (s) | Independent CPU verification (s) |
| --- | ---: | ---: | ---: | ---: |
| W16R2 baseline | 669,561,472 | 11.308 | 46.762 | 6.553 |
| W16B1 baseline | 659,442,304 | 12.423 | 46.641 | 6.080 |
| Original compact /1 qualification | 45,808,552 | 611.750 | 646.706 | 43.452 |
| Compact /1 after the first speed changes | 45,818,184 | 94.625 | 129.645 | 12.214 |
| **Tagged compact /2 qualification** | **46,175,696** | **88.437** | **123.407** | **12.190** |

On this input, /2 used **93.10% fewer proof bytes** than W16R2 and took **7.82 times as long** to prove. Against the optimized /1 run it added 357,512 bytes and used 6.188 fewer proving seconds. CPU verification differed by 0.024 s. Each proof used fresh randomness, which can change path overlap and encoded size. These single runs do not establish a latency distribution. [Baseline measurements](BASELINE_PHASES.json) · [Original /1 qualification](TEST_REPORT.md) · [Intermediate optimization timings](D84_SPEED_INTEGRATION_REPORT.md) · [/2 qualification](REVISION2_TRAINED_RESULT.json)

The /2 public statement added 5,109 bytes. The complete 29-file uncompressed archive was **46,213,120 bytes**. The largest components were the 26 block A/H openings (22,401,056 bytes) and 27 boundary openings (15,499,756 bytes). The guarded prover peaked at **7.43 GiB process RSS** and **3,032 MiB GPU memory**. The CPU verifier peaked at **1.81 GiB process RSS** and took **44.126 s** including setup. Both roles used separately provisioned model files. [Frame census, timings and resource records](REVISION2_TRAINED_RESULT.json)

A second /2 run with per-stage clocks finished at 23:27 UTC. Its 46,137,608-byte proof took 88.726 s to generate and 11.842 s to verify independently on CPU. Block towers used 50.251 proving seconds and A/H source commitments used 26.753 s. The 27 boundaries occupied 15,488,396 bytes and used 0.259 proving seconds. The matched stream measurement will include witness work and a verified receipt for every request. [Detailed timing and resource report](REVISION2_PHASE_REPORT.md)

## Verification, compatibility and refusal tests

| Check | Recorded outcome |
| --- | --- |
| Fresh /2 proof and independent CPU guest | Accepted all 28 frames, re-derived the statement, returned the expected verdict and reported a 97-bit whole-run floor. |
| Same receipt on the Metal-enabled verifier build, GPU disabled | Accepted in 11.856 s. |
| Input owner | Independently verified all stages and bound the 52 original tokens to the verified input. |
| Changed masking-tree path, changed boundary path, oversized opening | The CPU verifier refused each of the three altered full receipts. |
| Crossed /1 and /2 profile selectors | The rebuilt CPU guest refused both wrong-profile combinations. The original frozen /1 guest also refused the /2 receipt. |
| Exact-commit archive compatibility | Both rebuilt executables, with GPU execution disabled, accepted frozen W16R2, /1 and /2 receipts. Each replay covered all 28 frames. |
| File-permission control | Under mask 022 the verifier exercised the intended public-file refusal and private-file acceptance. Under 077 the fixture could not create its intended public file on either the tag or candidate. |

On the identical archived /2 receipt, verification took 12.157 s on the Metal-enabled build with GPU disabled and 12.249 s on the separately rebuilt CPU-only executable. On the original /1 archive the corresponding times were 13.110 and 13.103 s. [Native refusal results](REVISION2_TRAINED_RESULT.json) · [Per-build archive matrix and permission controls](REVISION2_INTEGRATION_GATE.json)

The original /1 qualification also passed 57 scoped regression checks, five tamper suites and three wire-format regression tests. The earlier speed integration recorded two harness issues. A restrictive creation mask and inherited GPU settings interfered with test assumptions, and concurrent outer tests collided on a scratch directory. Controlled runs reproduced the permission outcome on both tag and candidate. The corrected integration run passed 148 cases across all 27 binaries, including the case that launches competing clients. [Original negative controls](TEST_REPORT.md#native-rejection-and-compatibility-tests) · [Failure history and reruns](D84_SPEED_INTEGRATION_REPORT.md#initial-failures-and-recovery)

## Follow-up experiments on the tagged release

| Change | Status at the cutoff | Evidence |
| --- | --- | --- |
| Oracle commitment optimization | **Passed its individual gate.** The first trained block matched the frozen reference at 1, 3 and 8 workers. Its independent CPU guest replayed all three archives. | [Oracle result](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_ORACLE_GATE.json) |
| W3 batching optimization | **Passed its individual gate.** The same first-block and three-archive checks passed. Both optimizations reproduced the 1,626,608-byte reference frame, transcript state and 1,812 transcript draws. | [W3 result](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_W3_GATE.json) |
| A12 GPU source residency | **Passed its individual gate at 23:15:58 UTC.** CPU, Metal at 1/3/8 workers, and forced host tables reproduced the same first trained block. On Metal the candidate recorded 14 resident-data hits, eight device builds and zero host declines per block tested. The actual lease-lifetime test passed. | [A12 run, six cases and device counters](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_A12_GATE.json) |
| BAT Metal batching | **Passed all six steps on the fourth attempt**, guard `e84b403d06a6`, exit 0. Across the two profile revisions, Cargo reported 94 passes and zero failures. All 128 selector cases passed. The Metal and CPU batching outputs matched word for word on both /1 and /2, and both CPU verifiers accepted the tower round trip. | [Corrected run log](../../zk60_agy_b6b_speed_20261129/bat_metal_eq_run.log) · [Failures by attempt, 23:10 UTC](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md) |
| Combined speed changes | Oracle, W3 and A12 composed in both patch orders and typechecked with and without Metal across four affected crates. Two independent extractions of candidate commit `806a0d641` matched its 349-file manifest, with seven changed native files and all 27 original integration tests preserved. The candidate produced a fresh proof in 74.794 s. A separately built CPU verifier accepted it in 11.773 s. The native regression, parity and archived-receipt gates are in progress. | [Package manifest](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/speed_batch2_release/SPEED_D84_2_MANIFEST.json) · [Composition checks](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/SPEED_BATCH2_NO_BAT_REHEARSAL_INPUTS.json) |
| Joint boundary proof (J) | The CPU classifier entry point typechecked. The format checker accepted 28 structural frames and rejected all 118 malformed controls. Its 31,323,492-byte fixture uses an inert proof body. Native J proof size and latency remain unmeasured. | [Classifier typecheck](JOINT_CLASSIFIER_RUN_PREFLIGHT.json) · [Structural census and control inventory](JOINT_RECEIPT_CENSUS_PREFLIGHT.json) |

The three-change candidate’s fresh proof measured 46,161,056 bytes. Prover RSS peaked at 6.88 GiB and GPU memory at 3,655 MiB, compared with 7.43 GiB and 3,032 MiB for the original /2 qualification. Proving took 13.643 fewer seconds on this request. The matched stream test will measure proved tokens per second, CPU and GPU busy shares, and per-request latencies. [Exact candidate measurement](D84_BATCH2_TRAINED_RESULT.json)

The first BAT attempt hit a test-only module path error. The second had three unit failures involving concurrently reset counters. On the third attempt Rust rejected a test closure that returned a value which could not cross worker threads. The updated harness performs the replay and assertions inside the closure. The corrected rerun passed the standalone hardware checks on both revisions at 23:24:30 UTC. It took 509.811 s including compilation. BAT remains outside the three-change speed candidate, whose contents were frozen before this result. [Attempt records and tested patch hashes](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

## What the results establish

The tagged /2 profile met the development size and verification targets on this trained request. Its canonical proof-size ceiling is 47,097,312 bytes. Its conservative accounting gives approximately 97.4885 bits, whose whole-bit floor of 97 clears the project's 95-bit development minimum. Full-verifier privacy, production soundness and latency across inputs and machines remain open. [Qualification and accounting inputs](REVISION2_QUALIFICATION_REPORT.md#source-and-accounting)

Classifier accuracy was evaluated separately. On 855 windows from 56 selected longer posts, evaluating every chunk detected **60 of 61** known-positive policy labels, compared with **54 of 61** on the first chunk. False positives increased from **1 of 63** to **12 of 63** known negatives. One positive violence label remained undetected. The cohort was selected for positive annotations, so the rates describe that cohort. [Selection and per-policy results](../app_multichunk_quality_20261128/README.md)

The frozen /2 archive SHA-256 is `432bf88def2824a95f35e68c5e60d6643859593ae4c610cfa0eb4543f965eba7`. Its retained CPU guest SHA-256 is `e9ec8b5f3cfffdf010c463f740389caf50dfb5f839117b66b13b130200c2d482`. The qualification report gives the guarded replay command and prerequisites. [Reproduce the /2 guest check](REVISION2_QUALIFICATION_REPORT.md#replaying-the-retained-receipt) · [Exact-commit test runner](check_revision2_integration.py)
