# Shieldstral 3B classifier proof test report

November 29, 2026 · Results through 21:45:18 UTC · Apple M3 Ultra · W16B6B development profile

**All 1,344 active native tests passed.** The release candidate generated a 45,818,184-byte proof in **94.625 s**. A separately built CPU-only verifier accepted all 28 frames in **12.214 s**, returned `not-flagged` and reported a 97-bit development floor. The proof came in 4,181,816 bytes below the 50 MB target. [Candidate results and frame hashes](D84_SPEED_INTEGRATION_GATE.json)

The tests used the installed 26-layer Shieldstral 3B model, its sexual-content policy, and a public 52-token garden post. The prover retokenized the original text and checked the hashes of all 52 activation files. Each receipt covers the input, all 26 trained blocks, the output and all 27 intervening boundaries. The size target counts the encoded proof frames. The public model and verifier are provisioned separately. [Fixture checks](phase_benchmark.py) · [Original qualification](TEST_REPORT.md)

## Proof size and latency

| Same trained request | Prove, s | Prover command with setup, s | CPU verification, s | Proof bytes |
| --- | --- | --- | --- | --- |
| W16R2 baseline | 11.308 | 46.762 | 6.553 | 669,561,472 |
| W16B1 baseline | 12.423 | 46.641 | 6.080 | 659,442,304 |
| Original compact /1, fresh timing | 548.322 | 583.222 | 42.758 | 45,832,464 |
| Compact /1 with Metal encoder | 413.010 | 447.820 | 43.324 | 45,843,992 |
| Metal encoder and parallel first fold | 126.018 | 161.454 | 43.727 | 45,836,416 |
| Release candidate with parallel W2 batching | 94.625 | 129.645 | 12.214 | 45,818,184 |

The candidate used 82.7% less proving time than the original compact timing run and 24.9% less than the preceding optimized run. Its proof was 93.16% smaller than W16R2. The separate public statement added 5,071 bytes for 45,823,255 bytes of file content. W16R2 remained faster on this input. Each row is one fresh proof and one CPU replay on the same host. Independent proof randomness changes the selected authentication paths and byte count. [Baseline timings](BASELINE_PHASES.json) · [Original compact timings](COMPACT_PHASES.json) · [Metal encoder measurements](../../zk60_agy_b6b_speed_20261129/LEVER1_METAL_PROFILE.md) · [Combined run](D84_COMBINED_RESULT.json)

## Native regression tests

| Suite | Passed | Failed | Ignored |
| --- | --- | --- | --- |
| Hashline library and binaries | 1,055 | 0 | 156 |
| Hashline integration | 148 | 0 | 2 |
| Hashline documentation | 5 | 0 | 0 |
| Wide native | 29 | 0 | 0 |
| ZKP core | 88 | 0 | 2 |
| Multiproof | 3 | 0 | 0 |
| Private block kernel | 10 | 0 | 1 |
| Shaped private block kernel | 6 | 0 | 0 |
| **Total** | **1,344** | **0** | **161** |

The 161 ignored cases include opt-in tests requiring separate fixtures, heavier native proof runs and performance benchmarks. All 27 original Hashline integration test files ran unchanged. Three release checks also passed individually for the profile registry, native circuit layout and frozen W16R2 digest. They are already counted above. The backend selector passed 64 cases covering four CPU/Metal/CUDA feature combinations and 16 runtime configurations. CUDA coverage exercised selector logic on the Mac. Hardware proving used Metal. [Gate runner and test names](check_speed_integration.py) · [Selector matrix](speed_selector_check.py)

## Determinism and compatibility

At **one, three and eight workers**, the first trained block had identical bytes, identical transcript state and **1,812 transcript draws**. All three matched the frozen 1,617,200-byte reference block with SHA-256 `24be4ec87b589b8a2c1fbe61923ce5b3d447d4b87c60bbf98515284e55cbe97e`. This test fixed the randomness for one block. Full proofs use ordinary randomness. The 349 files shared by the prover and verifier source builds matched the reviewed manifest at commit `27a9e29943b5ec119b7c6cd22b50290f1cf227ce`. Eleven native paths changed relative to the tagged release. The tested native Git tree is identical at the integration merge `178fb24679dfd867d659504b4caa22b85991f487`. [Seeded comparison procedure](speed_seed_gate.py) · [Reviewed release manifest](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/SPEED_D84_1_MANIFEST.json)

| Archived receipt verifier | Profile | Proof bytes | Frames accepted | Process incl. setup, s | Run |
| --- | --- | --- | --- | --- | --- |
| CPU-only | W16B6B/1 | 45,808,552 | 28 | 45.481 | 2e870de2450e |
| CPU-only | W16R2 | 669,561,472 | 28 | 38.562 | 498c99ca41ec |
| Metal-capable, GPU disabled | W16B6B/1 | 45,808,552 | 28 | 44.646 | 308069b7f3c2 |
| Metal-capable, GPU disabled | W16R2 | 669,561,472 | 28 | 38.044 | 606873ae277a |

On identical archived compact bytes, CPU verification fell from 42.396 s to **12.228 s**, a **3.47×** speedup. The native timer excludes process setup. The archive includes 28 frames and the public statement. [Frozen receipt and archive digest](TRAINED_RESULT.json) · [Earlier replay of the same archive](D84_COMBINED_RESULT.json)

The guarded fresh-proof process took 130.568 s with 7.99 GiB peak RSS and 2,992 MiB peak GPU memory. The separate CPU verification process took 43.873 s with 1.81 GiB peak RSS. Across the 26 trained blocks, the native per-block wall clocks summed to 92.811 s proving and 10.215 s verifying. Each side also reported 598 slot intervals. The release record includes both executable hashes, the 28 frame hashes and the statement hash. [Release evidence](D84_SPEED_INTEGRATION_GATE.json)

## Measured cost of W2 batching

With the Metal encoder and parallel first fold, replaying the first fold and batching its W2 claims took **36.884 s** across all 26 blocks. In the original compact verifier, W2 batching alone took **35.228 s** of 42.758 s spent verifying. [Phase-by-phase timings](D84_COMBINED_REPORT.md) · [Original verifier breakdown](MATCHED_PROFILE_REPORT.md#cpu-guest-verification)

| Timed build of the release candidate | Blocks | First-fold replay, s | W2 batch alone, s | Combined, s |
| --- | --- | --- | --- | --- |
| Metal-enabled prover | 26 | 0.069 | 6.330 | 6.399 |
| CPU-only verifier | 26 | 0.071 | 5.832 | 5.903 |

The prover’s batching step took **6.330 s** across the full request, above the roughly five-second threshold used to consider a Metal implementation. This separate run added timers around the two calls in one source file and generated a fresh proof. Its CPU verifier accepted all 28 frames. [Per-block timings and source hashes](D84_W2_MEASUREMENT.json)

## Initial failures and recovery

The first test runner forced a restrictive file-creation mask. A permission test deliberately requested mode 0644 and received 0600. Both the tagged release and the candidate failed with mask 077 and passed with mask 022. Four public integration targets also expected the GPU selection variable to be absent. The corrected runner used a private scratch directory, mask 022, and cleared the selection overrides. The full library passed on both subsequent runs. [Initial failures and four controlled comparisons](D84_GATE_HARNESS_CONTROLS.json)

One competing-client test then hit an existing timestamp-named fixture directory before opening its journal. All 27 integration binaries were rerun with serial outer test cases. All three cases in the journal target passed, including the test that launches competing child processes. Counting Cargo summaries gives **148 integration passes and two ignored**. The earlier line-by-line count of 146 omitted two successful GPU-cache cases. The archived receipt and independent trace tests ran against recovered, hash-checked inputs. [Run history and retained log hashes](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/TEST_METRICS_RECHECK_20261129.json)

## Prior qualification and scope

On the original compact profile, **57/57** scoped regression checks, **5/5** native tamper suites and **3/3** wire regressions passed. The CPU verifier rejected three altered full receipts, an incorrect selector and a missing public statement. The owner independently opened the input against all 52 tokens. Conservative whole-run accounting gave **97.3749 bits** against the 95-bit development minimum. An independent finite-field rank audit passed 29/29 configurations across three draws each. [Tamper and accounting evidence](MATCHED_PROFILE_REPORT.md#correctness-and-compatibility) · [Original procedure and test history](TEST_REPORT.md)

The tiled batching model passed its Lean build, including a whole-tree build of 4,095 jobs. It proves that the modeled tiled and sequential operations agree under the stated hypotheses. The native seeded-byte comparison above checks the implementation on the trained fixture. The subsequent commitment-model build completed 4,096 jobs. Its theorems cover the first error in a tiled operation, row preparation, column hashing and preserving the salt sequence. [Batching theorems](../../../formal/ZK60Formal/BatKernel.lean) · [Commitment theorems](../../../formal/ZK60Formal/OracleKernel.lean)

Revision /2 passed a detached preflight of 27 native tower checks and 63 classifier checks. Its selected W2 configuration uses rate 1/8, depth 18 and 138 queries. Its calculated frame ceiling is 47,097,312 bytes and its calculated floor is 97 bits. The separate exploratory rate test produced a 46,151,248-byte proof in 405.902 s with the earlier CPU round. Its matching Metal-capable verifier ran with GPU disabled. On integration merge `178fb2467`, the /2 preparation produced the expected six-crate SHA-256 `a06a78b80890cb0f90a0fe665216bbd58df6f1bf8ee15d20ff860b89d49830a4` independently for the prover and CPU guest. The single trained /2 qualification has started. Its proof, CPU-only acceptance and two cross-revision refusals are pending as of this report. [Preflight](REVISION2_PREFLIGHT.json) · [Parameter selection, rate experiment and scope](../../zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_QUALIFICATION_INPUTS.json)

These timing runs cover one public input, one policy and one machine. They establish a reproducible development result for the 3B model. Repeated-run latency, the proposed 8B compact profile, production soundness and privacy of the complete verifier view remain open. In a separate classifier-quality study on 56 selected longer posts, checking every window raised true-positive detections from 54/61 to 60/61 and false positives from 1/63 to 12/63. Those figures apply to that selected cohort. [Classifier-quality study](../app_multichunk_quality_20261128/README.md)

The frozen report includes the commands for rebuilding the original qualification and replaying its archived receipt. The release gate records the tested commit and Cargo features, checksums of the input sources and local fixtures, and the two independent executable builds. [Original reproduction instructions](TEST_REPORT.md#reproduce-the-checks) · [Release gate](check_speed_integration.py)

## Integration results by test binary

All 27 binaries exited successfully. The tagged GPU commitment binary reported zero tests for this build. The Metal commitment binary marked two heavy timing cases as ignored.

| Cargo integration target | Passed | Failed | Ignored |
| --- | --- | --- | --- |
| `cli_claims` | 3 | 0 | 0 |
| `zk60_attention_schedule` | 4 | 0 | 0 |
| `zk60_block_contract` | 9 | 0 | 0 |
| `zk60_cl20_codec` | 6 | 0 | 0 |
| `zk60_endpoint_hash_boundary` | 2 | 0 | 0 |
| `zk60_fable_arith` | 6 | 0 | 0 |
| `zk60_fable_cfs_channel` | 2 | 0 | 0 |
| `zk60_gpu_cache` | 12 | 0 | 0 |
| `zk60_gpu_commit` | 9 | 0 | 0 |
| `zk60_identity_gap` | 5 | 0 | 0 |
| `zk60_mask_rank` | 2 | 0 | 0 |
| `zk60_memory_layout` | 1 | 0 | 0 |
| `zk60_metal_commit` | 8 | 0 | 2 |
| `zk60_model_identity` | 5 | 0 | 0 |
| `zk60_pending_layout` | 4 | 0 | 0 |
| `zk60_phase_profile` | 3 | 0 | 0 |
| `zk60_private_attention` | 4 | 0 | 0 |
| `zk60_private_block` | 4 | 0 | 0 |
| `zk60_private_seam` | 9 | 0 | 0 |
| `zk60_proof_size` | 5 | 0 | 0 |
| `zk60_public_block` | 7 | 0 | 0 |
| `zk60_public_chain` | 12 | 0 | 0 |
| `zk60_public_receipt` | 8 | 0 | 0 |
| `zk60_public_wire` | 8 | 0 | 0 |
| `zk60_sequence_equivalence` | 7 | 0 | 0 |
| `zk60_stable_weight_slots` | 3 | 0 | 0 |
| `zk60_tagged_gpu_commit` | 0 | 0 | 0 |
