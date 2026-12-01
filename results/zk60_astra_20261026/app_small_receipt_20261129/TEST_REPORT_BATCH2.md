# Shieldstral 3B classifier proof test report

Results through November 29, 2026, 23:50 UTC · Apple M3 Ultra · Development profile W16B6B revision /2

**The tagged release passed 1,351 native tests. The three-change candidate passed 1,352. Both had zero failures.** A fresh proof from the candidate occupied **46,161,056 bytes**, and a separately built CPU verifier accepted the `not-flagged` verdict. On the same trained input the candidate proved 13.643 seconds faster than the tagged release and used 623 MiB more peak GPU memory. Each timing is a single observation. [Tagged qualification](REVISION2_QUALIFICATION_REPORT.md) · [Candidate suite evidence](D84_BATCH2_NATIVE_SUITES.json) · [Candidate proof and resource measurements](D84_BATCH2_TRAINED_RESULT.json)

## Scope and fixtures

The candidate at commit `806a0d64124d854cf018e0e58009fd701baf4ec3` combines three changes to the prover. They optimize oracle commitments, batch work in W3, and keep A12 tables on the GPU. Two independent extractions matched the same 349-file source inventory across six native crates. Seven native files changed, and all 27 original integration test files matched the tagged sources byte for byte. The separately tested BAT change is outside this commit. [Candidate source manifest](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/speed_batch2_release/SPEED_D84_2_MANIFEST.json) · [Exact-commit runner](check_speed_batch2.py)

The shared end-to-end fixture is a public 52-token garden post, classified under the sexual-content policy by the 26-layer Shieldstral 3B model at context length 128. The input token sequence and the full 52-file activation inventory were checked against the original fixture. A Metal-enabled prover produced the input frame, 26 block frames and the output frame using fresh randomness. The CPU-only verifier used its own model export. [Fixture digests and verifier result](D84_BATCH2_TRAINED_RESULT.json)

## Regression suites

| Native release suite | Tagged passed | Tagged ignored | Candidate passed | Candidate ignored |
| --- | ---: | ---: | ---: | ---: |
| Hashline library and binaries | 1,060 | 156 | 1,060 | 157 |
| Hashline integration, 27 binaries | 148 | 2 | 148 | 2 |
| Hashline documentation | 5 | 0 | 5 | 0 |
| Wide native | 31 | 0 | 31 | 0 |
| ZKP core | 88 | 2 | 89 | 2 |
| Multiproof | 3 | 0 | 3 | 0 |
| Private block kernel | 10 | 1 | 10 | 1 |
| Shaped private block kernel | 6 | 0 | 6 | 0 |
| **Total** | **1,351** | **161** | **1,352** | **162** |

Every suite exited successfully on both versions. The two columns of passes overlap. The candidate totals were independently recomputed from every Cargo result group. The extra ZKP core test checks that the lowest failing tile is reported consistently across worker counts. Ignored cases include opt-in hardware, large fixture and benchmark tests. The additional ignored A12 lease test also has a passing isolated hardware run. Four named candidate checks confirmed the legacy golden digest, native layout, profile selection and approved /2 parameter wording. [Candidate totals, log digests and run IDs](D84_BATCH2_NATIVE_SUITES.json) · [Tagged suite results](REVISION2_INTEGRATION_GATE.json) · [Isolated A12 test](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_A12_GATE.json)

## End-to-end results

| One trained request | Proof bytes | Native proving | Prover command including setup | Independent CPU verification |
| --- | ---: | ---: | ---: | ---: |
| Installed W16R2 | 669,561,472 | 11.308 s | 46.762 s | 6.553 s |
| W16B1 | 659,442,304 | 12.423 s | 46.641 s | 6.080 s |
| Compact /1, original | 45,808,552 | 611.750 s | 646.706 s | 43.452 s |
| Compact /1, first speed changes | 45,818,184 | 94.625 s | 129.645 s | 12.214 s |
| **Tagged compact /2** | **46,175,696** | **88.437 s** | **123.407 s** | **12.190 s** |
| **Three-change /2 candidate** | **46,161,056** | **74.794 s** | **111.182 s** | **11.773 s** |

The candidate finished 3,838,944 bytes below the 50 MB development target. Native proving time fell 15.4% against the tagged run. Peak prover process memory fell from 7.43 to 6.88 GiB, while peak GPU memory rose from 3,032 to 3,655 MiB. The candidate CPU verifier peaked at 1.81 GiB. Both receipts reported a 97-bit whole-run floor under the project's development accounting. Fresh proof randomness affects encoded size, and repeated timings are needed to characterize variance. [Baseline measurements](BASELINE_PHASES.json) · [Original compact tests](TEST_REPORT.md) · [First speed integration](D84_SPEED_INTEGRATION_REPORT.md) · [Tagged proof](REVISION2_TRAINED_RESULT.json) · [Candidate proof](D84_BATCH2_TRAINED_RESULT.json)

A second tagged /2 run measured where time went. Its proof took 88.726 seconds to generate and 11.842 seconds to check. Block tower operations used 50.251 proving seconds, and commitments to the A and H sources used 26.753 seconds. The 27 boundary openings occupied 15,488,396 bytes and took 0.259 proving seconds. [Stage timings and resource peaks](REVISION2_PHASE_REPORT.md)

## Verification and negative controls

| Area | Result and scope |
| --- | --- |
| Tagged /2 input ownership | The input owner independently verified all frames and opened the commitment against each of the original 52 token positions. |
| Tagged /2 tampering | The CPU verifier rejected a changed masking-tree path, a changed boundary path and an oversized opening. |
| Wrong profile | The original /1 guest rejected a /2 receipt. The rebuilt CPU guest rejected both directions of the /1 and /2 selector mismatch. |
| Archived receipts on the tag | Both feature builds accepted the frozen W16R2, compact /1 and compact /2 archives, with GPU execution disabled. Each archive contained 28 frames. |
| Candidate file permissions | Under creation mask 022, the verifier rejected the public file and accepted the private one. Mask 077 reproduced the tagged fixture failure because it made the intended public file private. |
| Fresh candidate receipt | The separately rebuilt CPU-only guest accepted the complete 28-frame request, the selected trained identity and the expected verdict. The canonical statement and physical frame sizes and digests were checked separately. |

The earlier /1 qualification also exercised five tamper suites and three wire-format regression tests. An earlier integration run exposed permission and scratch-directory assumptions in the harness. The corrected run passed all 148 cases across the 27 integration binaries. [Tagged native refusal results](REVISION2_TRAINED_RESULT.json) · [Original /1 controls](TEST_REPORT.md#native-rejection-and-compatibility-tests) · [Harness failures and reruns](D84_SPEED_INTEGRATION_REPORT.md#initial-failures-and-recovery) · [Candidate tests](D84_BATCH2_NATIVE_SUITES.json)

### Candidate archive compatibility

All six replays passed. GPU execution was disabled on both independently rebuilt executables. Each accepted all 28 frames of each archive. The replay helper recorded a native verification time for each compact archive and a verified-frame count for the installed W16R2 archive. [Results by binary, archive identity and run ID](D84_BATCH2_ARCHIVE_REPLAYS.json)

| Candidate verifier | Installed W16R2, 669,561,472 bytes | Compact /1, 45,808,552 bytes | Tagged /2, 46,175,696 bytes |
| --- | --- | ---: | ---: |
| Metal-enabled build, GPU disabled | Accepted | 12.872 s | 11.525 s |
| CPU-only build | Accepted | 12.170 s | 12.497 s |

## Additional hardware and format tests

| Change | What was demonstrated |
| --- | --- |
| Oracle and W3, tested individually | Each reproduced the frozen 1,626,608-byte first trained block, transcript state and 1,812 draws at 1, 3 and 8 workers. The CPU guests replayed all three archived profiles. [Oracle](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_ORACLE_GATE.json) · [W3](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_W3_GATE.json) |
| A12, tested individually | Six first-block configurations agreed, including real Metal and forced host tables. The hardware run observed eight device table builds, 14 resident hits and zero declines per block tested. The instrumented lifetime test passed. [A12 test results](../../zk60_sol_20261105_w16r3/b6b/classifier/d84/EXACT_V2_A12_GATE.json) |
| BAT Metal batching | All six steps passed on the fourth attempt. Cargo recorded 94 passes and zero failures across /1 and /2. All 128 selector cases passed. Both revisions matched CPU batching word for word and passed CPU verification of the tower round trip. Earlier attempts exposed a test module path error, concurrent counter resets, and a test return value that could not cross worker threads. [Successful hardware run](../../zk60_agy_b6b_speed_20261129/bat_metal_eq_run.log) · [Attempt history](TEST_REPORT_REVISION2.md#follow-up-experiments-on-the-tagged-release) |
| Joint boundary proof experiment | The classifier entry point typechecked. The format checker accepted 28 structural frames and rejected 118 malformed controls. The 31,323,492-byte synthetic fixture contains an inert proof body. A native proof measurement is outstanding. [Typecheck](JOINT_CLASSIFIER_RUN_PREFLIGHT.json) · [Format checks](JOINT_RECEIPT_CENSUS_PREFLIGHT.json) |

## Classifier quality

On a separate selected cohort of 56 longer posts covering 855 windows, the classifier detected **60 of 61** known-positive policy labels when it evaluated every chunk, compared with **54 of 61** on the first chunk. False positives rose from **1 of 63** known negatives to **12 of 63**. One positive violence label was missed. The study selected posts for positive annotations, which limits conclusions about prevalence or accuracy in deployment. [Cohort selection, counts and per-policy results](../app_multichunk_quality_20261128/README.md)

## Qualification status

The tagged development release has completed its recorded qualification. The three-change candidate has passed the eight suites, its fresh trained proof check and all six archive replays. At the cutoff, its full 26-block reproducibility and GPU failure checks were still in progress. These compare worker counts 1, 3 and 8, Metal execution, and recovery from a forced GPU upload failure. The required-GPU test also checks that the ordinary publisher cleans up after the forced failure. [Exact-commit procedure](check_speed_batch2.py) · [Deterministic and failure controls](batch2_trained_controls.py)

The single-request timings do not establish sustained throughput or the ratio of unproved inference speed to proved speed. The matched stream has 6 warm and 48 timed requests over eight posts, with a fresh witness and independently checked receipt per arrival. The 110 proved tokens/s project target applies to a private 8B model on one GPU. The measurements here use a 3B development classifier. Production soundness and full-verifier privacy remain open. [Stream measurement protocol](d65_stream.py) · [Throughput target](../../../docs/zkmatrix-poc/ZK60_THROUGHPUT_TARGET.md) · [Qualification scope](REVISION2_QUALIFICATION_REPORT.md)
