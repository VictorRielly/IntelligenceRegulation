# Shieldstral 3B tests of the tiled CPU round and Metal encoder

**November 29, 2026 · Results through 20:30:41 UTC · Apple M3 Ultra**

On the public 52-token garden post, the combined development build generated its proof in **126.018 s**, **286.992 s faster (69.5% less time)** than the Metal encoder alone. The retained CPU verifier accepted all **28 frames and 45,836,416 proof bytes** in **43.727 s**, returned `not-flagged` and reported a 97-bit floor. [Combined clocks, guard records and receipt hashes](D84_COMBINED_RESULT.json) · [Earlier correctness and performance report](MATCHED_PROFILE_REPORT.md)

| Measurement | Original compact /1 | Metal wide encoder | Metal encoder and tiled CPU round |
| --- | ---: | ---: | ---: |
| Native proof generation, s | 548.322 | 413.010 | 126.018 |
| Prover command including setup, s | 583.222 | 447.820 | 161.454 |
| CPU proof verification, s | 42.758 | 43.324 | 43.727 |
| Proof bytes | 45,832,464 | 45,843,992 | 45,836,416 |
| Proof frames | 28 | 28 | 28 |

The proof contains one input endpoint, 26 trained blocks, one output endpoint and all 27 boundaries. Each run used the same policy, text, model and 52 activation planes. All three provers ran on the M3 Ultra with eight configured Rayon workers and W2 at code rate 1/32. Each proof used fresh randomness, so authentication paths and proof byte counts vary. The original compact run used an instrumented CPU verifier. The two Metal runs used the same retained CPU-only executable. [Original compact run](COMPACT_PHASES.json) · [Metal encoder run](../../zk60_agy_b6b_speed_20261129/LEVER1_METAL_PROFILE.json)

## Proving phases

| Seconds across all 26 trained blocks | Original compact /1 | Metal encoder | Metal encoder and tiled round |
| --- | ---: | ---: | ---: |
| Source A tree | 56.774 | 11.795 | 11.743 |
| Source H tree | 65.600 | 13.207 | 13.264 |
| W2 tree | 49.894 | 8.368 | 8.404 |
| First fold | 321.155 | 324.077 | 36.492 |
| First replay and W2 batching | 35.899 | 36.955 | 36.884 |
| Second fold and W3 commitment | 2.869 | 3.482 | 3.425 |
| Replay and W3 batching | 1.579 | 2.213 | 2.212 |
| Third fold and W4 commitment | 0.361 | 0.397 | 0.391 |
| Replay and W4 batching | 0.055 | 0.073 | 0.072 |
| Final masked opening | 0.311 | 0.354 | 0.345 |
| Claim-term rounds within first fold | 304.953 | — | 19.636 |
| Source A including preparation | 57.294 | 12.309 | 12.257 |
| Source H including preparation | 66.576 | 14.152 | 14.217 |
| Slot arguments | 4.720 | 3.754 | 4.546 |
| Mask commitment and opening | 0.087 | 0.096 | 0.102 |

The combined run recorded 182 claim-term rounds and 598 slot intervals. The first fold includes the claim-term rounds. Each source tree is included in the corresponding source commitment. The earlier Metal run did not time the individual claim-term rounds. Replaying the first fold and batching the W2 claims took 36.884 s, or 29.3% of combined native proving time. On the original instrumented CPU verifier, batching W2 claims took 35.228 s, or 82.4% of verification time. The retained guest used in the combined run measured total verification time only. [CPU verifier breakdown](MATCHED_PROFILE_REPORT.md#cpu-guest-verification) [Native phase records](D84_COMBINED_RESULT.json)

## CPU and GPU execution

The Metal backend completed 78 wide encoder calls across 234 chunks, covering 6,106,906,624 field words in 2.012 s. Its fallback count was 0. The slot path recorded 0 resident table hits, 286 host declines and 3,783 Metal sumcheck rounds. The CPU launcher logged the distinct Rayon workers that actually processed at least one tile in each round.

| Rayon workers participating in a round | Rounds |
| ---: | ---: |
| 8 | 182 |

The guarded prover took 162.451 s, peaked at 7.95 GiB RSS and used up to 3,022 MiB of GPU memory. The guarded CPU guest took 74.550 s including setup, with 1.81 GiB peak RSS. Each timing column represents one complete request. [Guard records and executable hashes](D84_COMBINED_RESULT.json)

## Equivalence and verification

The original serial round and the tiled round at one, three and eight workers each produced the same 1,617,200-byte first trained block, full frame digest, transcript state and all 1,812 transcript draws in a fixed-seed test. The combined full proof used ordinary randomness. The separately retained CPU verifier checked the model identity and the public statement, and the size audit parsed all 28 frames. The GPU encoder had also passed a 253,214,720-word arithmetic comparison. [Seeded comparison](../../zk60_sol_20261105_w16r3/TEST_METRICS_RECHECK_20261129_MATCHED.json) · [Combined proof and retained replay](D84_COMBINED_RESULT.json)

The four CPU source files matched the candidate that passed the fixed-seed equivalence test before timing instrumentation. The Metal encoder source was pinned to SHA-256 `d079564bd1c838ab512e6659355f4c90997cfff3498d118314fa94544ae5f5a4`. Cargo resolved every repository dependency inside the detached source tree. [Combined-run driver](combined_speed.py) · [Results collector](combined_speed_results.py)

## Replay of archived receipts on the combined source

A separately built CPU-only executable from the same uninstrumented source accepted both original receipts. Its SHA-256 was `b36cc6f31fe3893cf9a9606cd4c86af5511ce60b35d6fa9ea905c3f62ffcfa47`. The compact archive and its 29 files were matched against the original inventory. The legacy replay rehashed all 28 proof frames. [Compatibility and source hashes](D84_COMBINED_RESULT.json)

| Archived profile | Frames | Proof bytes | Guarded process, s | Run ID |
| --- | ---: | ---: | ---: | --- |
| W16B6B/1 | 28 | 45,808,552 | 74.760 | `6a83f5c43aca` |
| W16R2 | 28 | 669,561,472 | 38.317 | `27e41fa66136` |

## Security checks and earlier profiles

On the same request, W16R2 generated 669,561,472 proof bytes in 11.308 s and verified them in 6.553 s. W16B1 generated 659,442,304 bytes in 12.423 s and verified them in 6.080 s. The combined compact proof was 93.15% smaller than W16R2 and 4,163,584 bytes below the 50,000,000-byte target. Its prover and verifier both took longer than the W16R2 baseline. [Matched baseline results](BASELINE_PHASES.json)

The original compact qualification passed 57/57 scoped security checks, 5/5 native tamper suites and 3/3 wire regressions. The CPU verifier rejected three modified full receipts, a mismatched profile selector and a missing public statement. The input owner opened the commitment against all 52 original tokens. The accounting for the original profile gave a conservative 97.3749 bits against a 95-bit development minimum. These checks apply to the revisions named in the original qualification. [Regression and rejection results](MATCHED_PROFILE_REPORT.md#correctness-and-compatibility) · [Frozen archive, replay procedure and test history](TEST_REPORT.md)

## Separate W2 rate experiment and qualification status

With the Metal encoder and the original CPU round, changing W2 from rate 1/32 to 1/8 reduced native proving time from 413.010 to 405.902 s. The proof grew by 307,256 bytes to 46,151,248 bytes. The matching Metal-capable verifier accepted it with GPU execution disabled. The frozen CPU-only /1 verifier refused it. The three main comparison columns above all use rate 1/32. [Matched rate experiment](../../zk60_agy_b6b_speed_20261129/LEVER2_RATE8_METAL_PROFILE.md)

The selected /2 configuration uses domain depth 18 and 138 W2 queries. Its canonical size ceiling is 47,097,312 bytes and its calculated security floor is 97 bits. At the time of the combined archive replays, the integrated /2 trained proof, separate CPU-only acceptance and cross-revision refusal tests were pending. [Revision /2 inputs and verifier scope](../../zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_QUALIFICATION_INPUTS.json)

The timing comparison covers one request per configuration. It establishes feasibility for this trained model and input. Repeated-run latency, other policies and inputs, the proposed 8B model, production soundness and full-verifier privacy remain unqualified. [Scope and classifier-quality evidence](MATCHED_PROFILE_REPORT.md#scope-of-the-results)
