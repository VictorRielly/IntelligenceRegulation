# D100 compute study on the Mac

The compact A/H opening accounts for the most proving and verification time in both J profiles. On the trained 3B classifier it took 10.048 s to prove and 10.470 s to check. On the synthetic 8B J31 stack it took 12.409 s to prove and 7.538 s to check. The installed 3B W16R2 profile spent its largest share of prover wall time on block sumcheck and its largest share of prover CPU time on witness sealing.

The two-lane J31 stream proved **15.84 positions/s**, with all eight warm and measured receipts verified. Its **shared six-worker fork turn** limited throughput. One lane held the turn for 46.332 of 48.495 steady seconds (95.5%). A second lane was ready and waiting for it for 25.061 seconds. All 28 fresh receipts across the study passed, and all 516 contention samples across the four accepted windows were clean. [Portable measurements](D100_COMPUTE.json) · [Reproduction commands](reproduce/RUNBOOK.md)

## Serial request medians

The wall and CPU columns include the native work for one request. Metal busy counts the union of device execution intervals within that request. The traced change uses matching control boundaries, including the resident caller for 3B.

| Workload | Side | Native wall (s) | CPU (core-s) | Metal busy (s) | Reference wall (s) | Traced change |
|---|---|---:|---:|---:|---:|---:|
| Trained 3B W16R2 | prove | 6.637 | 19.604 | 2.591 | 6.585 | +0.9% |
| Trained 3B W16R2 | check | 6.328 | 21.014 | 0.000 | 6.316 | +0.3% |
| Trained 3B J | prove | 21.537 | 72.356 | 4.113 | 21.516 | +0.1% |
| Trained 3B J | check | 15.717 | 55.606 | 0.000 | 15.647 | +0.5% |
| Synthetic 8B J31 | prove | 27.924 | 96.654 | 5.329 | 27.837 | +0.3% |
| Synthetic 8B J31 | check | 9.200 | 52.776 | 0.000 | 9.164 | +0.4% |

## J31 stream and binding resource

| J31 stream window | Positions | Wall (s) | Positions/s | Host CPU busy | Process cores | Metal buffer coverage | Whole-device meter |
|---|---:|---:|---:|---:|---:|---:|---:|
| Queue through last proof | 768 | 48.495 | 15.84 | 45.7% | 13.56 | 57.3% | 76.0% |
| First through last completion | 640 | 38.684 | 16.54 | 46.6% | 13.88 | 58.9% | 78.1% |
| Queue through last verification | 768 | 92.385 | 8.31 | 36.3% | 10.71 | 30.1% | 40.2% |

The prover completed six steady requests, each covering 128 positions. The middle row uses the five gaps between the first and last steady completions. The final row includes the time to reread and verify all six receipts. The steady fork phase took a median 7.305 s per request, with another 0.434 s in the join. The two lanes share one fork turn, so these phases set the completion cadence.

GPU execution was the larger measured hardware demand. The 6,806 traced buffers executed for **27.812 s (57.35%)**. The whole-device meter averaged **76.04%**, host CPU busy averaged **45.69%**, and the benchmark process used **657.819 core-s**, or **13.56 of 32 cores** on average. The device meter samples all work on the GPU. The native trace counts the prover's observed command buffers. All counted buffers supplied valid timestamps.

**The first optimization target is the work between GPU submissions during the fork turn.** The trace recorded **15.788 s** with no submitted prover buffer and another **4.895 s** with a submission outstanding and no traced execution. During the 25.061 s when the other lane was waiting for the turn, there were 10.454 s with no traced execution. Serial attribution identifies where to investigate that host work. The J31 A/H opening used 56.285 core-s and only 1.695 s of traced GPU execution inside 12.409 s of wall time. The concurrent trace locates the gaps in the fork turn. Attribution of any particular gap to an individual A/H subroutine requires a further measurement.

The earlier trained 8B BF16 benchmark measured 1,611.55 positions/s. Dividing that rate by 15.84 gives **101.76× as an architecture-only comparison**. The numerator used trained weights and 48 measured token requests. The denominator used six synthetic D90 activation requests and excludes the embedding and language-model head. A matched trained J31 overhead factor remains open. [Trained D86 benchmark](../zk60_agy_b6b_speed_20261129/d86_8b/D86_8B_STAGE3_V2_MATCHED_RESULT.md)

## Ranked serial phases

Each column independently ranks the median per-request phase total. The JSON includes every phase and native label in all three measured repetitions. 

### 3B W16R2 prover

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block sumcheck 2.307 | Witness sealing 8.135 | Block sumcheck 1.494 |
| 2 | Witness sealing 1.554 | Block A row preparation 3.198 | Block A/H commitment 0.611 |
| 3 | Block A/H commitment 0.954 | Block sumcheck 2.800 | Witness sealing 0.312 |

### 3B W16R2 verifier

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block sumcheck 1.778 | Block sumcheck 5.610 | 0 (CPU-only) |
| 2 | Verifier preflight and input-frame setup 1.297 | Verifier preflight and input-frame setup 5.112 | — |
| 3 | Block load and identity checks 1.191 | Block load and identity checks 4.690 | — |

### 3B J prover

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block A/H opening and authentication 10.048 | Block A/H opening and authentication 45.357 | Block sumcheck 1.520 |
| 2 | Block A/H commitment 6.184 | Block A/H commitment 9.735 | Block A/H opening and authentication 1.358 |
| 3 | Block sumcheck 2.343 | Witness sealing 7.533 | Block A/H commitment 0.904 |

### 3B J verifier

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block A/H opening and authentication 10.470 | Block A/H opening and authentication 37.144 | 0 (CPU-only) |
| 2 | Block sumcheck 1.771 | Block sumcheck 5.603 | — |
| 3 | Verifier preflight and input-frame setup 1.303 | Verifier preflight and input-frame setup 5.120 | — |

### 8B J31 prover

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block A/H opening and authentication 12.409 | Block A/H opening and authentication 56.285 | Block sumcheck 2.101 |
| 2 | Block A/H commitment 7.840 | Block A/H commitment 12.292 | Block A/H opening and authentication 1.695 |
| 3 | Block sumcheck 3.683 | Witness sealing 9.334 | Block A/H commitment 1.133 |

### 8B J31 verifier

The Metal-enabled verifier recorded zero device intervals.

| Rank | Wall, s | CPU, core-s | GPU busy, s |
|---:|---|---|---|
| 1 | Block A/H opening and authentication 7.538 | Block A/H opening and authentication 45.210 | — |
| 2 | Block sumcheck 0.998 | Block sumcheck 4.754 | — |
| 3 | Block setup and transcript 0.141 | Block setup and transcript 0.966 | — |

## Workloads and accounting

The trained 3B classifiers used the same 52-token public garden input, the same 26 trained blocks, and a T128 proof. The native prover loaded the installed export. A separate CPU-only binary loaded the public verifier kit and checked the receipt against the expected trained statement, the content, and its owner decommitment. The clock covers the native request from entry through return, including its internal witness sealing. Python activation generation and resident startup are outside that clock.

The J31 test uses the public D90 synthetic 32-block fixture at Llama-3-8B dimensions and T128. Each request constructs its 32 witnesses, endpoint owners and fresh proof, writes all 34 frames, and verifies the frames read back from disk. The verifier shares the Metal-enabled process with the prover. Each check records its receipt identity, frame count and bytes. The J31 publication interval includes writing the receipt and, in the serial diagnostic build, emitting per-fork timing events. The reference and diagnostic series use the same input by request ordinal.

Each diagnostic series discards one warmup and reports three repetitions. The 3B classifiers process one request at a time with eight prover lane threads and four verifier lane threads. J31 uses one fork worker for attribution. The reference 3B series has one measured request after warmup, and the J31 reference has three. The reported instrumentation difference compares the same request boundaries and provides a descriptive control for the trace cost.

The host is an Apple M3 Ultra with 32 logical CPUs, 80 GPU cores and 256 GiB of unified memory. Every native observation records Mach absolute time and process CPU time. The latter includes all threads in the process. For a serial request, each interval belongs to the shortest enclosing observed phase. Nested scopes therefore consume their share of a broader native phase once. GPU busy time is the chronological union of command-buffer execution intervals clipped to each wall interval. It can overlap host work. The independent whole-device utilization sample covers all applications and uses a different measurement method. The portable results retain the original native labels, individual samples, grouped medians, independently sorted rankings and explicit residuals. The three resource totals reconcile to the enclosing clocks per repetition. Componentwise medians can sum to a slightly different value from the median total.

On the 3B verifier, the preflight interval ends at entry to the input token circuit. The native stage-shape timer also reports the time spent rechecking the block identities within that interval. For J, the intervals between the preceding token or compact opening and the next block's transcript include the trailer, block identity checks, frame decode and transcript initialization. For J31, separate fork clocks cover preflight, boundary commitment, workers, join, frame decode and external endpoint checks.

## Receipt compatibility

Timing uses fresh OS randomness. Separate test-only runs held the coins fixed and compared the length and SHA-256 of every ordered frame on both native builds. The trained controls used the existing fixed-coin classifier caller on the garden fixture. The J31 control read all frames after successful native verification. The W16R2 frames totaled 669,561,472 bytes across 28 frames, J totaled 31,315,188 across 28, and J31 totaled 38,401,636 across 34. Every frame matched. The diagnostic observers were enabled on the instrumented arm. The independent fresh-coin W16R2 receipts also all verified at the same size.

## Earlier measurements

- Batch 6 measured one W16R2 8B-shaped block at 268 ms median prover-core wall and 93.482 ms of GPU execution over seven warm passes. Its A/H commitments, helper inverses, and sumcheck slots guided the phase selection for this study. [Batch 6 metrics](../zk60_h132_batched_forward_20261116/BATCH6_HEAD_PROFILE_METRICS.json)
- Batch 7 measured prover command buffers executing for 68.1% of the original single-request prove call and 69–71% in the reported concurrent cases. That window excluded sealing and used the earlier proof profile. [Batch 7 phase analysis](../zk60_claude_review_20261116/STREAM_GPU_PHASES.md)
- The earlier installed 3B stream reached 50.55 proved positions/s. The matched Batch 4 J stream improved from 18.35 to 23.97 positions/s across the two measured legs per build, with all 216 receipts verified. Both experiments included a fresh external activation writer and served concurrent requests. [Installed stream](../zk60_astra_20261026/app_small_receipt_20261129/D65_MATCHED_STREAM.json) · [J stream](../zk60_astra_d89_20261202/J_STREAM_TIMING.json)
- The matched D90 J31 six-worker prove call went from 10.168 to 7.509 seconds following Batch 4. That timer enclosed only the prove call. The stream here also includes queueing, witness creation and frame publication. [Matched J31 wall](../zk60_astra_d89_20261202/J31_PROVING_WALL.json)

## Guard and source records

| Timing window | Guard | Clean samples | Peak sampled process RSS (GiB) |
|---|---|---:|---:|
| Trained 3B W16R2 | `cf81e51466fd` | 106 | 16.82 |
| Trained 3B J | `f7eff6d46698` | 184 | 19.43 |
| Synthetic 8B J31 serial | `b280a2e56f31` | 160 | 14.49 |
| Synthetic 8B J31 stream | `839f56b51f11` | 66 | 34.77 |

The native baseline was `07b1fefac36408d5a42721d4c09207073bdcb5cb`, with native tree `f066328a64d3b062b705e45040765378c58968eb`. The JSON records the builds, all four timing admissions, parity guards `74388f94c4d2` and `b5419e10d295`, binary identities, source inventories and raw trace digests. The first W16R2 attempt (`1bb44b2be1bf`) stopped at a pre-verification statement path and supplied no measurements to the report. Reconstructing the six archived source trees from the pinned Git archive and recapturing their patches reproduced their byte inventories. [Study plan](../../docs/zkmatrix-poc/ZK60_D100_COMPUTE_STUDY_PLAN.md) · [Source manifest](reproduce/patches/manifest.json)
