# Shieldstral 3B stream results with the BF16 inference baseline

**Raw BF16 inference ran 411.61× as fast as compact /2 and 70.89× as fast as installed W16R2** over the 48 steady-state requests. At 3B, the compact profile reaches the project's 10× too-slow threshold.

Measured on the Apple M3 Ultra through 2026-11-30T01:11:15Z. The proof engine ran commit `806a0d64124d854cf018e0e58009fd701baf4ec3` with the two-file resident profile selector. The raw comparison used mlx-lm 0.29.1 and the original Shieldstral weights at BF16. The proof profiles use the registered integer export. The comparison covers eight public posts under the sexual-content policy at 128 padded positions per arrival. Both executables use the complete native tree of merge `d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8`.

## Matched throughput

The six warm arrivals and 48 timed arrivals cover 6,912 padded positions and 927 content tokens. Each proof profile generated 54 fresh witnesses and receipts. A separate CPU-only verifier checked every receipt and input opening. The steady window covers 6,144 padded positions and 822 content tokens. The cold-service clock starts before tokenization and initialization. It ends at the last completed proof or raw inference output. The through-verification column includes the subsequent verification of every receipt.

| Engine or proof profile | Amortized positions/s | Steady positions/s | Amortized content tokens/s | Positions/s through all checks |
| --- | ---: | ---: | ---: | ---: |
| Raw BF16 inference | 1639.42 | 3583.59 | 219.87 | — |
| Installed W16R2 | 37.35 | 50.55 | 5.01 | 20.36 |
| Compact /2 | 8.20 | 8.71 | 1.10 | 5.85 |

## Inference overhead

The factor is raw inference throughput divided by proved throughput on the same workload and clock. The project targets 1×, treats 5× as a concern and 10× as too slow. Its 110 proved positions/s absolute target is for a private 8B model on one GPU. These measurements concern the 3B development classifier.

| Proof profile | Amortized factor | Steady factor | Factor through all checks |
| --- | ---: | ---: | ---: |
| Installed W16R2 | 43.89× | 70.89× | 80.52× |
| Compact /2 | 199.94× | 411.61× | 280.03× |

## Request latency and proof size

All 48 timed arrivals entered as one wave. Arrival-to-proof latency includes waiting for witness writers and prover lanes. Native service time starts when a prover lane takes the request. Verification began after the complete proof stream.

| Proof profile | Arrival to proof p50 / p95 | Proving service p50 / p95 | Arrival to verified p50 / p95 | Median proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Installed W16R2 | 67.52 / 119.08 s | 13.82 / 18.00 s | 225.86 / 275.01 s | 669,561,472 |
| Compact /2 | 403.96 / 702.03 s | 85.81 / 93.63 s | 917.88 / 1041.68 s | 46,156,172 |

## Machine use

CPU busy is the time-weighted busy fraction across the host's cores. GPU busy uses the device utilization counter. The table shows the amortized window's busy fractions, plus the resource guard's peak process-tree RSS and device memory for the complete arm. Both proof profiles used six prover lanes with eight threads each, two witness writers, and three CPU verification lanes with four threads each. Raw inference used batches of six and held the exclusive compute slot.

| Engine or proof profile | Host CPU busy | GPU busy | Peak RSS (GiB) | Peak GPU memory (MiB) |
| --- | ---: | ---: | ---: | ---: |
| Raw BF16 | 17.7% | 38.6% | 6.64 | 6,103 |
| Installed W16R2 | 41.7% | 66.3% | 101.94 | 18,449 |
| Compact /2 | 78.0% | 42.4% | 131.09 | 7,548 |

## Verification and measurement scope

Both proof profiles agreed on all 54 checked verdicts. All 54 BF16 outputs agreed with a separately run reference on the original model's eight unique inputs. Every raw batch processed all 128 positions, with the language head read at the end of each real prompt. The OS file cache kept its ordinary state. The worker checked model digests after timing. Each row represents one matched stream on this machine.

An earlier warm wave refused all 6 requests before proving. The caller put the private owner directory under the publication parent. Both measured arms restarted from cold service startup after the directory layout was corrected. The excluded attempt produced 0 proofs. Its resource-guard ID was `f248454d2379`.

The first BF16 attempt produced 54 outputs and failed clock validation. The MLX worker used a process-relative clock while its parent used a host clock. The accepted measurement used the shared POSIX monotonic clock in both processes. The excluded guard was `e430a1b51e80`.

[Proof stream records](D65_MATCHED_STREAM.json) · [Raw BF16 measurements](D86_BF16_RESULT.json) · [Factor calculations](D86_3B_OVERHEAD.json) · [Qualification of the measured sources](D84_BATCH2_INTEGRATION_REPORT.md) · [Tagged regression history](TEST_REPORT_REVISION2.md) · [Classifier quality](../app_multichunk_quality_20261128/README.md)
