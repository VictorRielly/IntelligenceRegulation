# D101 throughput after Targets 1, 1b and 2

Trained J proved **26.15 padded positions/s**, with matched raw BF16 inference **137.02× faster**. Synthetic J31 proved **20.04 padded positions/s** on two lanes. The historical trained 8B BF16 run reached 1,611.55 positions/s, an architecture-only ratio of 80.41×.

| Workload and clock | Padded positions | Wall time (s) | Proved positions/s | Raw BF16 positions/s | Raw / proved |
|---|---:|---:|---:|---:|---:|
| Trained J, steady queue to last proof | 6,144 | 234.925 | 26.153 | 3,583.588 | 137.02× |
| Trained J, cold start through last proof | 6,912 | 310.586 | 22.255 | 1,639.422 | 73.67× |
| Trained J, cold start through all CPU checks | 6,912 | 536.437 | 12.885 | 1,639.422 | 127.23× |
| Synthetic J31, steady queue to last proof | 768 | 38.321 | 20.041 | 1,611.548 | 80.41× architecture comparison |
| Synthetic J31, first to last steady proof | 640 | 26.318 | 24.318 | — | — |
| Synthetic J31, steady queue through last check | 768 | 62.212 | 12.345 | — | — |

## What ran

**Trained J.** The classifier processed eight posts in their frozen order, with six warmups followed by 48 timed requests. Each request proved 128 padded positions. The steady wave contained 822 content tokens and achieved 3.50 content tokens/s. The clock starts before both witness writers begin the steady wave. The prover used six lanes with eight threads each and one first-fold slot. An independent CPU verifier used three lanes with four threads each, accepted all 54 receipts and enforced the 97-bit floor. Every verdict matched D86. Each receipt contained 28 frames, with median steady size 31,311,644 bytes. Both cold comparisons use D86’s 54-request cold raw clock. [Trained proof readback](J.json) · [Matched raw 3B measurement](../zk60_astra_20261026/app_small_receipt_20261129/D86_BF16_RESULT.json)

**Synthetic J31.** Two lanes with six fork workers each ran one warmup and three measured requests per lane, with independent native verification of all eight 34-frame receipts. The real scheduling callbacks recorded 192 shared-slot acquisitions and 8 concurrently active slots against a limit of eight in the steady wave. The six measured requests prove synthetic inputs to a 32-block stack. The trained 8B raw run includes embeddings and the language-model head and times 48 token sequences. A matched trained J31 overhead factor requires that trained workload in the proof harness. [Synthetic proof readback](J31.json) · [Trained 8B raw measurement](../zk60_agy_b6b_speed_20261129/d86_8b/D86_MATCHED_8B_V2_RESULT.json)

**Source and admission.** The release snapshot `87cb3e8d2` and the Target 2 stream pin `e6d9fc070` have the same 367-file native inventory, `cfedc536c2fc`. The trained binary uses the two-file resident selector. J31 uses the published command-buffer observer and stream fixture. Both prover launches selected release-before-join and eight shared fork slots. The scheduling callbacks above were measured on J31. The builds and execution evidence are in the [source record](SOURCE.json).

| Arm | Execution guard | Clean samples | Excluded attempts | Peak RSS (GiB) | Peak GPU (GiB) |
|---|---|---:|---:|---:|---:|
| J | `df2fc627ff1d` | 285 | 0 | 116.62 | 7.44 |
| J31 | `939b5affa2e3` | 46 | 0 | 34.66 | 9.28 |

Each throughput is one admitted observation on the shared D86 host. J31 recorded one missing device timestamp in the steady queue-to-last-proof interval. The throughput denominator is elapsed host time. [Reproduction instructions](reproduce/RUNBOOK.md)
