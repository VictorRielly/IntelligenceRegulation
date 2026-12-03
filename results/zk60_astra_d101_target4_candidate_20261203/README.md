# Target 4 bounded first-fold equality cache

**Recommend KILL under the registered whole-proof criterion.** On trained J, the instrumented whole prover took **327 and 400 ms longer** in the forward and reverse comparisons, against a **90 ms** within-build spread. The ordinary release prover stayed within its 159 ms spread in both orders. The round-time target passed on J and J31, and the two-lane serving comparison passed. The evidence supports a faster first fold and smaller Metal allocations. The conflicting trained J clocks leave a whole-prover improvement unestablished. [Registered plan and exact source pin](SOURCE.json) · [Paired decision metrics](COMPARISON.json)

## What changed on real proofs

The candidate caches low equality factors for groups of terms sharing the same eight-coordinate suffix. The exact shader marked **20,672 workgroups in every one of seven rounds** on every eligible block. Each of the three 26-block profiles (`/1`, `/2`, trained J) recorded **3,762,304** cached workgroups. The 32-block synthetic J31 recorded **4,630,528**. W16R2 recorded zero. The four five-profile comparisons each reproduced **146 ordered proof frames**, accepted all five intact proofs, and reproduced **15 exact damaged-frame digests and verifier errors**. The separate marker build, allocation observers and ordinary production candidate all passed. [Runtime activation](ACTIVATION.json) · [Ordinary parity](PARITY.json) · [Marker parity](ACTIVATION_PARITY.json) · [Parent allocation parity](PARENT_ALLOCATION_PARITY.json) · [Candidate allocation parity](CANDIDATE_ALLOCATION_PARITY.json)

Every one of the 110 compact blocks selected 14 suffix groups and built 3,584 table entries (57,344 B). Retained coordinates consumed another 6,112 B. The candidate’s four logical buffers totaled **3,145,120 B**, leaving **608 B** under the 3 MiB logical cap. Metal reported **3,179,712 B** actually allocated, **33,984 B** above 3 MiB and **360,448 B less** than the parent per live session. The production planner and flattening clock totaled 24.15 ms across the 26 J blocks and 29.57 ms across the 32 J31 blocks in the allocation diagnostic. [Per-block Metal readback](METAL_ALLOCATION.json) · [First-parent census](../zk60_astra_d101_target4_20261203/README.md)

| Metal buffer | Parent length (B) | Candidate length (B) | Parent allocated (B) | Candidate allocated (B) |
|---|---:|---:|---:|---:|
| Tile descriptors | 1,540,224 | 1,540,224 | 1,556,480 | 1,556,480 |
| Round partials | 1,540,224 | 1,540,224 | 1,556,480 | 1,556,480 |
| Coordinates and tables | 410,960 | 63,456 | 425,984 | 65,536 |
| Row weights | 1,216 | 1,216 | 1,216 | 1,216 |
| **Total** | **3,492,624** | **3,145,120** | **3,540,160** | **3,179,712** |

## Serial first fold and whole proof

Each profile ran parent, candidate, candidate, parent. Each cell gives the forward and reverse comparisons. A positive saving means less elapsed time on the candidate. Spread is the larger absolute difference between the two parent windows and the two candidate windows for that metric. Each instrumented window used a warmup plus three measured proofs and independent verification. The trained release reference used a warmup and one measured request per window. Serial J31 used a warmup and three measured requests on both binaries. Component medians can correspond to different requests. [Trained J runs](J.json) · [Serial J31 runs](J31.json) · [Negative control](W16R2.json)

| Profile and clock | Parent (ms) | Candidate (ms) | Saving (ms) | Spread (ms) |
|---|---:|---:|---:|---:|
| J, begin | 902.8 / 911.4 | 916.8 / 931.0 | -14.0 / -19.6 | 14.1 |
| J, seven rounds | 1838.1 / 1846.0 | 1647.2 / 1654.1 | 190.9 / 191.9 | 7.9 |
| J, finish | 45.3 / 42.7 | 47.5 / 39.8 | -2.2 / 2.9 | 7.6 |
| J, full first fold | 2783.0 / 2801.4 | 2617.5 / 2629.3 | 165.5 / 172.1 | 18.4 |
| J, ordinary whole prove | 17869.8 / 17877.8 | 17888.7 / 17729.4 | -18.9 / 148.4 | 159.3 |
| J, instrumented whole prove | 17978.4 / 17995.2 | 18305.5 / 18395.5 | -327.1 / -400.4 | 90.0 |
| J31, begin | 1134.7 / 1124.7 | 1143.8 / 1138.2 | -9.1 / -13.5 | 10.0 |
| J31, seven rounds | 2481.1 / 2453.2 | 2164.1 / 2186.8 | 317.1 / 266.4 | 27.9 |
| J31, finish | 59.5 / 58.1 | 56.4 / 54.8 | 3.1 / 3.4 | 1.6 |
| J31, full first fold | 3680.8 / 3640.9 | 3367.5 / 3386.6 | 313.3 / 254.3 | 40.0 |
| J31, ordinary whole prove | 23799.7 / 23974.7 | 23772.0 / 23562.9 | 27.8 / 411.8 | 209.1 |
| J31, instrumented whole prove | 24023.5 / 23913.0 | 23888.2 / 23754.5 | 135.3 / 158.5 | 133.7 |
| W16R2, ordinary whole prove | 6652.5 / 6608.4 | 6602.6 / 6526.5 | 49.9 / 81.8 | 76.1 |
| W16R2, instrumented whole prove | 6685.8 / 6642.6 | 6688.4 / 6675.6 | -2.6 / -33.0 | 43.1 |

The paired seven-round savings exceeded 100 ms and their own spread in all four compact comparisons. Candidate begin time rose by 9–20 ms per request across profiles and orders. The full first fold still improved in every compact comparison. W16R2 had zero compact first-fold calls and zero compact permit time throughout.

In trained J the instrumented A/H commitment phase took **473.07 and 538.92 ms longer**, against a 52.00 ms spread. The H commitment took 262.35 and 253.13 ms longer. The A commitment took 211.82 and 268.36 ms longer. These are observed clocks on an earlier proof phase. Their causal connection to the later cache remains unresolved. J31’s instrumented whole prover improved by 135.28 and 158.49 ms. [Whole-proof phase comparisons](WHOLE_PROVE_PHASES.json)

## Two-lane serving

Each window used two lanes, six fork workers per lane, release-before-join and eight shared fork slots. Every steady wave recorded all 192 slot acquisitions with a peak of eight. Each arm proved and checked two warmup and six measured 128-position requests. Both queue-based serving clocks improved in both orders. The reverse queue-to-last-proof gain and both verification gains were within their respective spreads. The candidate forward run had one missing GPU timestamp. The elapsed host clocks and native receipt checks used for the serving comparison were complete. [Stream readback and scheduler events](STREAM.json)

| Two-lane window | Parent (positions/s) | Candidate (positions/s) | Throughput change |
|---|---:|---:|---:|
| Queue to last proof | 19.397 / 19.313 | 19.573 / 19.403 | +0.90% / +0.47% |
| First to last proof | 23.503 / 23.774 | 23.693 / 23.815 | +0.81% / +0.17% |
| Queue through last verification | 12.140 / 12.079 | 12.166 / 12.104 | +0.22% / +0.20% |

| Two-lane window | Parent (s) | Candidate (s) | Saving (s) | Spread (s) |
|---|---:|---:|---:|---:|
| Queue to last proof | 39.593 / 39.766 | 39.238 / 39.581 | 0.354 / 0.185 | 0.343 |
| First to last proof | 27.230 / 26.920 | 27.013 / 26.873 | 0.218 / 0.046 | 0.311 |
| Queue through last verification | 63.264 / 63.580 | 63.126 / 63.452 | 0.138 / 0.128 | 0.325 |

The permit observer measured time waiting for the first-fold slot and time holding it, per steady request. Both fell beyond their within-build spreads in both orders. [Paired permit and resource data](COMPARISON.json)

| Stream, per steady request | Parent (s) | Candidate (s) | Saving (s) | Spread (s) |
|---|---:|---:|---:|---:|
| First-fold permit wait | 1.2933 / 1.2635 | 1.1948 / 1.1596 | 0.0985 / 0.1039 | 0.0352 |
| First-fold permit hold | 4.5698 / 4.5880 | 4.3905 / 4.4325 | 0.1793 / 0.1555 | 0.0420 |

## Resource use and provenance

Each timing window used the same 64 GiB RSS and 32 GiB GPU caps. Peak GPU here is the larger of the guard high-water mark and the sampled whole-device allocation. The four-buffer table above reports the individual Metal allocations inside one compact first-fold session.

| Peak resource | Parent (GiB) | Candidate (GiB) | Saving (GiB) | Spread (GiB) |
|---|---:|---:|---:|---:|
| J, process RSS | 19.120 / 19.150 | 19.020 / 19.120 | 0.100 / 0.030 | 0.100 |
| J, whole-device allocation | 6.119 / 5.593 | 5.594 / 5.593 | 0.525 / 0.000 | 0.526 |
| J31, process RSS | 14.510 / 14.540 | 14.510 / 14.530 | 0.000 / 0.010 | 0.030 |
| J31, whole-device allocation | 6.149 / 5.618 | 5.617 / 6.163 | 0.532 / -0.546 | 0.546 |
| W16R2, process RSS | 16.740 / 16.760 | 16.700 / 16.720 | 0.040 / 0.040 | 0.020 |
| W16R2, whole-device allocation | 6.078 / 5.703 | 5.556 / 6.573 | 0.522 / -0.870 | 1.017 |
| STREAM, process RSS | 34.770 / 35.130 | 34.530 / 34.730 | 0.240 / 0.400 | 0.360 |
| STREAM, whole-device allocation | 9.873 / 10.787 | 9.440 / 9.324 | 0.433 / 1.463 | 0.914 |

Across timing, **16 admitted guards**, **1,716 uncontested samples** and **112 verified receipts** covered 48 distinct trained statements and 64 distinct synthetic receipt inventories. One W16R2 attempt was excluded after outside CPU reached 331.2% of one core against the 320% limit. Its replacement ran before the reverse parent. Claude reported light Git staging after the J31 serial reservation notice, before its start. All four serial J31 runs passed quiet admission and the in-run checks. [Guard and reservation records](SOURCE.json)

Candidate integration `525e794f8176` was compared with its exact first parent `932d6a828d7e`. The integrated suite passed 1,093 tests, with 170 ignored, and the wide/native suite passed 39 tests at each of one, three and eight threads. Antigravity accepted the independent source audit. The timing binaries used equal observation points on both arms. Each ordinary reference used the resident release selector. Shader markers and the allocation-only observation were confined to the fixed-coin controls. [Gate record](reproduce/GATE.json) · [Reproduce the measurements](reproduce/RUNBOOK.md)
