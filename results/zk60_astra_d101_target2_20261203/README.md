# D101 Target 2 — two-lane J31 stream

Compared with the BAT-optimized baseline, early prover-turn release alone changed throughput by +5.34%. Combining early release with eight shared fork slots changed throughput by +9.40%.

| Setting | Forward gain vs off | Reverse gain vs off | Pooled gain | Baseline spread | Complete GPU union change | Measurement decision |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Part A | +5.46% | +5.22% | +5.34% | 0.68% | -0.84% | KEEP |
| Parts A+B | +8.99% | +9.80% | +9.40% | 0.68% | -0.78% | KEEP |

The predeclared threshold was a pooled proving gain of at least 5% over the off setting, a gain outside the off-setting spread, and positive confirmation in reverse order. The resource limits were 64 GiB RSS and 32 GiB sampled GPU memory. A device command-buffer union increase above 10% without a throughput gain also fails the rule. Gains pool the same number of positions per setting. The within-setting spread is the range divided by the mean of the two rates.

Relative to Part A alone, the eight-slot pool added +3.35% forward and +4.35% in reverse, or +3.85% pooled. The two KEEP/KILL decisions in the table use the switch-off baseline. The incremental comparison quantifies the contribution of the shared pool after early release.

## Primary measurements

| Order | Setting | Queue to last proof (s) | Proved positions/s | First to last proof (positions/s) | Through last check (positions/s) | Mean process cores | Device busy | RSS / GPU peak (GiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | Off | 42.644 | 18.010 | 19.005 | 11.566 | 12.48 | 75.8% | 32.76 / 8.53 |
| 2 | Part A | 40.435 | 18.994 | 20.498 | 11.717 | 13.31 | 82.2% | 32.49 / 9.63 |
| 3 | Parts A+B | 39.125 | 19.629 | 23.977 | 12.196 | 12.71 | 80.0% | 34.17 / 8.79 |
| 4 | Parts A+B | 39.104 | 19.640 | 23.864 | 11.937 | 12.71 | 80.0% | 35.32 / 8.95 |
| 5 | Part A | 40.806 | 18.821 | 20.261 | 11.879 | 13.17 | 83.4% | 32.65 / 9.01 |
| 6 | Off | 42.936 | 17.887 | 18.897 | 11.492 | 12.46 | 76.5% | 32.35 / 8.96 |

Each guarded process proved two warmups and six measured 128-position requests across two persistent lanes with six fork workers per lane. All eight native receipts were reread and verified after frame publication. The primary interval covers 768 positions from steady queue entry through the last proof. First-to-last counts the five subsequent completions (640 positions). Through-last-check includes verification of the six measured receipts.

## Scheduling evidence

| Order | Setting | Released join overlapping other lane’s fork phase (s) | Concurrent lane turn wall (s) | Peak active blocks | Acquisitions while two lanes enrolled / total |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Off | 0.000 | 0.000 | 0 | 0 / 0 |
| 2 | Part A | 2.700 | 0.000 | 0 | 0 / 0 |
| 3 | Parts A+B | 1.306 | 22.548 | 8 | 141 / 192 |
| 4 | Parts A+B | 1.155 | 22.070 | 8 | 139 / 192 |
| 5 | Part A | 2.664 | 0.000 | 0 | 0 / 0 |
| 6 | Off | 0.000 | 0.000 | 0 | 0 / 0 |

Join overlap is the union of intersections between a released request’s pre-publication join interval and the other lane’s fork interval. The eight-slot setting caps active block executions. Queued witnesses contribute to the observed memory peaks. A slot acquisition counts as overlapping when two lane scopes are enrolled. A peak above six active blocks demonstrates concurrent execution by both lanes because each lane has at most six workers.

## Correctness and measurement scope

Claude’s integration gate passed the Metal and CPU-only builds and the library and binary suite, with 1,090 tests passed, zero failed and 170 ignored. Sol reviewed the source changes.

The measured integration is `e6d9fc0706` on BAT-optimized parent `0b9d987699`. Each of the three settings matched the same parent on 146 ordered fixed-coin frames and all 15 exact refusal errors and damaged-frame digests, across W16R2, /1, /2, J and J31. The J31 fixed-coin fixture uses six workers and the real acquire/release callbacks. It checks the candidate’s slot count on all 32 blocks. Fresh-coin timing uses the integration’s native two-lane adapter. Four archived Metal observer files record wide encoding, first-fold and commitment command buffers. Both directions use the same executable.

All 48 primary receipts have distinct identifiers. Additional complete device-pair measurements, when needed, retained the six original wall measurements. The machine-readable record includes 4 device-only repeat runs and 0 excluded sequences. Per-run process core-seconds, sampled whole-host CPU and GPU activity, command-buffer union, memory peaks, missing timestamp counts and quiet guard IDs are recorded there.

Measurements cover the public synthetic 32-block, 8B-shaped J31 workload on this Metal host. The trained 3B W16R2, /1, /2 and J selectors supplied the other four correctness controls. Throughput figures apply to this synthetic J31 workload and host.

[Timings and schedule events](STREAM.json) · [Source identities](SOURCES.json) · [Off parity](off-parity.json) · [Part A parity](a-parity.json) · [Parts A+B parity](ab-parity.json) · [Reproduction](reproduce/RUNBOOK.md)
