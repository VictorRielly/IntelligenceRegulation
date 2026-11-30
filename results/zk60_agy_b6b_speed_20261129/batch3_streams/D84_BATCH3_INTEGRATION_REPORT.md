# Shieldstral 3B batch 3 qualification

Commit `944936f35d0db17d9fc10c8076f6634642a54b82` completed eight native suites with 1,361 passed, 0 failed and 162 ignored. Both rebuilt verifiers accepted three 28-frame archives. The trained compact proof occupied 46,154,096 bytes, proved in 37.440 s and verified on CPU in 11.803 s.

All five deterministic CPU, Metal and optional-fallback modes matched the 26 tagged block frames and transcripts. The mandatory-device publisher refused the injected failure and left no receipt. The exact-commit Metal tests checked installed first-fold geometry, BAT parity, CPU tower verification, and ten first-fold fault sites under both device policies. [Qualification and component checks](D84_BATCH3_INTEGRATION_GATE.json)

Each six-lane arm produced and independently verified 54 fresh receipts. The numerator is the retained isolated BF16 measurement on the same machine and workload. Steady throughput uses 48 arrivals and 6,144 padded positions.

| GPU fold slots | Profile | Steady positions/s | Steady overhead | Cold overhead | Through-verification overhead | Peak RSS | Peak GPU |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | Installed W16R2 | 50.04 | 71.62× | 44.20× | 80.92× | 100.86 GiB | 18,615 MiB |
| 1 | Compact /2 | 18.43 | 194.45× | 100.68× | 180.68× | 121.55 GiB | 6,839 MiB |
| 6 | Installed W16R2 | 51.11 | 70.11× | 43.57× | 80.31× | 101.05 GiB | 20,770 MiB |
| 6 | Compact /2 | 18.27 | 196.11× | 101.85× | 181.58× | 122.40 GiB | 7,788 MiB |

The measured default is **1**. The prior compact arm peaked at 131.09 GiB RSS and 7,548 MiB GPU. The qualification record includes each signed change. [One-slot stream](D84_BATCH3_MATCHED_STREAM_SLOTS_1.json) · [Six-slot stream](D84_BATCH3_MATCHED_STREAM_SLOTS_6.json) · [Prior six-lane measurement](D65_MATCHED_STREAM.json) · [Retained raw BF16 baseline](D86_BF16_RESULT.json)

## Excluded stopped attempts

- Guard `dca2653b0741` (`small`, slots=1): 54 proved, 48 checked; `serve.log` `0d66824706b6…`, `check-serve.log` `1642c946f824…` — Stopped by Astra at 2026-11-30T03:58:06Z on weekly quota stop before completion (no measurement.json or terminal guard). Excluded per Claude 04:02:54Z; rerun from start.
