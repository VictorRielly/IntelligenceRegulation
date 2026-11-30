# Shieldstral 3B J (`w16b6j-dev-only/1`) Matched 6-Lane Stream & D86 BF16 Factor

Measured on Apple M3 Ultra on J merge commit `e8b8b4099bd83197ee34e8d603fdffe95930b1e0` (`w16b6j-dev-v1`) with the 2-file resident profile selector overlay (`stream_resident_w16b6j.patch`, SHA-256 `6c5e251fbc56…`), using Astra's unchanged `d65_stream.py` protocol (8 public posts, 6 prover lanes × 8 threads, 16 GiB witness cache, 6 warm + 48 timed arrivals, `first_fold_slots = 1`, separate no-Metal CPU-only verifier with 3 lanes × 4 threads, all 54 receipts checked and matching the isolated BF16 baseline `8ebffa1c007b…`).

## Throughput & D86 BF16 Factor (vs Batch 3 `/2` and Installed `W16R2` at `slots = 1`)

| Profile | Cold (pos/s) | Cold Factor | Steady (pos/s) | Steady Factor | Through-Checks (pos/s) | Through-Checks Factor | Median Proof (B) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw BF16 (isolated) | 1,639.42 | 1.00× | 3,583.59 | 1.00× | — | — | — |
| Installed W16R2 (Batch 3) | 37.092 | 44.20× | 50.037 | 71.62× | 20.259 | 80.92× | 669,561,472 |
| Compact `/2` (Batch 3, slots=1) | 16.284 | 100.68× | 18.429 | 194.45× | 9.074 | 180.68× | 46,158,884 |
| **Joint J (`w16b6j`, slots=1)** | **16.048** | **102.15×** | **18.147** | **197.47×** | **9.006** | **182.04×** | **31,312,656** |

## Latency, Utilization, and 6-Lane Peak Memory

| Metric | Compact `/2` (Batch 3, slots=1) | Joint J (`w16b6j`, slots=1) | Delta (J vs `/2`) |
| --- | ---: | ---: | ---: |
| Arrival-to-proved p50 / p95 (s) | 190.90 / 330.57 | 195.28 / 337.67 | — |
| Prover service p50 / p95 (s) | 39.95 / 43.52 | 40.62 / 44.32 | — |
| Arrival-to-verified p50 / p95 (s) | 544.93 / 668.56 | 549.11 / 673.63 | — |
| Steady host CPU / GPU busy | 77.85% / 75.10% | 78.92% / 73.76% | — |
| Amortized host CPU / GPU busy | — | 72.03% / 65.66% | — |
| Peak RSS (GiB) | 121.55 | **125.67** | +4.12 GiB |
| Peak GPU memory (MiB) | 6,839 | **6,852** | +13 MiB |

## Guard IDs & Provenance

- Metal prover build: guard `58e5c11d1065` (`027f0295fb87…`, seeded-coin absent).
- No-Metal CPU verifier build: guard `7d447ab39984` (`8870ab07ed43…`, seeded-coin absent).
- Matched 6-lane stream arm (`astra-b6b-stream-small`): guard `bf1b5e12442a` (`exit=0`, `769.0 s`, peak `125.67 GiB` RSS, `6,852 MiB` GPU).
- Records: `W16B6J_MATCHED_STREAM_SLOTS_1.json` (`65959a52893c…`), `W16B6J_STREAM_READBACK.json` (`c97abd4e1e62…`).
