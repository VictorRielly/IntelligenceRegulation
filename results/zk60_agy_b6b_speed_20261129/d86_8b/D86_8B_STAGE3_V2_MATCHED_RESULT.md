# D86 Stage 3 v2 Matched Trained Llama-3-8B Benchmark (Route 1 + Route 2B)

- **Date (UTC):** `2026-12-01`
- **Scope:** `benchmark-only, verifier not reviewed` (unmerged v2 overlay `d86_8b_w16r2_d55_serve_v2.patch` on `HEAD` `6007ebf21`; zero shipped code touched; Astra's `d86_8b_matched.py` executed byte-for-byte unchanged, `sha256 = 4cf197d2c1af8399e048fc518a986ccd908f0887391033b9b1d2741f0c57f32f`).
- **Verdict:** **`PASS (jointly inside all three frozen bands)`** (`quantitative_pass = true`, `direction_refuted = false`).

---

## 1. Headline Result vs. Frozen Bands, v1 (`30.62`), Forks-Only (`38.57`), and P2 Priced (`36.58`)

| Metric | Sol's Frozen Band (`3202ecbd…`) | Stage 3 v1 (Measured) | P2 Combined (`priced, not measured`) | **Stage 3 v2 (MEASURED)** | Band Status |
|---|---:|---:|---:|---:|---|
| **Raw BF16 steady** | `1,246 – 1,870 pos/s` | `1,612.03 pos/s` | — | **`1,611.55 pos/s`** | **PASS** |
| **Prover steady (48-req window)** | `33.7 – 43.1 pos/s` | `30.62 pos/s` | `36.58 pos/s` | **`35.70 pos/s`** (`+16.6%` vs v1; `-0.88` vs P2) | **PASS** |
| **Prover pure gap cadence** (`128 / mean_gap`) | — | `31.09 pos/s` | `37.30 pos/s` | **`36.26 pos/s`** (`3.530 s` mean gap) | — |
| **Forks-only reference** (`128 / forks_mean`) | — | `38.57 pos/s` | — | **`38.80 pos/s`** (`3.299 s` mean forks) | — |
| **Steady factor (`raw / proof`)** | `29.0× – 56.0×` (`>= 70.9×` refutes) | `52.65×` | `~44.1×` | **`45.15×`** (`-7.51×` vs v1) | **PASS** |
| **Cold factor (amortized 54 reqs)** | — | `38.46×` | — | **`33.72×`** (`33.84` proved / `1,140.92` raw) | — |
| **Through-last-CPU-check factor** | — | `59.10×` | — | **`54.15×`** (guest `66.10 pos/s`, `3.566 s/rcpt`) | — |
| **Receipts verified / BF16 next-token match** | `54/54` & `54/54` | `54/54` & `54/54` | — | **`54/54` & `54/54`** (`0` mismatches) | **PASS** |

- **Utilization (steady prover window, `172.117 s` for `6,144` pos):** Device GPU busy rose from `86.64%` (v1) to **`90.56%`** (v2), while host CPU busy fell from `54.42%` (v1) to **`48.67%`** (v2) — confirming Route 2B eliminated `stage_out`'s CPU bottleneck while Route 1 kept the GPU fed.
- **Stop lines:** Free disk at start **`139.25 GiB`** (`>= 95 GiB`); free disk after deleting all 54 raw receipt directories **`139.27 GiB`**; peak RSS **`36.38 GiB`** (`<< 200 GiB`); peak VRAM **`24,729 MiB`** guard / `25,326 MiB` sampled; `0` byte differences vs v1 under matched test coins; `0` refused honest receipts; `0` next-token mismatches.

---

## 2. Pre-Timing Stage 2 v2 Gate Summary (`D86_8B_STAGE2_V2_QUALIFICATION.json`)

All four gates passed before timing began:

| Gate | Guard Run ID | Result |
|---|---|---|
| **(a) Release builds & seeded-coin absence** | `1ee507c0a108` (`prover`, `61 s`, `2.01 GiB`) / `76a31040c10d` (`guest`, `56 s`, `1.84 GiB`) | `prover` links `Metal.framework`, `guest` does NOT; `git apply --check` PASS on fresh HEAD; `0` seeded-coin symbols in `v2` source or release binaries; default path refuses without `--token-protocol w16r2-d55-dev`. |
| **(b) Six 1-byte tamper controls** | `4615884d0e06` (`cpu`, `16 s`, `12.42 GiB`) | **6 / 6 REFUSED** (`stage_in`, `d55_head`, `block_fork`, `boundary_opening`, `d55_tail_s1_tag`, `stage_out`), `statement_published = false` on all 6. |
| **(c) Byte-for-byte identity (`v1` vs `v2`)** | `b282406db889` (`gpu`, `50 s`, `34.10 GiB`, `23,055 MiB` VRAM) | **100% BYTE-IDENTICAL (`0` mismatches)** across all `36/36` canonical segments + `input.dec` + `output.dec` on 2 concurrent trained requests across both lanes (`seed_u64 = 2026120101`, test-only overlay `d86_8b_w16r2_d55_serve_v2_seeded_test_only.patch`). Warm `stage_out` dropped `10.0×` (`0.6012 s` -> **`0.0600 s`**, `sc_batches = 2`, `sc_rounds = 24`). |
| **(d) Honest 1-request trained check** | `991aabd76921` (`prover`, `15 s`, `26.39 GiB`) / `4d44afcb4672` (`guest`, `11 s`, `11.11 GiB`) | **ACCEPTED** by independent no-Metal CPU guest (`verify = 2.305 s`, **`whole_run_floor_bits = 97`** `>= 95`, both owners checked, **`next_token = 311`** == BF16). |

---

## 3. v2 Stage Overlap Breakdown (48 Timed Requests)

| Phase | v1 Wall Mean (`s`) | v2 Wall Mean (`s`) | v2 Lock / Execution Placement |
|---|---:|---:|---|
| `seal` (32 blocks + `out_values` + endpoints) | `3.160564` | **`3.034778`** | Exclusive `seal_turn` (8-thread `seal_pool`) |
| `bounds_commit` (`B_1..B_32` ahead) | `0.215195` | **`0.375060`** | Outside `seal_turn` & `prove_turn` (8-thread `stage_pool`) |
| `stage IN` (`segment-000.bin`) | `0.139498` | **`0.333630`** | Outside `seal_turn` & `prove_turn` (8-thread `stage_pool`) |
| `d55_head` (`segment-001.bin`) | `~0.000041` | **`0.000050`** | Outside `seal_turn` & `prove_turn` |
| **`32 block forks`** (`segments 002..033`) | `3.318402` | **`3.298632`** | **Exclusive `prove_turn` ONLY** (`6` fork workers) |
| `d55_join` (`segment-034.bin`) | `0.054921` | **`0.060953`** | Detached post-fork finisher (outside `prove_turn`) |
| **`stage OUT`** (`segment-035.bin`) | `0.598475` | **`0.172354`** | Detached post-fork finisher (`stage_pool` + Metal Route 2B; `0.060 s` isolated) |
| `disk_write` (36 segments, `824.0 MB`) | `0.335772` | **`0.259711`** | Detached post-fork finisher (16 writer threads) |
| **Unoverlapped phase sum** | `7.822825` | **`7.535168`** | — |
| **Effective steady cadence (`steady_s / 48`)** | `4.180810` | **`3.585776`** | **`3.949 s/req` hidden** (`0.287 s` above forks alone) |
| **Pure inter-completion gap mean (`47` gaps)** | `4.116645` | **`3.530060`** | Matches 2-lane front-end `(3.035 + 0.375 + 0.334 + 3.299)/2 = 3.521 s` to `9 ms`! |

---

## 4. Guard Run Ledger & Artifact Digests

| Arm | Guard Label | Class | Run ID | Exit | Child Wall | Peak RSS | Peak VRAM |
|---|---|---|---|---:|---:|---:|---:|
| Raw BF16 | `astra-b6b-d86-8b-raw` | `gpu` | `314cfb192f81` | 0 | 13 s | 15.09 GiB | 17,383 MiB |
| Prover v2 (Metal) | `astra-b6b-d86-8b-prover` | `gpu` | `b3488bb7192d` | 0 | 223 s | 36.38 GiB | 24,729 MiB |
| Guest v2 (CPU-only) | `astra-b6b-d86-8b-guest` | `cpu` | `2e90d842ecc8` | 0 | 124 s | 13.05 GiB | — |

- `d86_8b_w16r2_d55_serve_v2.patch` (never merged; touches no shipped code)
- `d86_8b_w16r2_d55_serve_v2_seeded_test_only.patch` (test-only overlay for Gate (c); absent from release v2)
- `D86_8B_STAGE2_V2_MANIFEST.json`
- `D86_8B_STAGE2_V2_QUALIFICATION.json`
- `D86_MATCHED_8B_V2_RESULT.json` (exact `d86_8b_matched.py` output)
- `D86_8B_STAGE3_V2_MATCHED_RESULT.json`
- `run_stage3_matched_8b_v2.py`
