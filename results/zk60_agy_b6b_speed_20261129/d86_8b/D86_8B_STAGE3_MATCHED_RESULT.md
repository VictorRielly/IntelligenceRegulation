# D86 8B Stage 3 — Full 54-Request Frozen Matched Llama 3 8B T128 Benchmark

> **Scope:** `benchmark-only, verifier not reviewed`. Executed via Astra's **byte-for-byte unchanged** `results/zk60_astra_20261026/app_small_receipt_20261129/d86_8b_matched.py` (`4cf197d2c1af8399e048fc518a986ccd908f0887391033b9b1d2741f0c57f32f`) over the frozen 54-request (`6` warm + `48` timed, `128` positions/request, `sequence_sha256 = 76ab6e457e5b43450619e54dbb1adbadf6f99ad90825fe8c1f44a8813668bfff`) Meta-Llama-3-8B workload (`315b20096dc791d381d514deb5f8bd9c8d6d3061`), comparing original BF16 MLX inference (`raw` arm) against trained `LowH24` W16R2 D55 proofs (`prover` arm, no verification in primary clock) followed by an independent no-Metal CPU verifier (`guest` arm, `min_bits = 95`, `floor_bits = 97`, both owner checks) and full post-run shard/export byte rehashing (`full_weight_bytes_rehashed = true`). All `54` raw receipt directories were deleted after `guest` acceptance and `collect`, with all `54` `frame_set_sha256` and `statement_sha256` digests retained in `D86_8B_STAGE3_MATCHED_RESULT.json`.

---

## 1. Headline Rates, Overhead Factors, & Frozen-Band Verdict

| Metric | Raw BF16 (`a3bf8c94a2b7`) | Trained ZK Prover (`c30308146dc8`) | CPU Guest (`215906b87e1e`) | Overhead Factor | Frozen Band (`3202ecbd…`) | Band Check |
|---|---|---|---|---|---|---|
| **Steady (`48` reqs, `6,144` pos)** | **`1,612.03` pos/s** (`3.811 s`) | **`30.62` pos/s** (`200.679 s`) | — | **`52.65×`** | Raw `1,246–1,870`; Proof `33.7–43.1`; Factor `29–56×` | Raw **PASS**, Proof **MISS** (`-9.1%`), Factor **PASS** |
| **Cold / Amortized (`54` reqs, `6,912` pos)** | **`1,127.33` pos/s** (`6.131 s`) | **`29.31` pos/s** (`235.840 s`) | **`65.96` pos/s** (`104.796 s`) | **`38.46×`** | — | — |
| **Through Last CPU Check (`54` reqs, `6,912` pos)** | — | `362.354 s` (`prover.start -> guest.end`) | included | **`59.10×`** | — | — |

- **Frozen-Band Verdict (`D86_DENSE_WIDTH_SCALING_SCREEN.txt` `3202ecbd…`):** **`NEITHER`** (`quantitative_pass = false`, `direction_refuted = false`).
  - `raw` (`1,612.03` pos/s) is inside `1,246–1,870` (`true`).
  - `factor` (`52.65×`) is inside `29–56×` (`true`) and well below the `70.9×` refutation line (`direction_refuted = false`).
  - `proof` (`30.62` pos/s) is `3.08` pos/s (`-9.1%`) below the `33.7–43.1` band floor (`false`), so joint `quantitative_pass` is `false`.

---

## 2. Resource Guards, GPU / CPU Utilization, & Per-Request Latencies

| Arm | Guard ID | Class | Wall (`s`) | Peak RSS (`GiB`) | Guard Peak VRAM (`MiB`) | Sampled Peak GPU (`MiB`) | Steady GPU Busy | Steady CPU Busy | Amortized GPU / CPU Busy |
|---|---|---|---|---|---|---|---|---|---|
| **`raw`** (BF16 MLX) | `a3bf8c94a2b7` | `gpu` | `14.86` | `15.09` | `16,092` | `16,590.25` | **`99.10%`** | `1.77%` | `74.28%` / `3.51%` |
| **`prover`** (Metal W16R2 D55) | `c30308146dc8` | `gpu` | `257.62` | **`33.83`** | `23,068` | `23,076.03` | **`86.64%`** | `54.42%` | `83.33%` / `53.07%` |
| **`guest`** (No-Metal CPU) | `215906b87e1e` | `cpu` | `126.06` | **`12.50`** | `null` | `1,580.59` (idle desktop) | — | — | **`0.01%`** / **`67.16%`** |

### Latency Distributions
- **Prover in-service execution (`seal_start -> write_end`, 2 lanes in flight):**
  - Warm `6`: min `6.843 s`, median **`8.108 s`**, mean `7.984 s`, p95/max `8.660 s`.
  - Timed `48`: min `7.193 s`, median **`8.242 s`**, mean `8.224 s`, p95 `8.444 s`, max `8.475 s`.
- **Prover inter-completion cadence (`47` gaps across the `48` timed requests):**
  - Min `3.646 s`, median **`4.125 s`**, mean `4.117 s`, p95 `4.265 s`, max `4.289 s` (effective steady cadence `200.679 / 48 = 4.181 s/req`).
- **Prover batch-queued latency (`done - batch_wave_arrival`, all `48` timed submitted at `t = steady.start`):**
  - Warm `6`: min `6.848 s`, median `17.029 s`, max `27.060 s`.
  - Timed `48`: min `7.197 s`, median `103.465 s`, p95 `192.835 s`, max `200.679 s`.
- **CPU Guest per-receipt verification + both owner checks (`54` receipts across `2` CPU lanes):**
  - Per-receipt `verify_seconds`: min `3.233 s`, median **`3.552 s`**, mean `3.575 s`, p95 `4.048 s`, max `4.079 s` (batch-queued `done - arrival`: min `3.259 s`, median `47.896 s`, max `96.547 s`).

---

## 3. Does the 2-Lane Stream Hide the `0.74 s` App Stages (`stage IN` + `stage OUT`)?

**No — the 2-lane `Turn` stream hides `seal` + `bounds_commit` + `disk_write` (`3.642 s/req`), NOT `stage IN` + `stage OUT` (`0.738 s/req`).**

| Per-Request Phase (`48` Timed Mean) | Wall (`s`) | Inside `prove_turn`? | Overlapped by 2-Lane Stream? |
|---|---|---|---|
| `seal` (`32` `LowH24` witnesses + `CS-3` on `seal_pool`) | `3.161` | No (`seal_turn`) | **Yes — hidden** |
| `bounds_commit` (`B_1 .. B_32` ahead on `seal_pool`) | `0.215` | No (`seal_turn`) | **Yes — hidden** |
| **`stage IN`** (`128,256 × 4,096` embedding LogUp + `B_in` + `in_ep`) | **`0.139`** | **Yes** | **No — critical path** |
| **`32 block forks`** (`6` workers, `prove_core_sealed`) | **`3.318`** | **Yes** | **No — critical path** |
| `d55_join` (`32` boundary openings `B_0 .. B_31`) | `0.055` | **Yes** | **No — critical path** |
| **`stage OUT`** (final norm + `128,256 × 4,096` int8 head + argmax) | **`0.598`** | **Yes** | **No — critical path** |
| `disk_write` (`36` segments = `823.96 MB`, `16` threads) | `0.336` | No (post-`prove_turn`) | **Yes — hidden** |
| **Unoverlapped sum of all phases** | **`7.823`** | — | `3.642 s/req` hidden |
| **`prove_turn` serial critical path** | **`4.111`** | — | Matches **`4.181 s/req`** steady (`4.125 s` median gap) |

- **Why `proof` landed at `30.62` pos/s vs Stage 1's `39.32` pos/s (`-22.1%`) and Sol's `33.7–43.1` band:**
  1. Inside `prove_turn`, the `32` trained W16R2 block forks take **`3.318 s`** (`128 / 3.318 = 38.57` pos/s — right in the middle of Sol's `33.7–43.1` band and matching Stage 1's `38.92` median-gap / `39.32` steady mean!).
  2. However, `stage IN` (`0.139 s`) + `stage OUT` (`0.598 s`, dominated by CPU evaluation/proving over the `128,256`-row Llama 3 vocabulary head) + `join` (`0.055 s`) add **`+0.793 s/req` (`+23.9%` over the `3.318 s` forks)** sequentially inside `prove_turn` (`3.318 s -> 4.111 s`), lowering GPU busy from Stage 1's `92.04%` to `86.64%` and shifting throughput by **`-22.1%` (`39.32 -> 30.62` pos/s)**.
  3. Sol's `check_d86_width_scaling.py` approximated 8B `stage_out` as small `(76, 38)` classifier-like rows at width `16,384` (explicitly noting *"Two app stages are counted but have no measured share"*), leaving that `0.738 s/req` full-vocabulary head/embedding cost unbudgeted in the `33.7–43.1` proof band.

---

## 4. Next-Token Decision Fidelity & Verification Integrity

- **Verified receipts:** **`54 / 54`** (`54` distinct `frame_set_sha256` digests, `54` distinct CPU-published `statement_sha256` digests, both `input_owner_checked` and `output_owner_checked` passed on all `54`, `whole_run_floor_bits = 97 >= 95`).
- **Next-token agreement vs original BF16 Llama 3 8B:** **`54 / 54` (`100%`, `mismatched_decision_indices = []`)**:
  - Unique 8 prompts (`0..7`): Raw BF16 `[311, 300, 93791, 863, 445, 13, 279, 39200]` == Trained ZK `[311, 300, 93791, 863, 445, 13, 279, 39200]`.
- **Disk hygiene:** All `54` raw receipt directories (`~44.5 GB`) deleted after guest verification and `collect`; free disk restored to **`96.83 GiB`**.
