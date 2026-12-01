# (P2) 8B Token-Stage Pricing: Route 1 (Cross-Lane Overlap Outside `prove_turn`) vs. Route 2 (GPU Offload of `stage OUT` 128,256-Token Head Work)

- **Date (UTC):** `2026-12-01`
- **Scope:** Reading and arithmetic pricing only (zero builds, zero code changes). All projected steady rates and factors below are **`priced, not measured`**.
- **Primary sources inspected:**
  - Stage 3 matched 8B run & Stage 2 qualification: `results/zk60_agy_b6b_speed_20261129/d86_8b/{D86_8B_STAGE3_MATCHED_RESULT.json, D86_8B_STAGE3_MATCHED_RESULT.md, D86_8B_STAGE2_QUALIFICATION.json, D86_8B_STAGE1_INTERIM.json}`
  - Server overlay: `results/zk60_agy_b6b_speed_20261129/d86_8b/d86_8b_w16r2_d55_serve.patch` (`d55_serve.rs`)
  - Token-I/O prover & sumcheck sources: `ops/zkp-mvp/gpu-metal/hashline/src/token_io/{run.rs, stage_in.rs, stage_out.rs}`, `ops/zkp-mvp/gpu-metal/hashline/src/token_io.rs`, `ops/zkp-mvp/gpu-metal/zkp-core/src/{sumcheck/rounds.rs, field.rs}`
  - M3 Ultra Metal calibrations: `results/zk60_metal_20261031/README.md`, `results/zk60_agy_b6b_speed_20261129/d80_3b_gpu_phase_split/measured/D80_3B_GPU_PHASE_SPLIT.md`, `results/zk60_agy_b6b_speed_20261129/FIRST_FOLD_PRICING_AND_METAL_SKETCH.md`

---

## 1. Executive Summary (`priced, not measured` vs. Today's `30.62` & Forks-Only `38.57` pos/s)

Today's matched Llama-3-8B W16R2/D55 run (`D86_8B_STAGE3_MATCHED_RESULT.json`, 48 timed reqs = `6,144` pos, `T = 128`, raw BF16 = **`1,612.03 pos/s`**) measured **`30.62 pos/s`** (`52.65×` factor, missing the frozen `33.7–43.1 pos/s` proof band floor by `-9.1%`) because `stage IN` (`0.139 s`) and `stage OUT` (`0.598 s`) sit sequentially inside the exclusive `prove_turn` (`4.111 s/req`) alongside the 32 block forks (`3.318 s`, forks-only = **`38.57 pos/s`**).

| Configuration | Critical Path (`s/req`) | Pure Cadence (`128 / C_pure`) | 48-Req Matched Window (`d86_8b_matched`) | Factor vs. Raw (`1,612.03`) | Frozen Band (`33.7–43.1`) |
|---|---:|---:|---:|---:|---|
| **Today (Stage 3 MEASURED)** | `4.111` (`prove_turn`) + `0.005` (`+0.064` ramp) | `31.09` (`4.117 s` gap) | **`30.62`** (`4.181 s/req`) | **`52.65×`** | MISS (`-9.1%`) |
| **Forks-only ceiling (MEASURED)** | `3.318` (`32` forks only) | **`38.57`** | — | `41.79×` | Inside band |
| **Route 1 — strictly `lanes = 2`** *(no detached finisher; `req_sum / 2` trap)* | `3.917` (0%) – `4.112` (+5% cont.) | **`31.1–32.7`** *(priced, not measured)* | **`30.7–32.1`** *(priced, not measured)* | `49.3–52.6×` | **MISS** |
| **Route 1 — detached `OUT+write` or `lanes = 3`** *(+3%..+7% overlap contention)* | `3.48–3.62` (ceil `3.381`) | **`35.4–36.8`** (ceil `37.86`) *(priced, not measured)* | **`34.7–36.0`** (ceil `36.99`) *(priced, not measured)* | `43.9–46.5×` | **PASS** |
| **Route 2A — `head_fold` ONLY on GPU** *(inside `prove_turn`, `lanes = 2`)* | `3.85–3.97` | **`32.3–33.3`** *(priced, not measured)* | **`31.8–32.7`** *(priced, not measured)* | `49.3–50.8×` | **MISS** |
| **Route 2B — ALL `stage_out` `Vo` work on GPU** *(`head_fold` + `SO_VZC` + `SO_RSEL` + `helper_col` LUT; inside `prove_turn`, `lanes = 2`)* | `3.57–3.61` (`stage_out = 0.055–0.090 s`) | **`35.5–35.8`** *(priced, not measured)* | **`34.9–35.2`** *(priced, not measured)* | `45.0–46.3×` | **PASS** |
| **Route 1 + Route 2B (strictly `lanes = 2`)** | `3.653` (`req_sum_r2b / 2`) | **`35.04`** *(priced, not measured)* | **`34.45`** *(priced, not measured)* | `46.0–46.8×` | **PASS** |
| **Route 1 + Route 2B (detached finisher / `lanes = 3`, +1.5% cont.)** | `3.432` (ceil `3.381`; `3.324` if `bounds` off `seal_turn`) | **`37.30`** (ceil `37.86–38.51`) *(priced, not measured)* | **`36.58`** (ceil `37.11–37.72`) *(priced, not measured)* | `42.7–44.1×` | **PASS** |

*(Note on pure cadence vs. 48-req matched window: Stage 3's 47 timed gaps average `4.116645 s` [`31.09 pos/s`], whereas `steady_window = 200.678878 s = 7.196560 s [req #6 cold wave-start pipeline fill] + 47 × 4.116645 s`, exact to `3 µs`, adding `+0.0642 s/req` across 48 requests. Both metrics are reported throughout.)*

---

## 2. Measured Stage 3 & Stage 2 Phase Breakdown

**Shape & schedule (`D86_8B_STAGE2_QUALIFICATION.json:27-37`, `r3_tests.rs:55-70`):** Llama-3-8B (`L = 32`, `T = 128`, `d = d_pad = 4,096`, `V = 128,256`, `V_pad = 2^17 = 131,072`, `log_v = 17`, `limbs = 7`, `hv = 4`), `prover_lanes = 2`, `fork_workers = 6` (`6` threads/worker), `seal_pool = 8`, `witness_budget_gib = 32`, `bounds_ahead = true`. Stage 3 steady utilization: **`86.64%` GPU busy** (`3.622 GPU-s/req`, `0.559 s/req` GPU idle), **`54.42%` CPU busy** (`17.41` avg cores = `72.81 CPU-s/req`), peak RSS `33.83 GiB`, peak VRAM `23,068 MiB`.

| Phase (`d55_serve.rs` lines) | Stage 3 Wall Mean (`s`) | Stage 2 Wall (`s`) | Stage 2 GPU-Busy (`s`, `%`) | Stage 2 Metal Dispatch | Stage 2 CPU (`CPU-s`, avg cores) | Lock Today |
|---|---:|---:|---:|---|---|---|
| `seal` (`:1121-1194`: `honest_inputs`, 32× `build_accuracy`, `out_values`/`logits`, `seal_endpoints`) | `3.160564` | `2.567233` | `0.477` (`18.6%`) | witness `wprod` | `~20.5` (`~8` c) | `seal_turn` |
| `bounds_commit` (`:1198-1215`: `B_1..B_32` ahead) | `0.215195` | `0.184666` | `0.005` (`2.5%`) | `0.053 s`, `32` `fused_rs` | `2.33` (`12.6` c) | `seal_turn` |
| **`stage IN`** (`:1227-1236`, seg `000`, `1.42 MB`) | **`0.139498`** | `0.144434` | **`0.001`** (`0.6%`) | `0.005 s`, `3` `fused_rs`, `3` `spfold`, `0` SC | **`2.01`** (`13.9` c) | **`prove_turn`** |
| `d55_head` (`:1239-1263`, `S0`, seg `001`, `1.1 KB`) | `~0.000041` | `0.000041` | `0.000` | `0` | `~0` | **`prove_turn`** |
| **`32 block forks`** (`:1266-1389`, 6 workers, `784.8 MB`) | **`3.318402`** | `3.298092` | **`2.707`** (`82.1%`) | `10.511 s`, `64` `fused_rs`, `64` `spfold`, `389` SC (`4,479` rds) | **`34.45`** (`10.5` c) | **`prove_turn`** |
| `d55_join` (`:1392-1417`, `S1` + open `B_0..B_31`, `33.0 MB`) | **`0.054921`** | `0.061655` | `0.027` (`43.0%`) | `32` `spfold` | `0.14` (`2.2` c) | **`prove_turn`** |
| **`stage OUT`** (`:1420-1429`, seg `035`, `4.81 MB`) | **`0.598475`** | `0.600015` | **`0.046`** (`7.6%`) | **`0.006 s`**, `2` `fused_rs` (`88.6 MB`), `4` `spfold`, **`0` SC** | **`8.35`** (`13.9` c) | **`prove_turn`** |
| `disk_write` (`:1434-1457`, `36` segs, `824.0 MB`) | `0.335772` | `0.257278` | `0.000` (`0%`) | `0` | `~4.6` | none |
| **Unoverlapped Sum (`req_sum`)** | **`7.822825`** | `7.114383` | `3.261` (`45.8%`) | `101` `fused_rs`, `103` `spfold` | `72.38` (`72.81` S3) | — |
| **`prove_turn` serial sum** | **`4.111295`** | `4.104196` | `2.780` | — | `44.95` | `prove_turn` |
| **`seal_turn` serial sum** (`seal + bounds`) | **`3.375759`** | `2.751899` | `0.482` | — | `~22.8` | `seal_turn` |

---

## 3. Route 1: Cross-Lane Overlap Outside `prove_turn` (Single Transcript)

### 3.1 Exact Fiat-Shamir Transcript Order — What It Forbids vs. Allows

Tracing `d55_serve.rs` (`:537-560, 1121-1432`), `token_io/run.rs` (`:539-553`), `stage_in.rs` (`:318-445`), and `stage_out.rs` (`:613-766`):

1. **Within request `q` (strictly linear on one transcript `tr_q`):**
   - `st = TokenRunStatement::new(...)` (`d55_serve.rs:1180-1191`) is already complete when `seal` ends (`:1194`).
   - `stage_in(q)` absorbs `pb-run-stage 0`, `emb_digest`, `B_in/A_in/M_in` roots, squeezes `(beta, gamma, alpha, r_emb)`, runs `emb_fold`, commits `H_in`, runs 4 slots, opens `M/A/H/in_ep`, and outputs `pending_b`, `b0_owner`, and `end_in`. **Every input is ready right after `seal` finishes.**
   - `d55_head(q)` (`:1257-1262`, `0.04 ms`) absorbs `B_1..B_32` roots + `pb-fork-s0` into post-IN `tr_q` -> `(s0_state, s0_counter)`. Each fork `k` initializes `fork_transcript(..., &s0_state, s0_counter, k, ...)` (`:552-560`). **Therefore `stage_in(q) -> d55_head(q)` MUST finish before `forks(q)` start.**
   - `d55_join(q)` (`:1392-1417`) absorbs all 32 forks' `(end_state, end_counter, ic, oc)` in order `0..31`, closes `S1`, and opens `B_0..B_31` -> `tail_end`.
   - `stage_out(q)` (`stage_out.rs:640-766`) starts from `tr_q @ tail_end`: absorbs `pb-run-stage 33`, `head_digest`, `A_out/M_out` roots -> **squeezes `gamma, alpha` (for `H_out` helpers)** -> commits `H_out` -> runs 11 slots (including `SO_HEAD`, which squeezes 17-var `r_j` for `head_fold`, `:412-414`) -> opens `M_out, A_out, H_out`, then **`B_out` using `pending_last = fork_outs[31].claims[1]`** (`:758-760`), then `out_ep`.
   - **Therefore `stage_out(q)` CANNOT overlap `forks(q)` within request `q`** (all heavy work depends on `tr_q @ tail_end` and `fork_outs[31].claims[1]`; only `A_out + M_out` commits [`~12 ms`] could pre-compute before `S1`).
2. **Across requests `q` and `q+1` (100% ALLOWED, ZERO protocol or verifier change):**
   - Transcript `tr_q` is completely independent of `tr_{q±1}`!
   - Moving `turns.enter_prove()` from `d55_serve.rs:1219` down to `:1265` (just before `forks`) lets request `q+1` run **`stage_in(q+1) + d55_head(q+1)`** (`0.1395 s`, `0.6%` GPU) **after `leave_seal()` and outside `prove_turn`**, overlapping `forks(q)`.
   - Moving `turns.leave_prove()` from `:1432` up to `:1418` (after `d55_join`: `prove_turn = 3.3733 s`) or `:1390` (after `forks`: `prove_turn = 3.3184 s`) lets request `q` run **`stage_out(q)`** (or `join(q) + stage_out(q)`) **outside `prove_turn`**, overlapping `forks(q+1)`.
   - Every request still produces the exact same 36 segments on one linear transcript; `verify_token_run_d55` is untouched.

### 3.2 Critical Scheduling Trap: Strictly `lanes = 2` Caps Route 1 at `req_sum / 2 = 3.911 s`!

With `lanes = 2` (`d55_serve.rs:1600, 1716`), steady cadence `C` obeys:
$$C \ge \max\!\left(T_{\text{prove\_turn}},\; T_{\text{seal\_turn}},\; \frac{T_{\text{lane}}}{L_{\text{lanes}}}\right)$$
- **The 2-lane trap:** Keeping strictly `lanes = 2` (same lane thread running `stage_out + disk_write` before starting `seal(q+2)`) keeps each lane's serial loop at `T_lane = req_sum = 7.8228 s`, imposing a hard floor **`C >= 7.8228 / 2 = 3.9114 s/req`** (`+ 0.0053 s` handoff -> `3.9168 s` = **`32.68 pos/s` pure / `32.12 pos/s` 48-req** at 0% contention; **`30.7–31.1 pos/s`** at +5% CPU/bus contention -> **MISSES the `33.7` band floor**!).
- **The required fix (detached post-fork finisher or `lanes = 3`):**
  - Detaching `stage_out + disk_write` (`0.934 s`, holding only `~0.85 GiB` for segments/`wout`/`b_last`, keeping front-end witness RAM inside the `32 GiB` 2-lane budget!) drops front-end lane time to `(3.1606 + 0.2152 + 0.1395 + 3.3184) / 2 = 3.4168 s/req`, OR using `lanes = 3` (`7.8228 / 3 = 2.6076 s`) exposes **`max(seal_turn = 3.3758 s, prove_turn = 3.3733 s) = 3.3758 s`** (note: `stage_in` must run *after* `leave_seal()`, not inside `seal_turn`, or `seal_turn` stretches to `3.5153 s`).
- **CPU & GPU overlap contention pricing (`priced, not measured`):**
  - **CPU:** Total work stays `72.8 CPU-s/req`. At `3.38 s/req`, avg load is `72.8 / (3.38 × 32) = 67.3%` (`21.5` cores `<= 24` P-cores). *Mandatory implementation detail:* `emb_fold`, `head_fold`, and `ClosureRounds` currently use the global 32-thread Rayon pool and must be pinned to a dedicated `~8`-thread stage pool so they do not oversubscribe against `6×6 = 36` fork-pool threads + `8` `seal_pool` threads.
  - **GPU:** Stage 3 steady GPU busy is `3.622 s/req` (`86.64%` of `4.181 s`). Compressing cadence to `~3.48–3.62 s/req` pushes GPU busy to **`~90–94%`** (matching Stage 1's measured `92.0–93.5%`), adding an estimated **`+3% to +7%`** overlap contention penalty (`+0.10 to +0.24 s/req`).
  - **Result (`priced, not measured`):** Detached-finisher / 3-lane Route 1 yields **`35.4–36.8 pos/s` pure (`34.7–36.0 pos/s` 48-req matched, factor `43.9–46.5×`)** — **clears the `33.7–43.1` band** with zero new Metal kernels.

---

## 4. Route 2: Moving `stage OUT`'s `128,256`-Token Head Work onto the GPU

### 4.1 Exact Anatomy of `stage_out::prove` (`0.5985 s` Wall, `8.353 CPU-s`, `0.0457 s` GPU-Busy)

First, verify what is **NOT** in `stage_out::prove`: `tables.logits(&y)` (`128,256 × 4,096` int8 matvec) runs inside `seal` (`d55_serve.rs:1170`), already hidden behind `prove_turn`. Second, `A_out` (`374 × 4,096`, `49.02 MB` encoded) and `H_out` (`302 × 4,096`, `39.58 MB` encoded) **already run on Metal** (`stage_out.rs:674, 733`, taking only **`5.59 ms` Metal commit dispatch** in Stage 2), and the 4 openings use Metal `sparse_fold`.

The remaining **`~0.55 s` / `~8.1 CPU-s`** inside `stage_out::prove` splits across **FOUR distinct `128,256`-token (`Vo = 2^17 = 131,072`) CPU bottlenecks** (`run_stage_slot_inner` at `token_io.rs:1078-1079` hardcodes CPU `ClosureRounds`, `sc_batches = 0`):

| Bottleneck Inside `stage_out::prove` | Code Citation | Exact Workload (`V = 128,256`, `Vo = 2^17`, `d = 4,096`) | Priced Today (Wall / CPU-s) | Metal / LUT Pricing (`priced, not measured`) |
|---|---|---|---|---|
| **1. `SO_HEAD` `tables.head_fold`** | `stage_out.rs:414`, `token_io.rs:734-751` | `128,256 × 4,096` `i8` (`525.34 MB`): **`1.051G` `Fp::mul`** + `1.051G` `Fp::add` + `525.3M` branches + `525.3M` 16B RMWs + Rayon `.fold()` allocs (calibrated vs `stage_in::emb_fold` same shape `~0.09 s`) | `~0.15–0.27 s` / `~3.5–5.5 CPU-s` | Pin `525.3 MB` `i8` head + `1.03 MB` `mult` in resident `StorageModeShared` (`+0.50 GiB` VRAM). `528.4 MB / 730 GB/s = 0.72 ms` BW floor; 64-bit split-limb accum (`|127×2^32×128,256| < 2^63`, zero overflow) -> **`1.5–4.0 ms`** (`10–18 ms` naive `gl_mul`) |
| **2. `H_out` `helper_col` (`Fp2::inv`)** | `stage_out.rs:571-588, 694-706`, `field.rs:71-84, 163-180` | **`970,752` byte-lookup reciprocals (`94.5%` on `Vo`'s 7 byte-limb planes) computed via serial 1-thread `Fp2::inv()`** (`132` dependent `Fp::mul`s/inv = `128.14M` serial `Fp` muls; no 256-entry LUT, no batch inv, no Rayon!) | **`~0.08–0.12 s`** / `~0.10 CPU-s` *(1 core)* | 256-entry LUT (`256` inversions once) + parallel gather (`15.5 MB`) -> **`0.5–2.0 ms`** (CPU or GPU) |
| **3. `SO_VZC` (`ClosureRounds`)** | `stage_out.rs:456-489`, `rounds.rs:99` | `18` tables × `2^17` `Fp2` (`37.75 MB`), **deg 5**, 17 rounds (`720,891` closure evals, `~27.4M` `Fp2` muls = `~137M` `Fp` muls; **rounds 5..16 single-threaded**!) | `~0.10–0.16 s` / `~1.5–2.2 CPU-s` | `MetalRounds` + `slot_ir` (calibrated vs measured `2.49 ms` on `2^17` Slot 16 & `14.2 ms` on `2^19` 64-tab Slot 14) -> **`3–6 ms`** |
| **4. `SO_RSEL` (`ClosureRounds`)** | `stage_out.rs:493-508`, `rounds.rs:99` | `12` tables × `2^17` `Fp2` (`25.17 MB`), **deg 4**, 17 rounds (`589,820` evals; **rounds 4..16 single-threaded**!) | `~0.04–0.07 s` / `~0.4–0.7 CPU-s` | `MetalRounds` + `slot_ir` -> **`2–4 ms`** |
| **5. Residual (`A/H/M` commits + masks + 8 small slots `<=2^12` + 5 openings + 4.81 MB wire)** | `stage_out.rs:640-766` | `532,478` serial `rng.fp()` masks (`~13 ms` -> `~1 ms` w/ `fill_fp`), `5.6 ms` Metal commit + CPU Merkle (`~10 ms`), 8 small slots (`~12 ms`), 5 openings (`~25 ms`), wire (`~3 ms`) | `~0.07–0.10 s` / `~0.85 CPU-s` | **`0.048–0.074 s`** (with `fill_fp`) |
| **Total `stage_out::prove`** | — | **Measured Stage 3: `0.5985 s` / `8.353 CPU-s`** | `~0.60 s` / `~8.10 CPU-s` *(reconciled)* | **`0.055–0.090 s`** (mid `0.070 s`; **`-0.51 to -0.54 s/req`**) |

### 4.2 GPU Contention & Priced Rates for Route 2 (`priced, not measured`)

- **GPU contention:** Moving all four `Vo` steps to Metal adds only **`+7–22 ms` GPU-busy/req** (`+0.2%–0.6%` of Stage 3's `3.62 s` GPU-busy), using `< 4%` of `stage_out`'s current `0.553 s` GPU-idle gap — **virtually zero GPU contention**.
- **Scope 2A (`head_fold` ONLY on GPU):** Saves only `~0.15–0.27 s/req` (`prove_turn` `4.111 s -> 3.84–3.96 s`) -> **`32.3–33.3 pos/s` pure (`31.8–32.7 pos/s` 48-req)** -> **MISSES `33.7` floor!**
- **Scope 2B (ALL four `stage_out` `Vo` bottlenecks on GPU + `helper_col` LUT + `fill_fp`):** Cuts `stage_out` `0.5985 s -> 0.055–0.090 s` (`prove_turn` `4.111 s -> 3.568–3.603 s`, `+ 0.005 s` handoff) -> **`35.5–35.8 pos/s` pure (`34.9–35.2 pos/s` 48-req matched, factor `45.0–46.3×`)** -> **CLEARS the `33.7–43.1` band cleanly inside `prove_turn` with `lanes = 2`!** *(Bonus: porting `stage_in`'s `128,256 × 4,096` `emb_fold` + `SI_TZC` saves another `~0.095 s`, lifting inside-`prove_turn` rate to `36.64 pos/s` pure / `35.98 pos/s` 48-req.)*

---

## 5. Strategic Comparison: Route 1 vs. Route 2 vs. Combined

1. **Route 1 alone** needs **zero new Metal kernels and zero verifier/protocol changes**, but **must** include a detached post-fork finisher (or `lanes = 3`) + `stage_in` outside `seal_turn` + a dedicated stage Rayon pool to avoid the `lanes = 2` `req_sum / 2 = 3.911 s` wall (`32.1 pos/s` MISS). Done properly, it prices to **`34.7–36.0 pos/s` (48-req) / `35.4–36.8 pos/s` (pure)** (`priced, not measured`).
2. **Route 2 alone** keeps the simple 2-lane server intact, but **must** cover all four `Vo` bottlenecks (`head_fold` Metal + `SO_VZC`/`SO_RSEL` `MetalRounds` + `helper_col` 256-LUT + `fill_fp`), because `head_fold` alone misses `33.7`. Full Route 2B prices to **`34.9–35.2 pos/s` (48-req) / `35.5–35.8 pos/s` (pure)** (`priced, not measured`) with `+0.50 GiB` resident VRAM and `< 0.6%` GPU overhead.
3. **Route 1 + Route 2B combined** removes `stage_out`'s `8.35 CPU-s` contention during overlap, pricing to **`36.6–37.7 pos/s` (48-req) / `37.3–38.5 pos/s` (pure)** (`42.7–44.1×`, `priced, not measured`) — capturing `94–99%` of the `38.57 pos/s` forks-only ceiling.
