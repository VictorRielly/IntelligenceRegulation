# (P1) Small-Receipt GPU Offload Pricing: Batch 4 Draft (`fd7b309b4`) & `w2_add_terms` vs. J Phase Profile & Stream GPU Headroom

- **Date (UTC):** `2026-12-01`
- **Scope:** Reading and arithmetic pricing only (zero builds, zero code changes). All projected throughput, CPU-s/request, and GPU-s/request figures below are **`priced, not measured`**.
- **Primary sources inspected:**
  - Batch 4 draft package (`fd7b309b4`): `results/zk60_agy_b6b_speed_20261129/batch4_draft_package/{SPEED_D84_4_DRAFT_MANIFEST.json, SPEED_D84_4_DRAFT_NATIVE.patch, SPEED_D84_4_DRAFT_PREFLIGHT.json}` and `results/zk60_agy_b6b_speed_20261129/WIDE_COMMIT_METAL_PREFLIGHT.md`
  - J phase profile (`1e96dc6b8` / `376feee55`): `results/zk60_agy_b6b_speed_20261129/j_phase_profile/{J_HEAD_PHASE_PROFILE.json, J_HEAD_PHASE_PROFILE.md}`
  - Measured 3B streams & GPU phase split: `results/zk60_agy_b6b_speed_20261129/j_stream/W16B6J_MATCHED_STREAM_SLOTS_1.json`, `results/zk60_agy_b6b_speed_20261129/batch3_streams/D84_BATCH3_MATCHED_STREAM_SLOTS_1.json`, `results/zk60_agy_b6b_speed_20261129/d80_3b_gpu_phase_split/measured/D80_3B_GPU_PHASE_SPLIT.md`, `results/zk60_agy_b6b_speed_20261129/FIRST_FOLD_PRICING_AND_METAL_SKETCH.md`
  - Rust prover sources: `ops/zkp-mvp/gpu-metal/wide/row_fold/native/{bat.rs, bat_kernel.rs, tower.rs, tower/joint.rs}`

---

## 1. Executive Verdict

1. **Does the Batch 4 draft (`fd7b309b4` package) move wide-commitment BLAKE3 hashing, salting, and Merkle trees (`A`, `H`, `W2`) to the GPU?**
   - **Mostly YES, with one hidden CPU serial bottleneck and two unwired tree groups:**
     - **Moved to Metal (`block_A`, `block_H`, `block_W2` — 78 trees/req):** `coset` (`0.402 CPU-s`), `prepare` (`5.516 CPU-s`), column BLAKE3 `hash` (`43.014 CPU-s`), parallel leaf-salting BLAKE3 (`~7.888 CPU-s`), and `merkle` (`8.231 CPU-s`) — **`65.051 CPU-s` gross** (plus `~0.3–0.5 CPU-s` trimmed from `pack_source_A/H` via zero-copy `prepare_data_and_site_masks_owned`).
     - **Left on CPU inside `A/H/W2` commitments:**
       - **Serial `coins.salt()` RNG (`3.784 CPU-s` AND `3.784 s` single-threaded wall!)** — `Oracle::commit_with_committer` (`SPEED_D84_4_DRAFT_NATIVE.patch:2229-2233`) still pre-draws all `domain` 32-byte salts sequentially on one CPU thread before uploading them to Metal, preserving `OracleKernel.lean`'s CPU randomness model.
       - **Host allocation, upload/download, and `MerkleTree` Vec materialization (`~4.8–5.3 CPU-s`)** — replaces HEAD's `3.677 CPU-s` NTT host copy/sync + `1.093 CPU-s` `alloc` (total host memcpy drops `-12.7%`, from `70.28 GiB/req` to `61.36 GiB/req`, while `download_merkle_tree` allocates & copies `6.91 GiB/req` inside the global `WideNttSession` mutex).
       - **`pack_source_A/H` (`~1.0–1.2 CPU-s` after zero-copy cleanup, down from `1.476 CPU-s`).**
     - **Trees NOT wired in Batch 4:** `block_W3` (`2.833 CPU-s`), `block_W4` (`0.601 CPU-s`), `block_BaseMask` (`0.601 CPU-s`) = `4.035 CPU-s` stay on CPU. Because Batch 4 is based on pre-J `fd7b309b4`, **`J_commit_Joint` (`0.705 CPU-s`) and `J_finish_W2` (`0.263 CPU-s`) are not wired either** (`SPEED_D84_4_DRAFT_MANIFEST.json:60`), though both fit Batch 4's `<= 128` rows / `code_log <= 22` Metal limits (`~0.68 CPU-s` extra if wired on rebase).
2. **Does Batch 4 touch `w2_add_terms` (`33.464 CPU-s`)?**
   - **NO.** Batch 4 modifies 8 files and adds `metal_wide_commit.rs` (`SPEED_D84_4_DRAFT_MANIFEST.json:2-20, 48-57`). **Zero lines in `bat.rs` or `bat_kernel.rs` are touched.** `w2_add_terms` stays 100% on CPU.
3. **CRITICAL STREAM HEADROOM FINDING (`priced, not measured`):**
   - Today's measured J 6-lane stream (`18.147 pos/s`, `158.06 CPU-s/req`) ALREADY runs at **`73.76%` device GPU busy** (**`26.24%` raw GPU headroom**; only **`14.73 pp` / `1.20×`** headroom to W16R2's measured **`88.49%`** M3 Ultra steady GPU saturation), consuming **`5.203 GPU-s/req`** (vs. W16R2's `2.264 GPU-s/req`).
   - Therefore, **Batch 4 alone (`-60 to -65 CPU-s/req`, lifting the CPU ceiling from `18.15` to `29.1–35.1 pos/s`) ALREADY FLIPS THE J STREAM FROM CPU-BOUND TO GPU-BOUND** at **`19.0–23.3 pos/s`** (`154×–189×` vs. raw BF16, **`+5% to +28%` stream gain**, `priced, not measured`).
   - Adding a **standalone GPU offload of `w2_add_terms`** on top of Batch 4 cuts another `~33.0 CPU-s/req` (lifting the CPU ceiling to `43.8–54.3 pos/s` and single-request latency by `~4 s`), **but adds `+0.25–0.35 GPU-s/req` to an already saturated GPU**, yielding **`~0%` (or slightly negative) net steady stream gain** (`18.0–22.3 pos/s`, `priced, not measured`) unless existing GPU load (`5.20 GPU-s/req`, dominated by Sparse-C `first_fold` at `~2.4 GPU-s/req`) is reduced first!

---

## 2. Code Audit of Batch 4 Draft (`SPEED_D84_4_DRAFT_NATIVE.patch`)

**Package composition (`SPEED_D84_4_DRAFT_MANIFEST.json:21-43`):** Based on Batch 3 merge `fd7b309b4` (pre-J), combining:
1. `wide_commit_metal_on_d84_3.patch` (`97,848 B`): `WideOracleCommitter` / `MetalWideOracleCommitter` (`metal_wide_commit.rs`).
2. `b6b_host_mem_cleanup_on_d84_4.patch` (`26,689 B`): early `a/h` drop + zero-copy `prepare_data_and_site_masks_owned` (`~5.1 GiB` 6-lane host RSS reduction, `WIDE_COMMIT_METAL_PREFLIGHT.md:69,74-75`).
3. `metal_wide_fallback_counter_fix_on_d84_4.patch` (`2,024 B`): `metal_wide` fallback counter fix.

*(Note: zero Metal hardware runs exist for Batch 4 yet; preflight is compile/CPU-test/selector-matrix only, `WIDE_COMMIT_METAL_PREFLIGHT.md:3`, `SPEED_D84_4_DRAFT_PREFLIGHT.json:3-162`.)*

### 2.1 Step-by-Step Placement Inside `block_A`, `block_H`, `block_W2`

Each tree is chunked to reuse `metal_wide.rs`'s `512 MiB` `ScratchPair` (`A`: `3` chunks `16+16+4`; `H`: `3` chunks `16+16+10`; `W2`: `1` chunk `68`; `WIDE_COMMIT_METAL_PREFLIGHT.md:25-28`) under the **global `WideNttSession` mutex** (`patch:21-142, 1181` — hard-serialized to **1 lane at a time**, shared with `BAT` wide NTTs; no slot env var like `HL_B6B_FIRST_FOLD_SLOTS`):

| Sub-step | Batch 4 Placement | Code Citation & Mechanism |
|---|---|---|
| `pack_source_A/H` | **CPU** | `source.rs` (`patch:2552-2568`), `protocol.rs` (`patch:1890-1930`): stays on CPU, improved to in-place zero-copy (`~3.77 GiB` 6-lane duplicate copy removed). |
| `alloc` (`encoded`) | **CPU** | `metal_wide_commit.rs` (`patch:1169-1173`): host allocates/zeroes full `Vec<Fp>` (`rows × domain`) outside the mutex; `W2` flattens `Fp2` witness rows on host (`patch:2438-2467`). |
| `coset` | **Metal GPU (cached)** | `CommitCtx::cosets` (`patch:1001-1026`): cached once per `(code_log, generator)` (`+19 MiB` persistent). |
| `prepare` (`<P` + coset scale) | **Metal GPU** | `k_prepare_coeffs_coset` (`patch:554-597, 1235-1259`) fused into the chunk CB. |
| `ntt` | **Metal GPU (existing)** | `session.encode_forward_ntt` (`patch:41-105, 1263`) inside the same CB. |
| `hash` (column BLAKE3) | **Metal GPU** | `k_blake3_col_chunk` (`patch:702-741`) + `k_blake3_col_final_and_salt` (`patch:746-810`). |
| `salt` (**SPLIT**) | **CPU RNG + Metal leaf hash** | **`Oracle::commit_with_committer` (`patch:2229-2233`) pre-draws all `domain` 32-byte salts serially on 1 CPU core (`salts.resize_with(size, \|\| coins.salt())`)**, then uploads `64 MiB` salts to GPU for `k_blake3_col_final_and_salt` (`patch:794-809`). |
| `merkle` | **Metal GPU** | `k_merkle_level` (`patch:820-844, 1299-1327`), `code_log` levels in the final CB. |
| Host copy + `MerkleTree` download | **CPU (inside mutex)** | `upload_raw_chunk` + `upload_salts` + `download_fp_slice` + `download_merkle_tree` (`patch:1088-1120, 1362-1368`, allocates/copies `6.91 GiB/req` of `MerkleTree::levels` inside the mutex; total host memcpy `61.36 GiB/req` vs. HEAD `70.28 GiB/req`). |

- **Device limits & fallback discipline:** `code_log <= 22` and `physical_rows <= 128` (`<= 1,024 B/col`, single-chunk BLAKE3 limit, `patch:238, 1135-1145`). `NonCanonical`/`Geometry`/`Allocation` fail closed; `Backend` falls back to CPU only under `HL_GPU_REQUIRED=0` (`patch:440-456`). Honors `HL_GPU`, `HL_B6B_WIDE_COMMIT=auto|cpu|metal`, `HL_B6B_WIDE_NTT=cpu*` (`patch:290-361`). Peak 6-lane GPU memory delta is `+211 MiB` (`+19 MiB` cosets + `128 MiB` `merkle_buf` + `64 MiB` `salts_buf`, `WIDE_COMMIT_METAL_PREFLIGHT.md:57`).

### 2.2 Decomposing `salt` into Serial CPU RNG vs. Parallel BLAKE3 Leaf Hashing

In `J_HEAD_PHASE_PROFILE.json`, the `salt` timer wraps both serial `salts.resize_with(size, || coins.salt())` (1 core, **retained on CPU** by Batch 4) and parallel `salt_leaf_keyed` (8 Rayon threads, **moved to GPU**). Solving $R + B/p = W,\; R + B = C$ at `merkle`'s measured $p = 7.66\times$ (cross-checked directly against `merkle`, which runs the identical $N$ 64-byte keyed BLAKE3 compressions per tree):

| Tree (`26` blocks) | Measured `salt` Wall / CPU-s | Serial `coins.salt()` RNG (STAYS CPU) | Parallel Leaf BLAKE3 (MOVES TO GPU) | Cross-check: `merkle` CPU-s |
|---|---:|---:|---:|---:|
| `block_A` (`2^21` leaves) | `2.217 s` / `5.430 CPU-s` | **`1.734 s` / `1.734 CPU-s`** | `0.482 s` / `3.696 CPU-s` | `3.800 CPU-s` |
| `block_H` (`2^21` leaves) | `2.316 s` / `5.536 CPU-s` | **`1.832 s` / `1.832 CPU-s`** | `0.484 s` / `3.704 CPU-s` | `3.876 CPU-s` |
| `block_W2` (`2^18` leaves) | `0.281 s` / `0.705 CPU-s` | **`0.217 s` / `0.217 CPU-s`** | `0.064 s` / `0.488 CPU-s` | `0.555 CPU-s` |
| **Total (`A + H + W2`)** | **`4.813 s` / `11.671 CPU-s`** | **`3.784 s` / `3.784 CPU-s`** | **`1.030 s` / `7.888 CPU-s`** | **`8.231 CPU-s`** |

Notice the `8×` exact check: `1.734 s / 8 = 0.217 s`. Leaving `coins.salt()` serial on CPU retains **`3.784 CPU-s` and `3.784 s` single-request wall** even after Batch 4 lands.

---

## 3. Exact `w2_add_terms` Count & GPU Pricing (`priced, not measured`)

From `ops/zkp-mvp/gpu-metal/wide/row_fold/native/{bat.rs:174-207, bat_kernel.rs:83-122}` and the Shieldstral-3B T128 term count (`FIRST_FOLD_PRICING_AND_METAL_SKETCH.md:19-23`):
- **Output:** `weights[..2^20]` = `1,048,576` `Fp2` words = `16 MiB/block` (`416 MiB/req`).
- **Per-block workload:** `3,267` split dyadic terms (`1,681` pointed `log ∈ {7,12,14,15,17}`, `Σ len = 88,845,312`; `1,586` all-ones `log ∈ {0,14,15}`, `Σ len = 41,222,454`; total `130,067,766` updates/block).
- **Exact field ops:** `add_eq_slice` costs `~2` `Fp2` muls per pointed leaf -> `177.69M Fp2 muls/block` = **`4.620G Fp2 muls/req`** + **`3.382G Fp2 adds/req`**.
- **Why CPU saturates at `7.88×` (`4.246 s` wall / `33.464 CPU-s`):** `add_terms` splits `weights` into `256` independent `64 KiB` tiles (`TILE_WORDS = 4,096` `Fp2`), 100% L1/L2 cache-resident (`138.1 M Fp2-mul/CPU-s`).
- **Metal GPU pricing (`priced, not measured`):** At M3 Ultra's measured `34.7 G Fp2-mul/s` (M18), ALU floor = `4.620G / 34.7G = 133 ms/req` (DRAM floor `832 MiB / 730 GB/s = 1.1 ms`). At `40–60%` ALU efficiency (matching `first_fold`), realistic GPU execution is **`0.22–0.35 GPU-s/req`** (`~8.5–13.5 ms/block`), leaving `~0.4–0.5 CPU-s/req` of host descriptor prep + `416 MiB` download.

---

## 4. Complete CPU-s/req & Wall-s/req Reconciliation Against Today's Phase Profile

Baseline (`J_HEAD_PHASE_PROFILE.json`, `1e96dc6b8`, 8 Rayon threads): **`166.405 CPU-s/req`** (`37.962 s` wall). In the 6-lane steady stream (`W16B6J_MATCHED_STREAM_SLOTS_1.json`), resident prover CPU is **`158.063 CPU-s/req`** (`7,587.04 CPU-s / 48 reqs`, `-8.34 CPU-s` lower due to resident warmup/amortization).

| Phase (`J_HEAD_PHASE_PROFILE.json`) | HEAD Wall (s) | HEAD CPU-s | % CPU | After Batch 4 (`priced`) | After Batch 4 + `w2_add_terms` GPU (`priced`) |
|---|---:|---:|---:|---:|---:|
| `block_A + block_H` **hash + leaf-salt + merkle** | 7.101 | **53.650** | 32.24% | **`0.00`** *(to Metal)* | **`0.00`** |
| `block_W2` **hash + leaf-salt + merkle** | 0.727 | **5.482** | 3.29% | **`0.00`** *(to Metal)* | **`0.00`** |
| `block_A/H/W2` **coset + prepare** | 1.159 | **5.918** | 3.56% | **`0.00`** *(to Metal)* | **`0.00`** |
| `block_A/H/W2` **serial `coins.salt()` RNG** | 3.784 | **3.784** | 2.27% | **`3.78`** *(STAYS CPU)* | **`3.78`** |
| `block_A/H/W2` **alloc + host copy/sync + Merkle download** | 2.429 | **4.770** | 2.87% | **`~5.1–5.8`** *(+Merkle Vec)* | **`~5.1–5.8`** |
| `pack_source_A/H` | 1.476 | **1.476** | 0.89% | **`~1.0–1.2`** *(zero-copy)* | **`~1.0–1.2`** |
| **`w2_add_terms`** | **4.246** | **33.464** | **20.11%** | **`33.46`** *(UNTOUCHED)* | **`~0.4–0.5`** *(host desc+read)* |
| `block_prep` (`witness_sealed`) | 3.328 | **19.143** | 11.50% | `19.14` | `19.14` |
| `run_sealing_pass` | 1.734 | **11.491** | 6.91% | `11.49` | `11.49` |
| `first_fold` (Metal host copy/sync/desc) | 2.936 | **8.599** | 5.17% | `8.60` | `8.60` |
| `slots` (598 slots; `2.060 s` Metal SC) | 3.644 | **4.177** | 2.51% | `4.18` | `4.18` |
| `block_W3` (`2.833`) + `W4` (`0.601`) + `BaseMask` (`0.601`) | 0.880 | **4.035** | 2.42% | `4.04` *(unwired)* | `4.04` |
| `other` block marks (planes, histograms, LogUp inv) | 0.814 | **3.800** | 2.28% | `3.80` | `3.80` |
| `J` boundary total (`J_commit_Joint` + `J_finish` + `pair_prep`) | 0.653 | **2.736** | 1.64% | `2.74` *(unwired pre-J; `~2.06` if wired)* | `2.74` |
| Residual tower folds, `w2/3/4` gen, `M`, wire, `in/out_c` | 2.852 | **3.879** | 2.33% | `3.88` | `3.88` |
| **Single-Request Total (Profile Basis)** | **37.962** | **166.405** | **100.0%** | **`101.4 – 106.9 CPU-s`** *(wall `~29–30 s`)* | **`68.4 – 73.9 CPU-s`** *(wall `~25–26 s`)* |
| **Steady Stream Prover CPU-s/req (`-8.34` stream offset)** | — | **158.06** *(meas)* | — | **`93.1 – 98.6 CPU-s`** | **`60.1 – 65.6 CPU-s`** |

*(Reconciling Claude's shorthand figures: `57.2 CPU-s` = `block_A + block_H` hash+salt+merkle `57.217 CPU-s`, of which `53.650 CPU-s` moves to GPU and `3.567 CPU-s` is serial salt RNG; adding `block_W2` adds `5.699 CPU-s` [`5.482` GPU + `0.217` serial salt RNG] = `62.916 CPU-s`; `33.5 CPU-s` = `w2_add_terms` `33.464 CPU-s`.)*

---

## 5. Stream Throughput & GPU Headroom (`priced, not measured`)

### 5.1 Measured 6-Lane M3 Ultra Baselines (`32` CPU cores = `24P + 8E`, `6` prover lanes × `8` threads + `2` MLX witness workers, `48` timed reqs = `6,144` pos; raw BF16 steady = `3,583.59 pos/s`)

| Measured Arm | Steady pos/s | Steady req/s | Factor vs. BF16 | Stream Prover CPU-s/req | Host CPU Busy (Active Prover Cores) | **Device GPU Busy** | **GPU Headroom** | **Implied GPU-s/req** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Installed W16R2** (`D84_BATCH3_MATCHED_STREAM_SLOTS_1.json`) | `50.037` | `0.3909` | `71.62×` | `26.42` | `50.11%` (`10.33 c`) | **`88.49%`** | `11.51%` | **`2.264 s/req`** |
| **Compact `/2` Batch 3** (`slots=1`, same JSON) | `18.429` | `0.1440` | `194.45×` | `154.66` | `77.85%` (`22.27 c`) | **`75.10%`** | `24.90%` | **`5.216 s/req`** |
| **Joint J** (`slots=1`, `W16B6J_MATCHED_STREAM_SLOTS_1.json`) | **`18.147`** | **`0.1418`** | **`197.47×`** | **`158.06`** | **`78.92%` (`22.41 c`)** | **`73.76%`** | **`26.24%`** | **`5.203 s/req`** |

**Why J already consumes `5.203 GPU-s/req` (reconciled against `D80_3B_GPU_PHASE_SPLIT.md`):**
- Shared first-stage slots + MLX `witness_wprod` + endpoints: `~1.73 GPU-s/req` (W16R2 `2.264` minus its `0.53–0.62` old commits/opens).
- Small-receipt Metal `wide_ntt` (`1.508 s` wall, `106` calls): `~1.0–1.2 GPU-s/req`.
- Batch 3 Sparse-C Metal `first_fold` (`2.932 s` wall, `26` calls / `182` rounds): `~2.3–2.5 GPU-s/req`.
- Sum: **`~5.20 GPU-s/req`**, leaving only **`26.24%` raw GPU headroom** (`14.73 pp` / **`1.20×`** to W16R2's measured `88.49%` M3 Ultra steady saturation, or **`1.356×`** to `100%`).

### 5.2 Added GPU Load & Stream Throughput Ceilings (`priced, not measured`)

- **Batch 4 added GPU cost:** `892.86M` BLAKE3 compressions + `prepare` across `A/H/W2`. DRAM pass floor at `730 GB/s` is `~173 ms/req`; realistic Metal execution (chunked BLAKE3 + Merkle levels + mutex sync) is **`+0.30 to +0.75 GPU-s/req`** -> total **`5.50–5.95 GPU-s/req`**.
- **Standalone `w2_add_terms` added GPU cost:** **`+0.25 to +0.35 GPU-s/req`** -> combined total **`5.75–6.30 GPU-s/req`**.

Using J's measured active prover concurrency (`22.41` cores at `78.92%` host busy, up to `~25.5` cores at `~90%` host busy) vs. GPU ceilings at **W16R2's `88.49%` practical saturation** and **`100%` hard wall**:

| Scenario | Stream CPU-s/req | CPU-Bound Ceiling (`22.4c .. 25.5c`) | GPU-s/req | **GPU-Bound Ceiling (`88.5% .. 100%`)** | **Effective `min(CPU, GPU)` pos/s** | **Factor vs. BF16** | Bottleneck |
|---|---:|---:|---:|---:|---:|---:|---|
| **HEAD J (MEASURED)** | `158.1` | `18.15` *(meas)* .. `20.65` | `5.20` | `21.77 .. 24.60` | **`18.15`** *(meas)* | **`197.5×`** | CPU (GPU `73.8%`) |
| **After Batch 4 alone** *(priced, not measured)* | `93.1 – 98.6` | `29.1 – 35.1 pos/s` | `5.50 – 5.95` | **`19.0 – 20.6`** `@88.5%` .. **`21.5 – 23.3`** `@100%` | **`19.0 – 23.3 pos/s`** | **`154× – 189×`** | **GPU-BOUND** |
| **After Batch 4 + standalone `w2_add_terms` GPU** *(priced, not measured)* | `60.1 – 65.6` | `43.8 – 54.3 pos/s` | `5.75 – 6.30` | **`18.0 – 19.7`** `@88.5%` .. **`20.3 – 22.3`** `@100%` | **`18.0 – 22.3 pos/s`** | **`161× – 199×`** | **HARD GPU-BOUND** |
| *Memo: Batch 4 + Dense-C `first_fold` (gives `w2_add_terms` free)* *(priced, not measured)* | `60.1 – 65.6` | `43.8 – 54.3 pos/s` | `4.0 – 4.4` | **`25.7 – 28.3`** `@88.5%` .. **`29.1 – 32.0`** `@100%` | **`25.7 – 32.0 pos/s`** | **`112× – 139×`** | GPU-bound (unlocks both!) |

### 5.3 Takeaways for Priority Setting
1. **Batch 4 alone saturates the M3 Ultra GPU:** Because J only has `26.24%` raw GPU headroom (`1.20×` to W16R2's `88.5%` steady ceiling), Batch 4 flips the stream from CPU-bound to GPU-bound at **`~19.0–23.3 pos/s`** (`priced, not measured`), even though it removes `~60–65 CPU-s/req` and cuts 1-request latency by `~8–9 s`.
2. **Standalone GPU offload of `w2_add_terms` does NOT raise steady stream throughput once Batch 4 lands** — it lowers 1-request wall by `~4 s` and frees `~33 CPU-s/req`, but adds `+0.25–0.35 GPU-s/req` onto a saturated GPU (`18.0–22.3 pos/s`, `priced, not measured`).
3. **To push small-receipt stream throughput past `~23 pos/s`, GPU time per request must drop** — specifically replacing Sparse-C `first_fold` (`~2.4 GPU-s/req`) with Dense-folded `C` (`FIRST_FOLD_PRICING_AND_METAL_SKETCH.md:61-64`), which cuts `first_fold` GPU time by `2.83×` (`-1.5 to -1.7 GPU-s/req`) AND produces the `w2_add_terms` vector as a zero-extra-GPU byproduct (`~25.7–32.0 pos/s`, `priced, not measured`), OR shrinking first-stage column width (Victor's protocol lever, which reduces both `wide_ntt`/Batch 4 and `first_fold` GPU time).
4. **Verifier caveat:** Neither Batch 4 nor prover-side GPU `w2_add_terms` changes CPU guest verification (`11.43 s` / `69.22 CPU-s`, of which `w2_add_terms` is `33.22 CPU-s` = `48.0%`, capping through-verification rate at `9.01 pos/s` at 3 checker lanes).
