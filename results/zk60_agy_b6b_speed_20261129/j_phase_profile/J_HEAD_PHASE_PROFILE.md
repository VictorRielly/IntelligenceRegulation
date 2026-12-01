# Queue Item (4): Instrumented Trained J (`w16b6j-dev-only/1`) Phase Profile at `HEAD`

- **Date (UTC):** `2026-11-30` (report compiled `2026-12-01`)
- **Measured `HEAD` commit:** `1e96dc6b8b5593a34e7c6459cd8d11aa4a5d1c58` (identical `rust/` tree to `376feee55`, `git diff 376feee55..1e96dc6b8 -- rust/` empty)
- **Profile:** `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1` (`--dev-w16b6j-public-content-only`)
- **Instrumentation:** Timer-only isolated patch (`j_phase_clocks.patch`, `sha256 = 9b763673668b364fe507dd2574bce11141872104f4d2d5caacd163b8e62ad680`) measuring both wall-clock (`Instant::now()`) and process CPU-seconds (`clock_gettime(CLOCK_PROCESS_CPUTIME_ID)`), applied only to extracted isolated build copies; zero repository source edits.
- **Data & Runner:**
  - `J_HEAD_PHASE_PROFILE.json` (`60,607 B`, `sha256 = ae78b71e308e5b9a94435efee550d823b517ba5f7c8bfac6957e431f147b69ce`)
  - `profile_j_head.py` (`24,370 B`, `sha256 = de3dde8bce2319f178507a99c9d4f5b042a4a415e6b96d3f71eba3479b5feb6a`)

---

## 1. Executive Summary & Answer to Victor's Question

On one trained Shieldstral-3B T128 small-receipt **J** request (`31,307,052 B` proof + `5,362 B` statement = `31,312,414 B`, `28` segments, `97`-bit floor, `not-flagged`, accepted by an independent no-Metal CPU guest verifier), proving took **`37.962 s` wall** (`+1.5%` vs. uninstrumented `37.4 s`) and **`166.405 CPU-s`** (`4.38×` effective parallelism across `RAYON_NUM_THREADS=8`).

| Bucket | Prover Wall (s) | Wall % | Prover CPU (s) | CPU % | Eff. Par. |
|---|---:|---:|---:|---:|---:|
| **1. First stage (26 blocks: `source_A`, `source_H`, `M`, 598 slots)** | **19.105** | **50.33%** | **72.841** | **43.77%** | 3.81× |
| **2. Towers and W2 encoding (26 blocks)** | **12.116** | **31.92%** | **56.098** | **33.71%** | 4.63× |
| **3. Boundaries and J (Stage 0 commit + Stage 27 finish)** | **0.653** | **1.72%** | **2.736** | **1.64%** | 4.19× |
| **4. Everything else (block prep/witness, sealing pass, endpoints, wire)** | **6.087** | **16.03%** | **34.730** | **20.87%** | 5.71× |
| **Total (`prove_classify_run`)** | **37.962** | **100.00%** | **166.405** | **100.00%** | **4.38×** |

### Key Conclusions

1. **After Batches 1–3, the first stage is again larger than the tower stage in both wall and CPU.**
   Towers + W2 encoding dropped `4.15×` in wall time from Nov 29 (`50.36 s` -> `12.12 s`) and now take `31.9%` of wall / `33.7%` of CPU, whereas the unchanged first stage (`source_A`, `source_H`, `M`, 598 slots) takes `50.3%` of wall / `43.8%` of CPU.
2. **J's joint boundary compression is essentially free.**
   Merging the 27 boundary commitments into one (saving ~14.9 MB, `46.2 MB -> 31.3 MB`) costs **`0.653 s` wall (`1.72%`)** and **`2.736 CPU-s` (`1.64%`)** on the prover, and **`0.092 s` wall (`0.80%`) / `0.474 CPU-s` (`0.68%`)** on the CPU guest verifier.
3. **Why small-receipt streams are CPU-bound — two specific CPU hotspots consume `57.9%` of ALL proving CPU:**
   - **Wide-commit CPU BLAKE3 (`source_A + source_H + W2` column hash + leaf salt + Merkle):** **`62.92 CPU-s` (`37.81%` of all CPU)** and **`11.61 s` wall (`30.58%`)** — of which first-stage `source_A + source_H` alone is **`57.22 CPU-s` (`34.38%`)** / `10.67 s` wall (`28.10%`). Metal wide NTT for `source_A + source_H + W2` is already only `1.34 s` wall (`3.68 CPU-s`).
   - **`w2_add_terms` (W2 encoding inside block towers):** **`33.46 CPU-s` (`20.11%` of all CPU, `60.41%` of tower CPU)** and **`4.25 s` wall (`11.19%`)**, running at **`7.88×`** saturation on 8 Rayon cores! It is now the **#1 hotspot inside towers** (and **#1 on the CPU guest verifier** at `4.21 s` / `33.22 CPU-s` = `48.0%` of guest CPU).
4. **What this means for Victor's strategy vs. byte-neutral GPU offload:**
   - **Shrinking first-stage / opened-column width (protocol change):** `source_A + source_H` (`68.34 CPU-s`, `41.1%`) plus `first_fold + w2_add_terms + w2_commit` (`49.25 CPU-s`, `29.6%`) total **`117.59 CPU-s` (`70.7%` of all proving CPU)**, confirming Victor's intuition that a narrower first stage shrinks *both* stages together.
   - **Byte-neutral Metal GPU offload (zero protocol change):**
     - Offloading **`w2_add_terms`** removes up to **`~33.5 CPU-s` (`20.1%` of proving CPU)** and **`~4.2 s` wall** per request (`~25%` higher CPU-bound stream throughput).
     - Offloading **wide-commit BLAKE3 hashing / salting / Merkle (`A`, `H`, `W2`)** removes up to **`~62.9 CPU-s` (`37.8%` of proving CPU)** and **`~11.6 s` wall** per request.
     - Offloading **both** targets **`96.4 CPU-s` (`57.9%` of proving CPU)** and **`15.9 s` wall (`41.8%`)**, shifting a CPU-bound stream from `166.4 CPU-s/req` toward `~70 CPU-s/req` (`~2.4×` CPU headroom) and single-request wall toward `~22–24 s`.

---

## 2. Detailed Prover Breakdown

### 2.1 Bucket 1: First Stage (26 Blocks) — `19.105 s` wall (`50.33%`) | `72.841 CPU-s` (`43.77%`)

| Sub-phase | Intervals | Wall (s) | Wall % | CPU (s) | CPU % | Eff. Par. |
|---|---:|---:|---:|---:|---:|---:|
| `source_A` wide commit (pack + `TREE A`) | 26 | 6.794 | 17.90% | 32.113 | 19.30% | 4.73× |
| `source_H` wide commit (pack + `TREE H`) | 26 | 8.566 | 22.56% | 36.226 | 21.77% | 4.23× |
| `M` mask commit and open | 52 | 0.101 | 0.27% | 0.324 | 0.19% | 3.20× |
| 598 slot arguments (`23 × 26`; `313` Metal batches, `3,633` rounds, `2.060 s` Metal SC) | 598 | 3.644 | 9.60% | 4.177 | 2.51% | 1.15× |
| **Bucket 1 Total** | — | **19.105** | **50.33%** | **72.841** | **43.77%** | **3.81×** |

Inside `source_A` + `source_H` (`15.360 s` wall / `68.339 CPU-s`, `40.46%` wall / `41.07%` CPU):

| Wide-Commit Internal Step | `source_A` Wall / CPU (s) | `source_H` Wall / CPU (s) | Combined Wall (s) | Combined CPU (s) | Share of Total Prover CPU |
|---|---:|---:|---:|---:|---:|
| `pack_source` (CPU 1×) | 0.501 / 0.501 | 0.975 / 0.975 | 1.476 | 1.476 | 0.89% |
| `alloc` (CPU 1×) | 0.097 / 0.097 | 0.828 / 0.828 | 0.924 | 0.924 | 0.56% |
| `coset` (CPU 1×) | 0.188 / 0.188 | 0.191 / 0.191 | 0.379 | 0.379 | 0.23% |
| `prepare` (CPU Rayon) | 0.322 / 2.314 | 0.370 / 2.718 | 0.692 | 5.032 | 3.02% |
| **`ntt` (Metal GPU)** | **0.585 / 1.640** | **0.619 / 1.650** | **1.204** | **3.290** | **1.98%** |
| **`hash` (CPU BLAKE3 columns)** | **2.380 / 18.134** | **2.753 / 20.441** | **5.132** | **38.575** | **23.18%** |
| **`salt` (CPU BLAKE3 leaf salt)** | **2.217 / 5.430** | **2.316 / 5.536** | **4.533** | **10.966** | **6.59%** |
| **`merkle` (CPU BLAKE3 tree)** | **0.496 / 3.799** | **0.506 / 3.876** | **1.002** | **7.676** | **4.61%** |
| Unattributed wrapper | 0.008 / 0.011 | 0.009 / 0.011 | 0.017 | 0.022 | 0.01% |
| **Total `source_A + source_H`** | **6.794 / 32.113** | **8.566 / 36.226** | **15.360** | **68.339** | **41.07%** |

### 2.2 Bucket 2: Towers and W2 Encoding (26 Blocks) — `12.116 s` wall (`31.92%`) | `56.098 CPU-s` (`33.71%`)

| Sub-phase | Intervals | Wall (s) | Wall % | CPU (s) | CPU % | Eff. Par. |
|---|---:|---:|---:|---:|---:|---:|
| **`w2_batch` (total)** | **26** | **4.465** | **11.76%** | **33.887** | **20.36%** | **7.59×** |
| &nbsp;&nbsp;↳ `w2_add_terms` (CPU Rayon) | 26 | 4.246 | 11.19% | 33.464 | 20.11% | 7.88× |
| &nbsp;&nbsp;↳ `w2_generator_weights` (Metal wide NTT) | 26 | 0.141 | 0.37% | 0.342 | 0.21% | 2.43× |
| **`first` (total: `first_fold` + `w2_commit` + pack/open)** | **26** | **4.322** | **11.39%** | **15.417** | **9.26%** | **3.57×** |
| &nbsp;&nbsp;↳ `first_fold` (Metal sparse fold: `26` calls, `182` rounds, `0` fallbacks) | 26 | 2.936 | 7.73% | 8.599 | 5.17% | 2.93× |
| &nbsp;&nbsp;↳ `w2_commit` (`TREE W2`: Metal NTT `0.132 s`/`0.388 CPU-s`; CPU BLAKE3 hash+salt+merkle `0.944 s`/`5.699 CPU-s`) | 26 | 1.336 | 3.52% | 6.767 | 4.07% | 5.07× |
| &nbsp;&nbsp;↳ `switch_pack` + `open_old_columns` | 52 | 0.049 | 0.13% | 0.049 | 0.03% | 1.00× |
| `second` (`W3` fold + `TREE W3`; `W3` CPU NTT `0.265 s`/`2.037 CPU-s`) | 26 | 2.031 | 5.35% | 4.457 | 2.68% | 2.19× |
| `w3_batch` | 26 | 0.590 | 1.56% | 0.866 | 0.52% | 1.47× |
| `third` (`W4` fold + `TREE W4`) | 26 | 0.291 | 0.77% | 0.656 | 0.39% | 2.25× |
| `base` (`TREE BaseMask`) | 26 | 0.242 | 0.64% | 0.607 | 0.36% | 2.51× |
| `direct_tower_wire_encode` | 26 | 0.108 | 0.28% | 0.108 | 0.06% | 1.00× |
| `w4_batch` | 26 | 0.054 | 0.14% | 0.087 | 0.05% | 1.60× |
| `make_claims` + `bind_claims` + residual | — | 0.013 | 0.03% | 0.013 | 0.01% | 1.00× |
| **Bucket 2 Total** | — | **12.116** | **31.92%** | **56.098** | **33.71%** | **4.63×** |

### 2.3 Bucket 3: Boundaries and J — `0.653 s` wall (`1.72%`) | `2.736 CPU-s` (`1.64%`)

| Sub-phase | Wall (s) | Wall % | CPU (s) | CPU % |
|---|---:|---:|---:|---:|
| Stage 0: `j_boundary_commit` (`j_source_commit` `0.216 s`/`0.709 CPU-s` + `j_pair_prepare` `0.015 s`/`0.015 CPU-s`) | 0.231 | 0.61% | 0.724 | 0.43% |
| Stage 27: `j_boundary_finish` (`j_first_fold` `0.228 s`/`1.174 CPU-s`, `j_w2_batch` `0.087 s`/`0.471 CPU-s`, `j_w2_commit` `0.051 s`/`0.263 CPU-s`, `j_second` `0.031 s`/`0.055 CPU-s`, `j_w3/w4/third/base/bind` `0.026 s`/`0.049 CPU-s`) | 0.423 | 1.11% | 2.012 | 1.21% |
| **Bucket 3 Total** | **0.653** | **1.72%** | **2.736** | **1.64%** |

### 2.4 Bucket 4: Everything Else — `6.087 s` wall (`16.03%`) | `34.730 CPU-s` (`20.87%`)

| Sub-phase | Intervals | Wall (s) | Wall % | CPU (s) | CPU % | Eff. Par. |
|---|---:|---:|---:|---:|---:|---:|
| `block_prep_and_witness_sealed` | 26 | 3.328 | 8.77% | 19.143 | 11.50% | 5.75× |
| `run_sealing_pass` | 1 | 1.734 | 4.57% | 11.491 | 6.91% | 6.63× |
| `other_block_marks` (A/H witness plane alloc, lookup histograms, LogUp helper inverses, S2 drops) | 208 | 0.814 | 2.15% | 3.800 | 2.28% | 4.67× |
| `block_frame_encode_and_sink` | 26 | 0.051 | 0.13% | 0.052 | 0.03% | 1.02× |
| `stage_in_c_prove` + `pack_input_frame` | 2 | 0.047 | 0.12% | 0.169 | 0.10% | 3.58× |
| `stage_out_c_prove` + `pack_output_frame` | 2 | 0.045 | 0.12% | 0.054 | 0.03% | 1.20× |
| `ntt_tables` + unattributed run overhead | — | 0.068 | 0.18% | 0.021 | 0.01% | — |
| **Bucket 4 Total** | — | **6.087** | **16.03%** | **34.730** | **20.87%** | **5.71×** |

---

## 3. Metal GPU & Residency Counters (Prover)

- **Wide Metal NTT (`metal_wide_total`):** `106` calls (`210` chunks, `3,946` rows, `4,874,829,824` words), **`1.508 s`**, **`0` fallbacks** (`104` calls / `1.397 s` inside blocks 1–26; `1` call in Stage 0 `J_commit_Joint`; `1` call in Stage 27 `J_finish_W2`).
- **Metal sparse `first_fold` (`metal_first_fold_total`):** `26` calls, `182` rounds, **`2.932 s`**, **`0` fallbacks**.
- **Slot table routing (`a12_trained_blocks`):** `286/286` `device` builds (`0` host declines, `0` data copies, `52` mapped data views, `442` resident data hits, `3,926` device tables, `728` host tables alongside).
- **Metal sumcheck (`slots`):** `313` batches, `3,633` rounds, `2.060 s`.

---

## 4. Independent No-Metal CPU Guest Verification

Verified with a separate CPU-only binary compiled without Metal (`HL_GPU=0`, `HL_GPU_REQUIRED=0`, `RAYON_NUM_THREADS=8`, verified no `Metal.framework` linkage):

- **Verdict:** **ACCEPTED** (`event = classified`, `verdict = not-flagged`, `whole_run_floor_bits = 97`, `published_by = this verifier`)
- **Model pin:** `trained_statement_identity = a7d627c37ed1d9d734d5466f1d10371621d32786a2d23757945811488bdf0600`
- **Verify totals:** **`11.425 s` wall** | **`69.215 CPU-s`** (`6.06×` eff. parallelism)

| Guest Verifier Phase | Wall (s) | Wall % | CPU (s) | CPU % | Eff. Par. |
|---|---:|---:|---:|---:|---:|
| `block/compact: verify tower` (26 blocks) | 6.133 | 53.68% | 36.672 | 52.98% | 5.98× |
| &nbsp;&nbsp;↳ `verify_w2_batch` (`w2_add_terms`: **`4.214 s` / `33.224 CPU-s`**, `w2_generator_weights`: `1.275 s` / `2.626 CPU-s`) | 5.496 | 48.10% | 35.858 | 51.81% | 6.52× |
| &nbsp;&nbsp;↳ `verify_w3_replay` + `verify_base` + `verify_first_replay` + `verify_w4_replay` | 0.630 | 5.51% | 0.805 | 1.16% | 1.28× |
| `block/run: block load + statement check` (26 blocks) | 1.802 | 15.77% | 12.130 | 17.53% | 6.73× |
| `verify_pre_header` | 1.685 | 14.75% | 11.124 | 16.07% | 6.60× |
| 598 slot arguments (26 blocks) | 1.139 | 9.97% | 6.108 | 8.82% | 5.36× |
| `block/transcript header + A/H roots` + `M` + wire decode | 0.408 | 3.57% | 1.855 | 2.68% | 4.55× |
| `j_boundary_verify_finish` + `begin` (`j_verify_first_replay` `0.076 s`/`0.451 CPU-s`) | 0.092 | 0.80% | 0.474 | 0.68% | 5.16× |
| `stage_out_c_verify` + `unpack_output_frame` + residual | 0.166 | 1.45% | 0.852 | 1.23% | — |
| **Total (`verify`)** | **11.425** | **100.00%** | **69.215** | **100.00%** | **6.06×** |

---

## 5. Verification, Receipt Digests & Resource Guard Ledger

| Guard Job | Class | Run ID | Exit | Child Wall | Peak RSS | Peak VRAM | Key Artifact / Digest |
|---|---|---|---:|---:|---:|---:|---|
| `agy-j-phase-prover-build` | `build` | `617032c7220f` | 0 | 68 s | 2.05 GiB | — | Metal prover bin `sha256 = 3be913cd08db453fbe144752e572d60971212f771bb3b09daa033d26848a61f3` |
| `agy-j-phase-guest-build` | `build` | `3ad8ce67d9c0` | 0 | 64 s | 1.83 GiB | — | No-Metal CPU guest bin `sha256 = e24108a70b5ae62c3f2aab52021ff1a3c8ec2afd28c3e78e00d880ac1d3cdf94` |
| `agy-j-phase-fixture-v2` | `cpu` | `69f03b558d72` | 0 | 8 s | 27.31 GiB | — | 52 activation files; `content_ids_sha256 = cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136`, `activation_inventory_sha256 = 8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c` |
| `agy-j-phase-prove` | `gpu` | `9d6923c0a330` | 0 | 74 s | 6.81 GiB | 4,150 MiB | `prove_seconds = 37.962 s`, `receipt_bytes = 31,307,052 B`, `frame_set_sha256 = d733ffd3f0679d74736eec505ad1a10c14be0d2a934c660e5d2ec00329a630f1`, `log_sha256 = de90c1aaca6550b3988897f81ab01791303b71ca94445d1af6c6275f2165dff3` |
| `agy-j-phase-verify` | `cpu` | `02a8c3ac2fc6` | 0 | 74 s | 1.79 GiB | — | ACCEPTED `not-flagged`, `verify_seconds = 11.425 s`, `statement_sha256 = c0b64be0b81751dc20c0d88e0a8a1c3d9a2afe2b6d7057d9bfd7c713bab23976` (`5,362 B`), `log_sha256 = aa11fb8e541f58aaf7bbbb332f266d1805a40df20229af23e1b42bd5c96b7cd4` |
