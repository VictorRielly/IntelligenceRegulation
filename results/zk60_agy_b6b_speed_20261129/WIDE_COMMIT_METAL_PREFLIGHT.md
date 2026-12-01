# Batch 4 (`WideOracleCommitter` + `metal_wide_commit.rs`) — Source Preflight & Memory Budget

- **Scope & Honesty (D62 / D86):** Source implementation, portable algebra tests, `wide/native` CPU tests (including fixed-seed RNG draw-order & commitment parity), guarded `--class light` multi-config typechecks, 4-feature `rustc` selector matrix, and bidirectional patch checks **only**. **No `--class gpu` / `--class heavy` lock was taken, and no Metal hardware execution, kernel timing, or D65/D86 throughput improvement is claimed here.** Hardware execution is staged behind Astra's matched stream + D86 baselines, Sol's CPU profile + J3, and Batch 3's Metal gate.
- **Profile Note:** `w16b6b-dev-only` (`/1` and `/2`) are unregistered public-content development profiles, not production or privacy acceptances.
- **Base Commit:** Merged `speed/d84-2` (`d46a0e5f72e0b516dbaf55fa1d9e8e70d51ed0f8`, native tree `81983e1a0551810e6316e054e6885e7d6dbc1fba`) + Batch 3 (`bat_metal_hook_on_d84_2.patch` + Sol's `D84_3_CHECKED_OWNER.patch` & `D84_3_STRUCTURAL_FOLD.patch` + `first_fold_metal_hook_on_d84_3_cpu.patch`). Composes cleanly (zero overlapping files) with Sol's `D84_4_COLUMN_WORKSPACE.patch` (`b2899824...` in `zkp-core/src/pcs.rs`).

---

## 1. Design Summary & Compliance with All Five Batch 4 Conditions (`2026-11-30T00:33:48Z`)

| Condition | Implementation & Verification |
|---|---|
| **(1) Randomness stays on CPU** (`OracleKernel.lean` pre-drawn salting model) | `Oracle::commit_with_committer` pre-draws all `domain` 32-byte salts from `Coins` on CPU in the exact contiguous order of `Oracle::commit_with` before invoking `WideOracleCommitter::commit_oracle`. `source_with_committer` and `commit_switch_with_committer` draw `pads` and `mask` in the exact same order. Zero RNG runs on the GPU. Proven at fixed seed by `wide/row_fold/native/tests.rs::committer_preserves_fixed_seed_rng_order_roots_and_proof` (identical `encoded`, `salts`, `tree.levels`, `root`, `mask`, `TowerProof`, and post-call RNG word). |
| **(2) Metal BLAKE3 word-for-word vs `blake3` crate** | Self-contained `b3_compress` in `WIDE_COMMIT_MSL` (keyed & unkeyed single-chunk `<= 1,024 B`, `CHUNK_START=1`, `CHUNK_END=2`, `ROOT=8`, `KEYED_HASH=16`, `t=0`). Directly tested by `metal_blake3_single_chunk_for_test` in both `metal_wide_commit::tests` and `b6b_wide_commit_metal_eq.rs::blake3_single_chunk_matches_crate_word_for_word` across 34 lengths (`0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 62, 63, 64, 65, 66, 127, 128, 129, 191, 192, 193, 255, 256, 257, 288, 336, 511, 512, 513, 544, 1022, 1023, 1024` B) × 6 key modes (unkeyed + real `HashTag::for_profile` `source-a` column/leaf/node, `source-h` column, `switch-w2` column), plus `1025 B` refusal. |
| **(3) Byte-identical roots, leaves, & every opened path** | `b6b_wide_commit_metal_eq.rs` verifies `encoded`, every level of `MerkleTree::levels` (salted leaves, internal nodes, root), and opened `tree.path(at)` + `MerkleTree::verify_path_keyed` against `CpuWideOracleCommitter` on: (a) 12 edge shapes (`code_log=0..13`, `rows=1..128`, Goldilocks boundaries `0, 1, P-1, P-2`, `pads=0` and `>0`, `extra_rows=0` and `2`, keyed & unkeyed) under both default chunking and forced 8-row streaming (`max_chunk_bytes=1`); (b) exact installed `/2` `A` (`36×2^21`, 288 B/col), `H` (`42×2^21`, 336 B/col), and `W2` (`68×2^18`, 544 B/col); (c) full combined Batch 3+4 `Tower::prove_with_all_backends` verified on CPU `Tower::verify`. |
| **(4) Verifier unchanged, GPU discipline, zero edits to `metal.rs` & `zkp-core/`** | Zero edits to `src/gpu/metal.rs`, `zkp-core/`, `Tower::verify`, `block_compact::verify`, or any replay path. `WideCommitBackendMode` compiles Metal only under `all(feature = "gpu-metal", not(feature = "gpu-cuda"))`, honors `HL_GPU=0/1`, `HL_GPU_REQUIRED=0/1`, `HL_B6B_WIDE_COMMIT=auto|cpu|metal`, and `HL_B6B_WIDE_NTT=cpu*`. Semantic errors (`NonCanonical` checked on all 4 input slices on GPU, `Geometry`, `Allocation`) fail immediately with **zero CPU fallback**; all 5 `CommitFault` points (`Begin`, `Chunk(0)`, `Chunk(1)`, `BeforeMerkle`, `BeforeDownload`) and `physical_rows > 128` (`> 1,024 B`) cleanly fall back to `CpuWideOracleCommitter` under `HL_GPU_REQUIRED=0` and fail closed with `WideCommitError::Backend` under `HL_GPU_REQUIRED=1`. |
| **(5) Memory budget vs Batch 2 (`6.88 GiB` RSS / `3,655 MiB` GPU)** | Detailed 1-request and 6-lane budget in §3 below (`[MODEL]` until hardware gate runs). |

---

## 2. Streaming Architecture on Existing `metal_wide.rs` Buffers

`metal_wide_commit.rs` acquires `metal_wide::acquire_wide_ntt_session` to reuse the existing `256 + 256 = 512 MiB` `ScratchPair` (`pair.src`, `pair.dst`), twiddle cache, and `k_wide_ntt_{head,tail}` pipelines with zero duplicate scratch buffers:

1. **Row chunking:** Non-final chunks are strictly positive multiples of `8` rows (`= 64 B = 1` BLAKE3 compression block):
   - `A` (`36 rows × 2^21`, `288 B/col`, `576 MiB`): 3 chunks (`16 + 16 + 4` rows, `5` BLAKE3 blocks/col).
   - `H` (`42 rows × 2^21`, `336 B/col`, `672 MiB`): 3 chunks (`16 + 16 + 10` rows, `6` BLAKE3 blocks/col).
   - `W2` (`68 rows × 2^18`, `544 B/col`, `136 MiB`): **1 single chunk** (`68` rows, `9` BLAKE3 blocks/col).
2. **Per-chunk fused command buffer:**
   - Host uploads only the compact raw slice `c_rows × (width + pads_per_row)` into `pair.dst` (no host zero-fill of the upper half, no host coset multiply).
   - `k_prepare_coeffs_coset` (`pair.dst -> pair.src`): checks canonicality `< GL_P` of every word in `base_message`, `base_pads`, `extra_message`, and `extra_pads` into atomic `flag_buf`, forms `D(z) + (z^width - 1)P(z)`, and multiplies by cached `coset_buf[col]` (skipping multiplication on zero tail).
   - `session.encode_forward_ntt` (`pair.src -> pair.dst`, or stays in `pair.src` when `code_log == 0`).
   - Non-final chunk: `k_blake3_col_chunk` reads coalesced `enc_buf` and stores running 32-byte `cv` into `merkle_buf[0..domain]` (aliasing `levels[0]`).
   - Final chunk: `salts_buf` (`domain × 32 B`) is allocated and uploaded right before the final CB; `k_blake3_col_final_and_salt` resumes `cv` from `merkle_buf[0..domain]`, finishes column BLAKE3, immediately salts with `salts_buf[col]` under `leaf_key` in registers, and writes salted leaves back to `merkle_buf[0..domain]`; `code_log` dispatches of `k_merkle_level` compute levels `1..=code_log` in the same CB.
   - Immediately on CB completion: `drop(salts_buf)` frees `64 MiB` (`A`/`H`) before downloading `enc_buf` into `encoded` and copying `merkle_buf` into `MerkleTree { levels }`; `drop(merkle_buf)` and `drop(flag_buf)` execute **before** releasing `WideNttSession`'s mutex (`0 MiB` transient buffers linger).

---

## 3. Memory Budget vs Single-Request (`6.88 GiB` / `3,655 MiB`) & Measured 6-Lane Stream (`131.09 GiB` / `7,548 MiB`) `[MODEL]`

Measured `speed/d84-2` (`806a0d641`) baselines:
- **Single request (`D84_BATCH2_TRAINED_RESULT.json`):** Peak RSS `6.88 GiB`, Peak GPU `3,655 MiB` (already includes `metal_wide.rs`'s `256 + 256 = 512 MiB` `ScratchPair` and `twiddles` cache).
- **Matched 6-lane stream (`D65_MATCHED_STREAM.json`, guard `095efd276db5`, per `01:10:33Z`):** Peak RSS **`131.09 GiB`**, Peak GPU **`7,548 MiB`** (vs installed W16R2 `101.94 GiB` RSS / `18,449 MiB` GPU — `+29.15 GiB` gap, exceeding 128 GB). Every part below explicitly states whether it raises or lowers 6-lane peak memory against **`131.09 GiB` / `7,548 MiB`**.

### 3.1 Batch 4 Delta Components (Installed `/2` Profile)

| Component | Scope | Size (`A`/`H`, `code_log=21`) | Size (`W2`, `code_log=18`) | Lifecycle & 6-Lane Direction |
|---|---|---:|---:|---|
| `ScratchPair` (`src + dst`) | Shared in `metal_wide.rs` | `512 MiB` (already in baseline -> **`+0 MiB`**) | `512 MiB` (**`+0 MiB`**) | Reused existing mutex-guarded scratch (`+0 MiB`) |
| Coset powers cache (`cosets`) | Persistent process-wide | `16 MiB` (`2^21`) | `2 MiB` (`2^18`) | **Raises** persistent GPU/RSS by **`+19 MiB`** total across all 6 lanes |
| `merkle_buf` (aliases `cv_buf` + all tree levels) | Transient per-commit (under `WideNttSession` mutex) | `128 MiB` (`(2^22 - 1) × 32 B`) | `16 MiB` (`(2^19 - 1) × 32 B`) | **Raises** transient GPU/RSS by **`+128 MiB`** total across all 6 lanes (1 lane at a time; `0 MiB` lingering) |
| `salts_buf` (CPU-drawn salts upload) | Transient final chunk only (under `WideNttSession` mutex) | `64 MiB` (`2^21 × 32 B`) | `8 MiB` (`2^18 × 32 B`) | **Raises** transient GPU/RSS by **`+64 MiB`** total across all 6 lanes (freed BEFORE host `MerkleTree` allocation) |
| `flag_buf` | Transient per-commit | `4 B` | `4 B` | Freed before unlock |
| Host `coset` `Vec<Fp>` eliminated per lane | Saved host transient | `-16 MiB/lane` (`-96 MiB` across 6 lanes) | `-2 MiB/lane` | **Lowers** host RSS by `-16 MiB` (1 req) / up to `-96 MiB` (6 lanes) |
| Host `~109M` per-tile `Vec<u8>` allocs eliminated | Saved host churn | Eliminated on Metal path | Eliminated on Metal path | Already removed on CPU path by Sol's Batch 3 `D84_4_COLUMN_WORKSPACE.patch` |

- **Explicit memory-raising disclosure (Batch 4 alone):** During the final CB of `A` or `H` commit, Batch 4 **raises** peak GPU memory by **`+211 MiB` (`+0.21 GiB`)** transiently (`+19 MiB` persistent) across **all 6 lanes combined** (NOT `6×`, because `WideNttSession` mutex limits `merkle_buf + salts_buf` to at most ONE lane at a time). Net 6-lane RSS delta of Batch 4 alone is **`+0.12 GiB` to `+0.21 GiB`** (`+211 MiB` GPU/shared minus up to `-96 MiB` eliminated host `coset` Vecs).
- **Phase disjointness with Batch 3 (`metal_first_fold.rs`):** `Oracle::commit_with_committer` (`A`, `H`, `W2`) NEVER overlaps `first_fold` (`1,315 MiB` transient) on the same lane; across different lanes, at most one lane holds `+192 MiB` commit buffers while another runs `first_fold`.

### 3.2 Projected 1-Request & 6-Lane Stream Memory Budget vs `131.09 GiB` / `7,548 MiB` `[MODEL]`

| Configuration | 1-Req RSS / GPU (vs `6.88 GiB` / `3,655 MiB`) | 6-Lane Peak RSS (vs **`131.09 GiB`**) | 6-Lane Peak GPU (vs **`7,548 MiB`**) | Net 6-Lane RSS Delta vs `131.09 GiB` |
|---|---|---|---|---|
| **Batch 2 (`speed/d84-2`, MEASURED)** | `6.88 GiB` / `3,655 MiB` | **`131.09 GiB`** | **`7,548 MiB`** | `0.00 GiB` (baseline) |
| **Batch 3 pinned (`dad3c0c6...`, unserialized `first_fold` + `D84_4_COLUMN_WORKSPACE`) `[MODEL]`** | `~7.1-7.5 GiB` / `~4,400-5,000 MiB` | `~128-133 GiB` (worst-case 6-lane overlap **raises** live fold by `+1.70 GiB`, offset by `~4-5 GiB` `libmalloc` churn removal) | `~12,000-15,200 MiB` (**raises** up to `+7.70 GiB` if all 6 overlap) | `~-3 to +2 GiB` (`first_fold` raises `+1.70 GiB` unserialized) |
| **Batch 3 + `FoldSlotGate` (`022f3bbb...`, `HL_B6B_FIRST_FOLD_SLOTS=1`) `[MODEL]`** | `~7.1-7.5 GiB` / `~4,400-5,000 MiB` | **`~121-123 GiB`** (`-4.72 GiB` live fold + `~4-5 GiB` `libmalloc` churn removal) | `~8,830 MiB` (`+1.28 GiB` cap) | **`~-8 to -10 GiB`** (fits 128 GB) |
| **Batch 4 standalone delta (`2608aca8...`) `[MODEL]`** | `+0.19 GiB` / `+211 MiB` (`~7.07 GiB` / `~3,866 MiB`) | **`+0.12 to +0.21 GiB`** (**raises** slightly across all 6 lanes; mutex-capped) | **`+211 MiB`** (`+19 MiB` persistent) | **`+0.12 to +0.21 GiB`** (explicitly raises) |
| **Batch 3 + `FoldSlotGate` + Batch 4 (`2608aca8...`) `[MODEL]`** | `~7.1-7.5 GiB` / `~4,400-5,000 MiB` | **`~121-123 GiB`** | `~9,040 MiB` (`+1.49 GiB` cap) | **`~-8 to -10 GiB`** (fits 128 GB) |
| **+ Proposed zero-protocol-change host cleanup (`Source::data` zero-copy `-3.77 GiB` + early drop of `a_wide`/`h_wide` `-1.32 GiB`) `[MODEL]`** | `~6.3-6.7 GiB` / `~4,400-5,000 MiB` | **`~116-118 GiB`** | `~9,040 MiB` | **`~-13 to -15 GiB`** (comfortably fits 128 GB) |

### 3.3 Root-Cause Breakdown of Compact `/2`'s `+29.15 GiB` Gap (`131.09 GiB` vs Installed `101.94 GiB`)

Both arms in `D65_MATCHED_STREAM.json` share the same 6-lane resident base (`~8 GiB` blocks/tables + `~15 GiB` 2 MLX writers + `~66 GiB` 6 lanes' witness caches + `~13 GiB` baseline runtime/installed active blocks = `101.94 GiB`). On compact `/2`, each active lane adds:
1. **Duplicate `Source::data` (`block_compact.rs:73-98`, `source.rs:86`):** `a_data`/`h_data` are allocated at full legacy `lay.a_rows`/`lay.h_rows` (`~304 + 339 = 643 MiB/lane`), `data.truncate(mask_base * n)` does not free trailing capacity, and `prepare_data_and_site_masks` clones `native_data.to_vec()` into `commitment.message` (`288 + 320 MiB`). **`~3.77 GiB` across 6 lanes** of 100% duplicate data!
2. **`a_wide.commitment` + `h_wide.commitment` (`2,240 MiB/lane` = `13.13 GiB` across 6 lanes)** held by reference (`protocol.rs:4281`, `tower.rs:601`) across `W2`/`BAT`/`W3`/`W4`/`BASE` (`225 MiB/lane` = **`1.32 GiB` overlap** across 6 lanes) instead of dropping right after `prove_first`.
3. **`first_fold` dense `Vec<Fp2>` (`1,024 MiB/lane` = `6.00 GiB` across 6 lanes)** — addressed by `FoldSlotGate` (`-4.72 GiB`).
4. **A12 `resident_compact_rows` pooled shared buffers (`~600 MiB/lane` = `3.51 GiB` across 6 lanes)**.
5. **`libmalloc` fragmentation (`~4.5 GiB`)** from `~5.9B` tiny per-column `Vec<u8>` allocs in `hash_columns_keyed` — addressed by Sol's `D84_4_COLUMN_WORKSPACE.patch`.
Sum: `~24.6 GiB` live compact-block delta + `~4.5 GiB` `libmalloc` churn ≈ **`+29.1 GiB`** (matching measured `131.09 - 101.94 = +29.15 GiB`).

---

## 4. Verified Source-Only Preflight Results

| Check | Result | Evidence |
|---|---|---|
| Portable `wide/wide_claim.rs` (`rustc --edition 2021 --test`) | **26/26 PASS** (`0.08 s`, 0 warnings) | Verified directly |
| `wide/native --tests` (`cargo test --offline -j 1`) | **35/35 PASS** (`0.05 s`, 0 warnings) | Guard `3ecd11d7482a` (`--class light`, `exit=0`, `peak_rss=0.83G`), incl. `committer_preserves_fixed_seed_rng_order_roots_and_proof` |
| Guarded 4-config typecheck (`wide` no-default + native, `hashline` CPU-only + `gpu-metal`, `--lib` + `b6b_wide_commit_metal_eq`, `b6b_first_fold_metal_eq`, `b6b_bat_metal_eq`) | **4/4 PASS** (0 errors, 0 warnings in all new/modified files) | Guard `3ecd11d7482a` (`--class light`, `child_wall=22s`, `peak_rss=0.83G`) |
| 4-feature `rustc` selector matrix (`cpu`, `metal`, `cuda`, `cuda_and_metal` × `HL_GPU` × `HL_GPU_REQUIRED` × `HL_B6B_WIDE_COMMIT` × `HL_B6B_WIDE_NTT`) | **1,584/1,584 PASS** | `selector_sha256=d8d6c878ab6f03390e0c1a1f8d05a26a3a7df2a4928754fc21cc9935703baaeb` |
| Patch apply/reverse & hygiene on `d46a0e5f7` | **PASS** (stacked == combined byte-for-byte `38b2ffb0...`; composes cleanly with Sol `D84_4_COLUMN_WORKSPACE.patch`; 27/27 original `hashline/tests/` intact; 0 edits to `metal.rs` or `zkp-core/`; zero home-path leaks) | Verified in clean detached worktree |
| Bonus catch during `--profile test` check | Fixed 1-line E0502 unit-test borrow error in Batch 3's `metal_first_fold.rs:1868` (`bad_a[bad_a.len() - 1]`) and refreshed both Batch 3 patches | Updated Batch 3 SHA-256s listed below |

---

## 5. Deliverable Inventory (SHA-256)

| File | Description | SHA-256 |
|---|---|---|
| `results/zk60_agy_b6b_speed_20261129/wide_commit_metal_on_d84_3.patch` | Pure 7-file Batch 4 delta on top of Batch 3 (`+2315/-18`) | `2608aca8b794cb9280a184652f9f5895d1278ade69c8c9636b5d83e891e96623` |
| `results/zk60_agy_b6b_speed_20261129/speed_d84_4_combined_on_d84_2.patch` | Full 13-file combined Batch 3 + Batch 4 candidate on `d46a0e5f7` (`+5439/-120`) | `088b5cc1c7977395af176819f68d5b5f24f49e4d3186323bb46c09574687eecf` |
| `results/zk60_agy_b6b_speed_20261129/b6b_wide_commit_metal_eq.rs` | Standalone BLAKE3 + edge + fault + installed `/2` `A`/`H`/`W2` + Batch 3+4 Tower gate | `733f0f3cf824e030036d09816c336ee53e3eb8996565717ad62117ed6087db02` |
| `results/zk60_agy_b6b_speed_20261129/run_wide_commit_metal_gate.sh` | Guarded `--class gpu` hardware gate runner (queued after Batch 3) | `a246769cb9dc86391fbd11f4ff4e47030e30f426f9dbd655bffe8d776257352c` |
| `results/zk60_agy_b6b_speed_20261129/first_fold_metal_hook_on_d84_3_cpu.patch` | Pinned Batch 3 pure delta (1-line `metal_first_fold.rs:1868` unit-test E0502 fix) | `dad3c0c65fe45c7eeaebfadba60856dc0745e6cb016a9c51aec41a3a58cfb69e` |
| `results/zk60_agy_b6b_speed_20261129/speed_d84_3_combined_on_d84_2.patch` | Pinned Batch 3 combined candidate on `d46a0e5f7` (`+3129/-107`) | `c6e4effa4fc32c39e1511e41e1b6db5a56428a445155c202f860205baf084007` |
| `results/zk60_agy_b6b_speed_20261129/first_fold_slot_gate_on_d84_3.patch` | Staged optional 1-file (`+135/-4`) `FoldSlotGate` concurrency cap (`HL_B6B_FIRST_FOLD_SLOTS=1`) flipping 6-lane fold RSS from `+1.70 GiB` to `-4.72 GiB` | `022f3bbbfd36f69adce55034e0ec8b4149b8fd0e829a1001aad0fde937ca4a5a` |
