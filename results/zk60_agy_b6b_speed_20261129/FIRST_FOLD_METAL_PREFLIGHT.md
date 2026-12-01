# Speed Batch 3 First-Fold Metal Backend — Source Preflight, Interface Alignment & Memory Budget (`w16b6b-dev-only`)

**Scope & Profile Label:** Unregistered public-content development profiles `w16b6b-dev-only/1` and `w16b6b-dev-only/2` (not production, no privacy acceptance, no Lean soundness proof). **This report is a source, metadata, portable-algebra, selector-matrix, and patch-apply preflight only — no Metal hardware execution, trained proof, or throughput claim is made yet.** Hardware GPU equivalence, installed `/2` (`36+40 x 2^20`) wall/CPU-s timing, and combined Batch 3 tower verification are staged in `run_first_fold_metal_gate.sh` to run under the shared `--class gpu` guard once Astra's `speed/d84-2` gate and D65/D86 matched stream + baselines complete.

## Architecture & Batch 3 File Split (Zero Edits to `src/gpu/metal.rs`, `dense.rs`, `round_kernel.rs`, or Verifiers)

Built directly on top of `speed/d84-2` (`806a0d64124d854cf018e0e58009fd701baf4ec3`) + our reviewed BAT Metal hook (`bat_metal_hook_on_d84_2.patch`, `5e876d79...`) + Sol's two D84-3 CPU work reductions (`D84_3_CHECKED_OWNER.patch`, `bd3dc6f7...`; `D84_3_STRUCTURAL_FOLD.patch`, `3c028a88...`):

- **Pure additive hook delta (`first_fold_metal_hook_on_d84_3_cpu.patch`, 6 files, `+2315/-18`):**
  1. `ops/zkp-mvp/gpu-metal/wide/row_fold.rs`: adds `FoldError::Backend`, `FoldTerm<'a>`, `RowFoldBackendError`, `RowFoldSession` (`round(&mut self, prefix: &[Fp2])`, `fold_rows(&mut self, x: Fp2)`, `finish(self: Box<Self>)`), `RowFoldBackend`, `CpuRowFoldBackend`, `cpu_resume_session`, read-only `Batch` accessors (`a_rows`, `h_rows`, `total_rows`, `extent`, `width`, `rounds`, `terms_iter`), `prove_with`, and `prove_checked_with`.
     - `prove_with_input_and_backend` executes in order: geometry check -> `input.admit_words()?` (zero-cost on Sol's `CheckedFoldSource`, full canonical check on raw `Source`) -> `Mask::new` -> `backend.begin` **before** `start(..., tr)` mutates the transcript.
     - Protocol state (`Mask`, `Transcript`, `start`/`advance`, `ProverSum`, and terminal `BaseRows::terminal(&pending.point)` pad dot) stays in `wide/row_fold.rs`. `CpuRowFoldBackend` and `cpu_resume_session` delegate directly to Sol's `dense::CpuMessage` (zero duplicate CPU fold code, zero edits to `dense.rs` or `round_kernel.rs`).
     - `replay` and all verifier paths are untouched.
  2. `ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs`: maps `FoldError::Backend => Error::Backend` and adds `Geometry::prove_first_with_fold` (passing `first_fold` into `prove_checked_with`). `CheckedFoldSource` and all `replay*`/`verify*` paths are untouched.
  3. `ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower.rs`: adds `Tower::prove_with_backends` and `Tower::prove_attached_with_backends` passing `(encoder, bat_encoder, first_fold)`; all legacy `prove*` and CPU-only `verify*` methods keep backwards-compatible defaults.
  4. `ops/zkp-mvp/gpu-metal/hashline/src/gpu/mod.rs`: exposes `pub mod metal_first_fold;`.
  5. `ops/zkp-mvp/gpu-metal/hashline/src/gpu/metal_first_fold.rs` (NEW): standalone Metal prover backend with zero edits to `src/gpu/metal.rs`.
     - **GPU discipline:** compiled only under `all(feature = "gpu-metal", not(feature = "gpu-cuda"))`; runtime selection via `FirstFoldBackendMode::from_env` (`HL_B6B_FIRST_FOLD=auto|cpu|metal`, active only when `HL_GPU=1`). Thread-local `CommandQueue` (no cross-lane serialization). Per-session unpooled `MTLStorageModeShared` buffers (`0 MiB` lingering outside `first_fold`).
     - **6 self-contained MSL kernels matching Sol's structural-zero shortcut algebraically:**
       - `k_sparse_round_r0_fp`: Round 0 base-field `Fp` (`fp2_mul_base`), right lane skipped whenever `r1 >= total_rows` (eliding `58,327,040` zero-right-lane pointed cells on `/2`), flattened into uniform `<= 4096`-word tiles (`256` threads/TG, coalesced loads, `eq(hi)` in `tg_hi[16]`, `eq(lo)` in registers, deterministic ascending host partial sum).
       - `k_fold_r0_paired`: Round 0 fold materializing only the `paired0 = total_rows - extent / 2` live-right-partner rows (`12 x 16 MiB = 192 MiB` on `/2`, vs `1,024 MiB` naive).
       - `k_sparse_round_r1_mixed`: Round 1 reads `Fp2` for `row < paired0` and base-field `Fp` (`8 B`, `fp2_mul_base`) for deferred rows `row >= paired0` (`52/64` rows on `/2`), applying `one_minus_x0 = 1 - x_0` once per tile lane in thread 0.
       - `k_fold_r1_mixed`: Round 1 fold materializing `extent / 4` rows (`32 x 16 MiB = 512 MiB` on `/2`) directly into `msg_buf` using Sol's exact factored weights `one_minus_x = 1 - x_1`, `left_base = (1 - x_1)(1 - x_0)`, `right_base = x_1(1 - x_0)` (zero division even at `x_0 in {0, 1}`; zero `Fp2 x Fp2` multiplies on the `20/32` deferred-both rows), immediately dropping `a_buf + h_buf + r0_paired_buf` (`-800 MiB`).
       - `k_sparse_round_fp2` + race-free in-place `k_shrink_fp2` for Rounds `2..k-1`, with `fold(r - 1)` + `round(r)` fused into one command buffer per round (`8` CBs/block total; no redundant GPU canonical rescan on `CheckedFoldSource`).
     - **Fallback & fail-closed checkpointing (matching Sol's 2026-11-30T00:08:24Z invariant):** drops all GPU buffers (`self.mode = SessionMode::Empty`) before returning or rebuilding CPU state via `cpu_resume_session`. Under `HL_GPU_REQUIRED=1`, fails closed with `FoldError::Backend` / `Error::Backend`. Under `HL_GPU_REQUIRED=0`: `round(prefix)` rebuilds CPU through `prefix` then evaluates `round(prefix)`; `fold_rows(x)` rebuilds CPU through `prefix` (excluding `x`) then folds `x` once; `finish()` rebuilds CPU through all `k` challenges then finishes. Fault injection (`FirstFoldFault::{Begin, Round(r), Fold(r), Finish}`) covers every phase.
  6. `ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs`: routes `block_compact::prove` through `prove_attached_with_backends(..., &encoder, &bat_encoder, &first_fold)`; keeps `block_compact::verify` strictly CPU-only (`verify_attached`).

## Memory Budget on Installed `/2` Geometry (`[MODEL]`, Single Request & 6-Lane Stream vs `131.09 GiB`)

Measured baselines:
- Single request: tagged `/2` `7.56 GiB` RSS / `2,992 MiB` GPU; `speed/d84-2` `6.88 GiB` RSS / `3,655 MiB` GPU (`D84_BATCH2_TRAINED_RESULT.json`).
- **Matched 6-lane stream (`D65_MATCHED_STREAM.json`, guard `095efd276db5`):** compact `/2` peaked at **`131.09 GiB` RSS / `7,548 MiB` GPU** (vs installed W16R2 `101.94 GiB` RSS / `18,449 MiB` GPU — a `+29.15 GiB` gap caused by `~24.6 GiB` of live compact-block allocations across 6 lanes plus `~4.5 GiB` of `libmalloc` churn from `~5.9B` tiny per-column `Vec<u8>` allocations in `hash_columns_keyed`). All Batch 3 and Batch 4 stream gates report 6-lane peak memory directly against **`131.09 GiB` RSS / `7,548 MiB` GPU** (not `6 x 6.88 GiB`).

| Phase inside `first_fold` | Active Metal buffers (unpooled `StorageModeShared`) | Host `Vec<Fp2>` (replaced) | Net GPU delta vs `d84-2` |
| --- | --- | --- | --- |
| `begin` + Round 0 | `a_buf` `288 MiB` + `h_buf` `320 MiB` + tiles/points/partials `~3 MiB` = **`611 MiB`** | `0 MiB` (saved `1,024 MiB` vs tagged / `704 MiB` vs Sol structural) | `+611 MiB` |
| Round 0->1 fold + Round 1 | `+ r0_paired_buf` (`12 x 16 MiB = 192 MiB`) = **`803 MiB`** | `0 MiB` | `+803 MiB` |
| Round 1->2 fold (single-CB transient peak) | `+ msg_buf` (`32 x 16 MiB = 512 MiB`) = **`1,315 MiB`** | `0 MiB` | `+1,315 MiB` (transient) |
| Rounds `2..6` | `a_buf + h_buf + r0_paired` dropped (`-800 MiB`) -> `msg_buf` `512 MiB` + metadata `~3 MiB` = **`515 MiB`** | `0 MiB` | `+515 MiB` |
| After `finish()` | All GPU buffers dropped (**`0 MiB` lingering**); host receives only `16 MiB` terminal row | `16 MiB` | **`0 MiB`** |

- **Single-request `[MODEL]`:** Peak RSS `~7.0-7.5 GiB` (replacing `704-1,024 MiB` host `Vec<Fp2>` with `1,315 MiB` transient unified shared buffers), Peak GPU `~4.4-5.0 GiB` (`0 MiB` retained across blocks or requests).
- **6-lane stream vs `131.09 GiB` RSS / `7,548 MiB` GPU `[MODEL]` (explicit disclosure of memory-raising case):**
  - **Pinned Batch 3 (`dad3c0c6...`, unserialized `metal_first_fold.rs`):** if all 6 lanes hit `first_fold` Round 1->2 simultaneously (e.g., Wave 0 cold start), `6 x 1,315 MiB = 7.70 GiB` of unpooled shared Metal buffers replace `6 x 1,024 MiB = 6.00 GiB` host `Vec<Fp2>`, **raising worst-case live fold memory by `+1.70 GiB` RSS and `+7.70 GiB` GPU** above `131.09 GiB / 7,548 MiB` (partially offset in Batch 3 by Sol's `D84_4_COLUMN_WORKSPACE.patch` eliminating `~4-5 GiB` of `libmalloc` churn -> modeled `~128-133 GiB` RSS, `~12-15 GiB` GPU).
  - **With staged additive `FoldSlotGate` (`first_fold_slot_gate_on_d84_3.patch`, `022f3bbb...`, `HL_B6B_FIRST_FOLD_SLOTS=1` default, clamped `1..=6`):** waiting lanes hold `0 MiB` of Metal buffers and all `MetalState` buffers drop in declaration order before `_permit` releases the slot. At most ONE `1,315 MiB` (`1.28 GiB`) session exists across all 6 lanes vs `6.00 GiB` host -> swings `metal_first_fold.rs` from **`+1.70 GiB` to `-4.72 GiB` 6-lane RSS** and caps GPU delta at **`+1.28 GiB`** (at `<1 ms/block` average wait; GPU duty `~5-12%`). Combined with `D84_4_COLUMN_WORKSPACE.patch` -> modeled Batch 3 6-lane RSS **`~121-123 GiB`** (`[MODEL]`, back inside a 128 GB machine) and peak GPU `~8.8 GiB`.

## Completed Source & Preflight Checks (No Heavy/GPU Lock Taken)

| Check | Scope | Result |
| --- | --- | --- |
| Portable algebra suite (`rustc --test wide_claim.rs`) | `wide` (incl. Sol `dense.rs` + `round_kernel.rs` + `RowFoldBackend` / `CpuRowFoldBackend`) | **26 passed, 0 failed**, `0` warnings (`0.05 s`) |
| Guarded light metadata typecheck (`053d866187e7`, `3ecd11d7482a`, `--class light`, `peak_rss <= 0.88 GiB`) | `[1/4]` `wide --no-default-features --tests`; `[2/4]` `wide --features native --tests` (35/35 passed); `[3/4]` `hashline` CPU-only `--lib` + `b6b_bat_metal_eq` + `b6b_first_fold_metal_eq`; `[4/4]` `hashline --features gpu-metal --lib` + eq tests | **4/4 PASS**, `0` errors, `0` warnings in all new/modified files (incl. 1-line `metal_first_fold.rs:1868` `bad_a` unit-test borrow fix) |
| Guarded light check of additive `FoldSlotGate` (`8e970e6b69ef`, `d616e7400665`, `--class light`, `peak_rss <= 0.91 GiB`) | CPU-only + `gpu-metal` `cargo check` on Batch 3 + `FoldSlotGate` + Batch 4 + `D84_4_COLUMN_WORKSPACE`, plus standalone `rustc --test` verifying concurrency cap (`1`, `2`), drop order, and panic release | **PASS**, `0` errors, `0` warnings in `metal_first_fold.rs` & `metal_wide_commit.rs` |
| 4-feature `rustc` selector matrix (`cpu`, `metal`, `cuda`, `cuda_and_metal` x `HL_GPU` x `HL_GPU_REQUIRED` x `HL_B6B_FIRST_FOLD`) | Exact `FirstFoldBackendMode::from_env` extracted from `metal_first_fold.rs` (`selector_sha256=811c227ebd463c4d6c346e37d3c81eae180114d9d114ca13eb468b5577993809`) | **216/216 PASS** |
| Forward + reverse `git apply --check` on merged `d46a0e5f7` | `speed_d84_3_combined_on_d84_2.patch` (11 files, `+3129/-107`), `first_fold_metal_hook_on_d84_3_cpu.patch` (6 files, `+2316/-18`), and additive `first_fold_slot_gate_on_d84_3.patch` (1 file, `+135/-4`) | **ALL FORWARD & REVERSE OK**; `27/27` original `hashline/tests/` untouched; `0` edits to `metal.rs`; zero home-path leaks |

## Pending Hardware Gate (Awaiting Shared GPU Slot After Sol's CPU Profile + J3)

Run `scripts/zk60_resource_guard.py run --class gpu --need-gib 8 --cap-gib 16 --label agy-d84-3-first-fold-eq -- results/zk60_agy_b6b_speed_20261129/run_first_fold_metal_gate.sh`:
1. Full `wide/native` release suite (`--no-default-features` and `--features native`).
2. `hashline --features gpu-metal` (`HL_GPU=1`): `metal_wide::tests`, `metal_first_fold::tests` (edge shapes, `x_0 in {0, 1}`, all 10 fault points under `HL_GPU_REQUIRED=0/1`), `b6b_bat_metal_eq`, `b6b_first_fold_metal_eq` (including exact installed `/2` `36+40 x 2^20` parity + measured CPU vs Metal wall ms & process CPU-s, and combined Batch 3 `Tower::prove_with_backends` verified on CPU `Tower::verify`), `block_compact::tests`.
3. `hashline` CPU-only parity & fallback smoke tests.
4. Measured `peak_rss_gib` and `peak_vram_mib` from the guard terminal record; full 6-lane stream D86 factor and 6-lane peak memory against `131.09 GiB` RSS / `7,548 MiB` GPU run in Batch 3's exact-commit gate.

## Artifact Inventory (SHA-256)

| File | Role | SHA-256 |
| --- | --- | --- |
| `results/zk60_agy_b6b_speed_20261129/first_fold_metal_hook_on_d84_3_cpu.patch` | Pinned pure 6-file additive delta on top of `d46a0e5f7 + BAT + Sol D84-3 CPU` (incl. `bad_a` unit-test fix) | `dad3c0c65fe45c7eeaebfadba60856dc0745e6cb016a9c51aec41a3a58cfb69e` |
| `results/zk60_agy_b6b_speed_20261129/speed_d84_3_combined_on_d84_2.patch` | Pinned full 11-file combined Batch 3 candidate on `d46a0e5f7` (reproduces Sol's `20ddffdf...` with `D84_4_COLUMN_WORKSPACE`) | `c6e4effa4fc32c39e1511e41e1b6db5a56428a445155c202f860205baf084007` |
| `results/zk60_agy_b6b_speed_20261129/first_fold_slot_gate_on_d84_3.patch` | Staged optional 1-file (`+135/-4`) `FoldSlotGate` concurrency cap (`HL_B6B_FIRST_FOLD_SLOTS=1` default) flipping 6-lane fold RSS from `+1.70 GiB` to `-4.72 GiB` | `022f3bbbfd36f69adce55034e0ec8b4149b8fd0e829a1001aad0fde937ca4a5a` |
| `results/zk60_agy_b6b_speed_20261129/b6b_first_fold_metal_eq.rs` | Standalone differential parity, installed `/2` timing, combined tower & refusal test | `c8ba0debed5cbfbbf65b2f2c1d8952103e5d17ca7149b49eb1c3cb25e6dc2216` |
| `results/zk60_agy_b6b_speed_20261129/run_first_fold_metal_gate.sh` | Guarded hardware gate runner producing D62-scrubbed `first_fold_metal_eq_run.log` | `ec780a0d6a4595008193913cc23c68f18ee1d2d70a9863eabee3c94f2bd97c3e` |
