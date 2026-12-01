# BAT Metal Backend Equivalence & GPU-Discipline Report (`w16b6b-dev-only`)

**Scope & Profile Label:** Unregistered public-content development profiles `w16b6b-dev-only/1` and `w16b6b-dev-only/2` (not production, no privacy acceptance, no Lean soundness proof). This report verifies word-for-word equivalence, GPU discipline, chunk-atomic suffix fallback, and 4-feature selector compliance for routing `PendingSwitch::batch_next`'s two `2^source.code_log` forward NTTs through `WideRowEncoder::forward_rows`. Full-request proving timing is deferred to the next speed batch gate (`speed/d84-3`) on top of `speed/d84-2` per coordination instructions (`2026-11-29T21:45:27Z`, `2026-11-29T23:06:52Z`).

## Architecture Summary (6 Files, Zero Edits to `src/gpu/metal.rs`)

- **`wide/row_fold/native.rs`**: Refactors `CpuWideRowEncoder::forward_rows` onto shared `forward_cpu_tiles(coeff_rows, row_log, ntt, one_row_per_tile)` backed by `zkp_core::kernel::launch_tiles` (with `row_log > ntt.max_log` geometry guard) and adds `CpuTiledRowEncoder` (`one_row_per_tile = true`, single `ntt.forward` body, no serial twin). On the `speed/d84-2` rebase (`bat_metal_hook_on_d84_2.patch`), W3 and CPU `batch_next` share `CpuTiledRowEncoder` directly.
- **`wide/row_fold/native/bat_kernel.rs`**: Splits deterministic sparse lane accumulation (`launch_tiles(scratch, domain, ...)`) from the forward NTT hook (`encoder.forward_rows(scratch, row_log, ntt).map_err(|_| Error::Backend)?`) and deterministic tiled coset writeback (`launch_tiles(message, TILE_WORDS, ...)`), with explicit geometry bounds checking before launching tiles.
- **`wide/row_fold/native/bat.rs`**: Adds `generator_weights_with` and `PendingSwitch::batch_next_with(&self, ntt, encoder)`; legacy `PendingSwitch::batch_next` delegates to `batch_next_with(ntt, &CpuTiledRowEncoder)`.
- **`wide/row_fold/native/tower.rs`**: Adds `prove_with_bat`, `prove_attached_with_bat`, and opt-in `verify_with` / `verify_attached_with`. Legacy `Tower::prove` / `prove_attached` keep `batch_next` on `CpuTiledRowEncoder`; legacy `Tower::verify` / `verify_attached` stay strictly CPU-only (`CpuTiledRowEncoder`).
- **`hashline/src/gpu/metal_wide.rs`**:
  - Unifies `CpuWideRowEncoder::forward_rows` onto `zkp_core::kernel::launch_tiles` (removing ad-hoc `par_chunks_exact_mut` and moving `rayon::prelude::*` into `metal_impl` for zero warnings on non-Metal builds).
  - Leaves `WideBackendMode::from_env` and `WideBackendMode::resolve` for A/H/W2 completely unchanged.
  - Adds `WideBackendMode::from_env_bat` and `WideBackendMode::resolve_bat`: selects `Metal` only when `cfg!(all(feature = "gpu-metal", not(feature = "gpu-cuda"))) && crate::gpu::enabled()` and `HL_B6B_WIDE_NTT` does not override to CPU; when `!metal_enabled`, stays on `CpuParallel` (never regressing `batch_next` to sequential unless `HL_B6B_WIDE_NTT=0|cpu|cpu-seq`).
  - Adds test-only `METAL_WIDE_STATS_LOCK` across unit tests reading process-wide `WIDE_METAL_*` counters, plus `bat_batch_next_fault_injection_preserves_parity_and_required_gate` testing `ChunkFault::BeforeDownload(0)` (single-chunk) and `ChunkFault::BeforeDownload(1)` (two-chunk) under `HL_GPU_REQUIRED=0` (clean suffix CPU fallback, exact parity, 1 decline each) and `HL_GPU_REQUIRED=1` (`Err(Error::Backend)` refusal).
- **`hashline/src/private_block/block_compact.rs`**: Routes `block_compact::prove` through `prove_attached_with_bat(..., &wide_encoder()?, &bat_wide_encoder()?)`; keeps `block_compact::verify` strictly on CPU-only `verify_attached`.

## Measured Guarded Verification (`guard e84b403d06a6`)

- **Guard:** `e84b403d06a6` (`--class gpu`, `need=8G`, `cap=16G`, `exit=0`, `child_wall=510s`, `peak_rss=5.95G`, `min_avail=195.97G`, `peak_vram=1052MiB`).
- **Full D62-clean execution log:** `results/zk60_agy_b6b_speed_20261129/bat_metal_eq_run.log` (`0` host-path leaks).

| Gate | Base | Command Scope | Result |
| --- | --- | --- | --- |
| `[1/6]` | `/1` (`178fb2467`) | `wide/native` full release suite | **31 passed, 0 failed**, 0 warnings (`0.01 s`) |
| `[2/6]` | `/1` (`178fb2467`) | `hashline --features gpu-metal` (`HL_GPU=1`): `metal_wide` + `b6b_bat_metal_eq` + `block_compact` | **7/7** (`0.26 s`), **3/3** (`1.49 s`), **1/1** (`0.00 s`) |
| `[3/6]` | `/1` (`178fb2467`) | `hashline` CPU-only (no `gpu-metal`): `metal_wide` + `b6b_bat_metal_eq` | **4/4** (`0.03 s`), **1/1** (`0.05 s`) |
| `[4/6]` | Extracted selector | 4-feature `rustc` matrix (`cpu`, `metal`, `cuda`, `cuda_and_metal` × `HL_GPU` × `HL_GPU_REQUIRED` × `HL_B6B_WIDE_NTT`) for `from_env` + `from_env_bat` | **128/128 PASS** (`selector_sha256=217eff05754884f95c1df566f7df8c4c3a51842204c16830402acca79e0a2847`) |
| `[5/6]` | `/2` (`a865af8d4` / `e77e6cf4e`) | `wide/native` full release suite | **33 passed, 0 failed**, 0 warnings (`0.02 s`) |
| `[6/6]` | `/2` (`a865af8d4` / `e77e6cf4e`) | `hashline --features gpu-metal` (`HL_GPU=1`): `metal_wide` + `b6b_bat_metal_eq` + `block_compact` | **7/7** (`0.28 s`), **3/3** (`1.82 s`), **4/4** (`0.29 s`) |

### Coverage Summary in `b6b_bat_metal_eq.rs` + `metal_wide::tests`
- **Word-for-word `PendingSwitch::batch_next` vs `batch_next_with` parity** (all `row_weights`, `target`, `transcript.state()`, `transcript.counter()`):
  - Edge shapes: `source_log = 4, 8, 11, 12, 13` (spanning the `TILE_LOG = 11` single-pass/two-pass Metal boundary), with single-chunk and forced 2-chunk splits.
  - Installed B6b scales: `2 × 2^18`, `2 × 2^20`, and full installed **`2 × 2^21`** (`32 MiB`, `width = 2^20`, `275` samples, `W2 width = 2^15`, `33` W2 rows = `1,081,344` `Fp2` weights), both single-chunk and forced 2-chunk.
  - Worker-count invariance (`1`, `3`, and full Rayon pool threads) on `CpuTiledRowEncoder` (`launch_tiles`).
  - Raw 2-lane sparse accumulation + forward NTT + short-tail coset writeback on empty draws, duplicate indices, and Goldilocks boundary words (`0`, `1`, `P - 1`) at `row_log = 4, 11, 12, 13, 18, 20, 21`.
- **Full tower round-trip & verifier isolation:** `Tower::prove_with_bat` (Metal W2 + Metal BAT) -> `TowerWire::encode` / `decode` -> independent CPU `Tower::verify` AND opt-in Metal `Tower::verify_with`; pure CPU `Tower::prove` -> both verifiers; `FailingEncoder` -> `Err(Error::Backend)` on both prove and verify.
- **Fault injection & GPU discipline:** `ChunkFault::BeforeDownload(0)` (single-chunk) and `ChunkFault::BeforeDownload(1)` (2-chunk) inside `PendingSwitch::batch_next_with` confirm clean suffix CPU fallback + decline count under `HL_GPU_REQUIRED=0` and `Err(Error::Backend)` fail-closed refusal under `HL_GPU_REQUIRED=1`.
- **Rebase applicability on `speed/d84-2` (`806a0d64124d854cf018e0e58009fd701baf4ec3`):** `bat_metal_hook_on_d84_2.patch` passed clean forward and reverse `git apply --check` directly on `806a0d641` (sharing `CpuTiledRowEncoder` with W3).

## Artifact Inventory (SHA-256)

| File | Base / Role | SHA-256 |
| --- | --- | --- |
| `results/zk60_agy_b6b_speed_20261129/bat_metal_hook.patch` | Detached 6-file patch on `/1` (`178fb2467`) | `91f117d5a901d62a4dafd61d5232ba588cd25356df14e12365b288c6d81e0c5e` |
| `results/zk60_agy_b6b_speed_20261129/bat_metal_hook_on_v2.patch` | Detached 6-file patch on `/2` (`e77e6cf4e`) | `a6d89c35bf703dad4f4dfcc06625edf80418878a2bee05e12ff3f411b708960a` |
| `results/zk60_agy_b6b_speed_20261129/bat_metal_hook_on_d84_2.patch` | Detached 6-file patch on `speed/d84-2` (`806a0d641`, ready for `speed/d84-3`) | `5e876d796ec307d7698e62f8ccb39e7e50ac5bf2eff65785f5d0dcaeec39edce` |
| `results/zk60_agy_b6b_speed_20261129/b6b_bat_metal_eq.rs` | Standalone equivalence & selector integration test | `aeb629a8176357cb547ffd956b0398b75703c6396c9f09394db286e9e52bd8f0` |
| `results/zk60_agy_b6b_speed_20261129/bat_metal_eq_run.log` | D62-scrubbed guard `e84b403d06a6` full output log | `c2fa60497c1b51a516d3ca83145d368a75c1eb8c0389077694be9e4243a7a90f` |
