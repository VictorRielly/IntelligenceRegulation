# W16B6B Proving-Time Speed Levers & Verification Summary

**Date:** 2026-11-29 · **Hardware:** Apple M3 Ultra (256 GiB unified memory) · **Fixture:** Shieldstral 3B T128, 52-token public garden pilot, 26 trained blocks, `RAYON_NUM_THREADS=8`

> **Development Profile Notice:** `w16b6b-dev-only` is an unregistered public-content development profile (no privacy acceptance, no Lean soundness proof, not production).

## 1. Matched 52-Token Comparison (`[MEASURED]`)

| Profile / Variant | Guard ID | `prove_seconds` | `total_seconds` | Proof Bytes | `A` tree (s) | `H` tree (s) | `W2` tree (s) | `W3` batch (s) | Tower total (s) | Metal wide NTTs | CPU Verify |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| Installed `W16R2` (Astra) | `b07a06bdde8f` | `11.308` | `46.762` | `669,561,472` | `0.560`* | `0.555`* | — | — | `0.648` (open) | — | PASS (`6.553 s`) |
| `W16B1` boundary-only (Astra) | `7577a20d6e85` | `12.423` | `46.641` | `659,442,304` | `0.592`* | `0.578`* | — | — | `0.674` (open) | — | PASS (`6.080 s`) |
| `W16B6B/1` CPU wide baseline (Astra) | `a62b83b3bb53` | `548.322` | — | `45,832,464` | `56.774` | `65.600` | `49.894` | — | `412.179` | `0` calls | PASS (`42.758 s`) |
| **`W16B6B/1` + Lever 1 (Metal `forward_rows`, `W2` rate `1/32`)** | **`82ba5a8f06bc`** | **`413.010`** | **`447.820`** | **`45,843,992`** | **`11.795`** | **`13.207`** | **`8.368`** | **`2.213`** | **`376.086`** | **`78` calls / `2.109 s` (`0` fb)** | **PASS frozen `/1` (`43.324 s`)** |
| **`W16B6B` + Lever 1 + Lever 2 (`W2` rate `1/8`, `N=2^18`, `t=138`)** | **`09a1558473f7`** | **`405.902`** | **`441.160`** | **`46,151,248`** | **`12.159`** | **`13.448`** | **`2.443`** | **`0.757`** | **`367.665`** | **`78` calls / `1.771 s` (`0` fb)** | **PASS rate-1/8 `HL_GPU=0`; REFUSED by frozen `/1`** |

*\*Installed `W16R2`/`W16B1` `A`/`H` timings include host commit glue; for `W16B6B` the inclusive `A`/`H` commit buckets (`PB-TIMING`) are `57.294 / 66.576 s` (baseline), `12.309 / 14.152 s` (Lever 1), and `12.668 / 14.415 s` (Lever 2).*

## 2. Key Measured Deltas

- **Lever 1 (`metal_wide.rs` behind Sol's `WideRowEncoder::forward_rows` hook, byte-neutral):**
  - Proof generation: **`548.322 s → 413.010 s` (`-135.312 s`, `-24.7%`)**.
  - Tree commitments (`A + H + W2`): **`172.268 s → 33.370 s` (`-138.898 s`, `5.16×` faster)**; all `78` wide NTTs (`6,106,906,624` field words across `234` bounded `256 MiB` chunks) completed on Metal in **`2.1093 s`** with **`0` fallbacks**.
  - Acceptance: The **unchanged frozen CPU-only `/1` guest verifier** (`ops/zkp-mvp/candidate/w16b6b-20261129/zk60_classify`, SHA-256 `a0be8678...`) accepted the receipt (`verdict="not-flagged"`, `floor_bits=97`, `43.324 s`).
  - Equivalence & fault-injection gates: Passed `metal_wide::tests` (5/5, including `backend_selector_is_capped_by_gpu_gate`, `ChunkFault::BetweenChunks(1)`, in-device `ChunkFault::BeforeDownload(1)` verifying pristine suffix before CPU fallback under `HL_GPU_REQUIRED=0` and fail-closed under `HL_GPU_REQUIRED=1`) and `b6b_metal_wide_full_equivalence_gate` (`guard 4f2fc3348549` & `82ba5a8f06bc`, `253,214,720` words exact match across `A`, `H` with `U` tail, `W2` rate `1/32` & `1/8`, salts, keyed leaves, roots, full `TowerWire` bytes, replay transcript state + draw count, and CPU `Tower::verify`).

- **Lever 2 (`W2` rate `1/8`, `N = 2^18`, `t = 138` vs rate `1/32`, `N = 2^20`, `t = 120`, transcript-changing for `/2`):**
  - Proof generation (matched Metal-encoder pair): **`413.010 s → 405.902 s` (`-7.108 s`)** — **`7.1×`** above Claude's `1.0 s` adoption threshold for `/2`.
  - Native command `total_seconds`: **`447.820 s → 441.160 s` (`-6.660 s`)**.
  - Exact sub-phase savings across 26 blocks:
    - `W2` tree: **`8.368 s → 2.443 s` (`-5.925 s`, `3.43×` faster)**: `alloc` `0.657 → 0.167 s`, `coset` `0.093 → 0.023 s`, `coeff_prep` `1.484 → 0.402 s`, `ntt_forward` (Metal) `0.764 → 0.421 s`, `hash_cols` `2.264 → 0.637 s`, `salt_leaves` `2.842 → 0.708 s`, `merkle` `0.264 → 0.086 s`.
    - `W3` batching (`tower.w3_batch_s`, which runs `2 × N_W2` generator NTTs on both prover and CPU verifier): **`2.213 s → 0.757 s` (`-1.456 s`, `2.92×` faster)**.
  - Size & soundness: `45,843,992 B → 46,151,248 B` (`+307,256 B`, still **`3.85 MB` under `50 MB`**); whole-run soundness improves from `97.3774` to `97.4886` bits (integer floor **`97 ≥ 95`**); `W3` stays `33` logical rows (`33,057 ≤ 33,792`).
  - Acceptance & negative control (`guard 09a1558473f7`): Fresh `HL_GPU=0` rate-1/8 verifier (`a5bc0b3e...`) accepted (`verdict="not-flagged"`, `floor_bits=97`); unchanged frozen `/1` CPU guest cleanly refused on block 0 (`"block 0: compact A/H wire: index outside committed domain"`, fail-closed `outcome="flagged"`).

## 3. Remaining Hot Spots (D84 Kernel Work)

Even after Lever 1 + Lever 2, `360.1 s` of the `405.9 s` remain in two CPU paths now being converted under D84:
1. `first.first_fold_s = 323.601 s` (`Batch::round` recursive `mle_read`, Sol's Round 1 kernel).
2. `tower.w2_batch_s = 36.516 s` (`bat.rs::batch_next`, shared with the CPU guest's `35.2 s`).
3. Serial `salt_leaves` (`12.1 s`), `coeff_prep` (`5.1 s`), and strided `hash_cols` (`6.5 s`) inside `A + H + W2` (`Oracle::commit` D84 kernel).

## 4. Accompanying Artifacts in This Directory

- `metal_wide.rs`: Standalone Metal wide-row forward NTT module (`src/gpu/metal_wide.rs`, zero edits to `src/gpu/metal.rs`, optional-GPU chunk-atomic fallback).
- `b6b_metal_wide_eq.rs`: Fixed-seed full-tower & production-scale differential equivalence gate.
- `sol_forward_rows_hook.patch`: Minimal prover-only `WideRowEncoder::forward_rows` hook patch for Sol's `b6b` + `overlay.py`.
- `w2_rate8_experiment.patch`: Minimal `W2` rate `1/8` (`N = 2^18`, `t = 138`) experiment patch.
- `b6b_tree_tower_timers.patch`: `HL_PB_TIMING=1`-gated `B6B-TREE`/`B6B-PHASE`/`B6B-TOWER` timer patch shared with Astra.
- `parse_profile.py`, `LEVER1_METAL_PROFILE.{md,json}`, `LEVER2_RATE8_METAL_PROFILE.{md,json}`, `TIMING_TABLE.json`, `SUMMARY.md`.
