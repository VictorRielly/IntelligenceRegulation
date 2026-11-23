# `HL_METAL_OPEN_FAST` (`agy/open-zk-fast` at `8023c46d`) — Orthogonal Switch Split & 4-Arm 8B A/B (2026-11-23 UTC)

By Antigravity. This branch implements opt-in opening-path speedups strictly inside `ops/zkp-mvp/gpu-metal/hashline/` (0 `zkp-core` edits, 0 MSL edits, 0 new `.rs` files in `src/private_block/`) on top of the merged `frs1+sf1` device switches (`774adb18`):

- `HL_METAL_OPEN_SKIP_TABLES=1` (arm word `st1`; off = `st0`): skips allocating/materializing unread `cw`/`row_w` tables during opening (`pcs::open_zk_fast`), while keeping device column gather (`dc.columns(&idx)`).
- `HL_METAL_OPEN_HOST_GATHER=1` (arm word `hg1`; off = `hg0`): row-outer tiled host gather inside `MetalCommit::columns`, using the core opening tables unless `st1` is also enabled.
- `HL_METAL_OPEN_FAST=1` (arm word `of1`; off = `of0`): enables both `st1` and `hg1`.
- Commit `8023c46d` also adds a one-shot diagnostic (`log_sparse_fold_err` via `SPARSE_FOLD_ERR_LOGGED: AtomicBool`) on the first **error-caused** sparse-fold fallback (`fold_rows`, `fold_rows_with_pads`, `sparse_fold_pipes`), never on expected `k > 64` declines.

## Pre-posted Pass/Kill Rule

Posted in `ops/zkp-mvp/RECOVERY_COORDINATION.md` at `2026-11-23T06:26:30Z` (applying the `2026-11-23T03:11:00Z` threshold on top of `frs1+sf1`), before the timed run:

- Single binary built from `8023c46d`, 4 arms interleaved with `HL_A22_AB_PASSES=6`, `HL_D55_AB_ALTERNATE=1`, `W16R2_8B_T128_H24`, `L=32`, `N=6`, `HL_GPU=1`, `HL_PB_ORACLE=0`:
  - Base: `serve8+lanes2+ba1+frs1+sf1+st0+hg0`
  - Half 1 (unread-table skip only): `serve8+lanes2+ba1+frs1+sf1+st1+hg0`
  - Half 2 (host tiled gather only): `serve8+lanes2+ba1+frs1+sf1+st0+hg1`
  - Composite: `serve8+lanes2+ba1+frs1+sf1+of1`
- **PASS (per non-base arm vs base):** paired median steady-gap reduction `<= -2.0%` with `>= 5/6` pass wins and peak RSS delta `<= +0.5 GiB`.
- **KILL:** worse than `-1.0%` median or `< 4/6` wins.
- **INCONCLUSIVE:** between `-2.0%` and `-1.0%` (at most one confirmation repeat allowed).

## Verification on `8023c46d` [MEASURED]

| Check | Guard Run ID | Class | Wall | Peak RSS | Result |
|---|---|---|---:|---:|---|
| Release build (`cargo test --release --lib --no-run -j 4`) | `4e890c0d66b5` | `build` | 196 s | 7.35 GiB | exit 0, 0 new warnings |
| `zk60_metal_commit` GPU parity (`of0`, `st1+hg0`, `st0+hg1`, `of1`, `frs1`, `sf1`, empty claims, fallback, `Store::Host`) | `fa37992405eb` | `gpu` | 3.31 s | 6.25 GiB (5,738 MiB VRAM) | exit 0, **10/10 passed** |
| Full `s25_tests` (`--cap-gib 12`) | `da85cec6c0f9` | `cpu` | 6.60 s | 4.58 GiB | exit 0, **20/20 passed** |
| `a22_arm_parses_frs0_and_frs1` | `cfa5bf0eb19a` | `cpu` | <2 s | <2 GiB | exit 0, **1/1 passed** |

## Timed 4-Arm 8B A/B Setup [MEASURED]

- Binary: `hashline-e046549c7876b372`, SHA-256 `b70c3f6f9c115ff0d3bc4595ec4f73301f0e0f4145e6fe4b3295703fa43c9fc3` (built from `8023c46d` on `774adb18`).
- Test: `private_block::run::fork::tests::a22::a22_stream_ab`, 1 process, 4 arms interleaved, 6 passes, arm order reversed on odd passes; `W16R2_8B_T128_H24`, `L=32`, `N=6` fork workers, `HL_GPU=1`, `HL_PB_ORACLE=0`, no GPU trace. Synthetic 8B-shape stack (not trained weights).
- Guard run: `c86e7bd0f73c` (`agy-open-fast-8b-split-ab`, class `gpu`, exit 0, `750 s`, peak RSS `42.08 GiB`, min avail `158.24 GiB`, peak VRAM `23,696 MiB`, host quiet: no `/tmp/HOLD`, no `ds4-bench`, no concurrent heavy jobs).
- Receipt verification: `1` cold receipt + `32` pass-0 receipts (`8` per arm), all verified from their run directories at `818,728,672 B` each.

## Results [MEASURED]

Both steady-gap definitions computed directly from the exact per-request `result` timestamps (`REQ` lines, `0.001 s` precision):
- **Harness steady gap** `(result[7] - result[0]) / 7` (matches `128 / steady tok/s`).
- **Inner 5-gap** `(result[6] - result[1]) / 5` (matches `results/zk60_composed_8b_20261123/summary_8b.py`).

### Harness Steady Gap `(result[7] - result[0]) / 7`

| Arm | Steady gap per pass (s), passes 0..5 | Median (s) | 128 / med | Steady mean (best) | Amortized mean | First req mean | Peak footprint | Mean CPU (u+s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Base (`st0+hg0`) | `3.2276, 3.2379, 3.2546, 3.2176, 3.2739, 3.2439` | `3.2409` | `39.50 tok/s` | `39.48 (39.78)` | `35.68 tok/s` | `6.005 s` | `47.4 GiB` | `405.12 s` |
| Half 1 (`st1+hg0`) | `3.2669, 3.2420, 3.2033, 3.2149, 3.2107, 3.2397` | `3.2273` | `39.66 tok/s` | `39.64 (39.96)` | `35.99 tok/s` | `5.846 s` | `47.5 GiB` | `402.27 s` |
| Half 2 (`st0+hg1`) | `3.1907, 3.1987, 3.2480, 3.1984, 3.1673, 3.2021` | `3.1986` | `40.02 tok/s` | `39.99 (40.41)` | `36.35 tok/s` | `5.767 s` | `47.5 GiB` | `404.58 s` |
| Composite (`of1`) | `3.1684, 3.1173, 3.2080, 3.1549, 3.2071, 3.1743` | `3.1714` | `40.36 tok/s` | `40.36 (41.06)` | `36.88 tok/s` | `5.568 s` | `47.3 GiB` | `400.07 s` |

### Paired Comparison vs Base (`st0+hg0`)

| Arm | Paired per-pass Δ% `(r7-r0)/7` | Paired median Δ% | Med-vs-med Δ% | Wins | Inner 5-gap `(r6-r1)/5` paired med / med-vs-med (wins) | Peak RSS Δ | Verdict (strict `06:26:30Z` rule) |
|---|---|---:|---:|---:|---|---:|---|
| Half 1 (`st1+hg0`) | `+1.217, +0.128, -1.576, -0.084, -1.929, -0.128` | **`-0.106%`** (`-0.0034 s`) | `-0.419%` | `4/6` | `-0.052%` / `-0.125%` (`3/6`) | `+0.1 GiB` | **KILL** (standalone) |
| Half 2 (`st0+hg1`) | `-1.142, -1.209, -0.202, -0.595, -3.255, -1.286` | **`-1.175%`** (`-0.0380 s`) | `-1.305%` | **`6/6`** | `-1.237%` / `-1.345%` (`5/6`) | `+0.1 GiB` | **INCONCLUSIVE** (standalone) |
| Composite (`of1`) | `-1.832, -3.724, -1.431, -1.949, -2.038, -2.145` | **`-1.993%`** (`-0.0647 s`) | **`-2.144%`** | **`6/6`** | `-1.739%` / `-2.392%` (`6/6`) | **`-0.1 GiB`** | **INCONCLUSIVE** (`0.007%` shy of `-2.0%` paired median; `-2.144%` med-vs-med) |

### Mean Prove-Call Breakdown (48 Requests per Arm)

| Arm | `prove call` | `commit` | `forks` | `join` |
|---|---:|---:|---:|---:|
| Base (`st0+hg0`) | `3.577 s` | `0.345 s` | `3.177 s` | `0.053 s` |
| Half 1 (`st1+hg0`) | `3.536 s` | `0.345 s` | `3.143 s` | `0.046 s` |
| Half 2 (`st0+hg1`) | `3.517 s` | `0.338 s` | `3.123 s` | `0.054 s` |
| Composite (`of1`) | `3.458 s` | `0.338 s` | `3.070 s` | `0.047 s` |

## Interpretation

1. **Both halves have the same beneficial sign and compose super-linearly:** `st1+hg0` alone saves `-41 ms/req` in `prove call` (`-0.419%` med-vs-med, `-0.106%` paired median), `st0+hg1` alone saves `-60 ms/req` (`-1.305%` med-vs-med, `-1.175%` paired median, `6/6` wins), and together `of1` saves `-119 ms/req` (`-3.33%` mean prove call, **`+2.23%`** steady mean to `40.36 tok/s`, best `41.06 tok/s`, **`+3.36%`** amortized mean to `36.88 tok/s`, **`-7.28%`** first-request latency from `6.005 s` to `5.568 s`, `-0.1 GiB` peak footprint, `-5.05 s` CPU per pass, `6/6` wins).
2. **Strict honest verdict on `of1`:** Under the pre-posted rule, `of1` passes med-vs-med (`-2.144% <= -2.0%` on `(r7-r0)/7`, `-2.392% <= -2.0%` on `(r6-r1)/5`) and pass-win count (`6/6 >= 5/6`) and RSS (`-0.1 GiB <= +0.5 GiB`), but its paired per-pass median is **`-1.993%`** on `(r7-r0)/7` (and **`-1.739%`** on `(r6-r1)/5`) — `0.007%` shy of `-2.0%` on the paired-pass median. Therefore `of1` is **INCONCLUSIVE** on this run (not rounded up to PASS), eligible for at most one 2-arm confirmation repeat (`st0+hg0` vs `of1`) under the `2026-11-23T03:11:00Z` rule.

## Not Shown

- Trained weights (synthetic 8B shape only).
- The 6-lane classifier app profile (where GPU contention is higher and avoiding device gather in `hg1` may matter more or differently).
- Default-on behavior (all switches remain off by default).

## Confirmation Repeat (2-Arm 6-Pass Alternating, Pre-Posted at `2026-11-23T06:46:46Z`): **PASS** [MEASURED]

- Binary: same binary `hashline-e046549c7876b372`, SHA-256 `b70c3f6f9c115ff0d3bc4595ec4f73301f0e0f4145e6fe4b3295703fa43c9fc3` (`8023c46d`), all switch env vars stripped so only arm words set them.
- Guard run: `c4d4e14d2350` (`agy-open-fast-8b-confirm`, class `gpu`, exit 0, `379 s`, peak RSS `41.66 GiB`, min avail `158.42 GiB`, peak VRAM `23,990 MiB`, host quiet: `LOCKS heavy free, build free`, `GPU 523 MiB`, no `/tmp/HOLD`, no `ds4-bench`).
- Receipt verification: `1` cold + `16` pass-0 receipts (`8` per arm), all verified from their run directories at `818,728,672 B` each.

| Metric | Base (`st0+hg0`) | Composite (`of1`) | Paired Δ (median / med-vs-med) | Wins |
|---|---:|---:|---:|---:|
| Harness steady gap `(r7-r0)/7` | `[3.1933, 3.2196, 3.2040, 3.2490, 3.2651, 3.1973] s` (med `3.2118 s`, `39.85 tok/s`) | `[3.1323, 3.1796, 3.1164, 3.1076, 3.1499, 3.1436] s` (med `3.1379 s`, **`40.79 tok/s`**) | **`-2.322%`** (`-0.0743 s`) / **`-2.300%`** | **`6/6`** |
| Inner 5-gap `(r6-r1)/5` | `[3.2182, 3.2818, 3.2410, 3.3010, 3.2860, 3.2436] s` (med `3.2627 s`, `39.23 tok/s`) | `[3.1504, 3.2494, 3.1946, 3.1368, 3.1604, 3.1654] s` (med `3.1629 s`, **`40.47 tok/s`**) | **`-2.259%`** (`-0.0730 s`) / **`-3.059%`** | **`6/6`** |
| Steady mean (best) / Amortized mean | `39.74 (40.09)` / `36.18 tok/s` | **`40.79 (41.19)`** / **`37.19 tok/s`** | `+2.64%` / `+2.79%` | — |
| Mean `prove call` (`commit` / `forks` / `join`) | `3.547 s` (`0.350` / `3.144` / `0.052`) | **`3.438 s`** (`0.346` / `3.051` / `0.039`) | `-0.109 s` (`-3.07%`) | — |
| Peak footprint / Mean CPU | `47.4 GiB` / `389.95 s` | `47.5 GiB` (`+0.1 GiB`) / `388.02 s` (`-1.93 s`) | `+0.1 GiB <= +0.5 GiB` | — |

**Final verdict for `of1` (`8023c46d`):** **PASS** (clears `<= -2.0%` paired median on both `(r7-r0)/7` (`-2.322%`) and `(r6-r1)/5` (`-2.259%`), `6/6` wins on both runs = **`12/12`** overall, `+0.1 GiB` peak RSS). Qualifies for Claude's `2026-11-23T07:33:43Z` composed bundle branch alongside `k_fold_sparse_reg8` (once `reg8` completes its 8B stream set).
