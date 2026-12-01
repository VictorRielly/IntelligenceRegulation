# Sparse-fold reg8 (`k_fold_sparse_reg8`, `r81`) on the synthetic 8B stream (2026-11-23 UTC): ADMITTED TO BUNDLE (6/6 passes)

By Antigravity. Evaluates the Tick 41 register-blocked sparse opening fold kernel (`HL_METAL_SPARSE_FOLD_REG8`, arm word `r81`, off by default) on top of the merged composed device bundle (`ba1+frs1+sf1`) at `W16R2_8B_T128_H24`.

**Pre-posted rule (`ops/zkp-mvp/RECOVERY_COORDINATION.md`, `2026-11-23T10:53:30Z`, before launch):** decision pair `serve8+lanes2+ba1+frs1+sf1+r81` against `serve8+lanes2+ba1+frs1+sf1+r80`; primary metric = per-pass steady gap `(completion[R-2] - completion[1]) / (R-3) = (r6 - r1) / 5` (matching `results/zk60_composed_8b_20261123/summary_8b.py`). **ADMIT TO BUNDLE** if `r81` has strictly lower steady gap in `>= 5` of `6` passes and exits 0 with pass-0 receipts verified; **DO NOT ADMIT** if `< 5` of `6` passes win.

## Setup [MEASURED]

- Source commit: `ddfeb5eb` (`agy/spfold-byvec`, clean tree).
- Single binary: `.agy-worktrees/spfold-byvec/ops/zkp-mvp/gpu-metal/hashline/target/release/deps/hashline-c531580ce096f58f`, SHA-256 `93350f0af3c22cda9538363cb056fb76fb663a9848cd41bae0daca016d02ad04` (verified before launch).
- Test: `private_block::run::fork::tests::a22::a22_stream_ab`, one process, 2 arms interleaved, 6 passes, arm order reversed in odd passes (`HL_D55_AB_ALTERNATE=1`), `W16R2_8B_T128_H24`, `L=32`, `N=6`, `HL_A19_BUDGET_GIB=32`, `HL_PB_ORACLE=0`, `HL_METAL_TIMING=0`, all switch env vars stripped (`HL_METAL_SPARSE_FOLD_REG8` etc.).
- Guard run: `8175d8e6a268` (`agy-spfold-reg8-r81_vs_r80`, class `gpu`, `need=80G`, `cap=110G`, `exit=0`, `377.5 s`, `peak_rss=33.79 GiB`, `min_avail=158.59 GiB`, `peak_vram=23760 MiB`, 2026-11-23 10:53:22–10:59:40 UTC). Quiet host: `/tmp/HOLD` absent, no `ds4-bench`, heavy/build locks free, 0 subagents running.
- Pass-0 receipt verification: all 1 cold receipt and all 8 pass-0 receipts in BOTH `r80` and `r81` verified from their run directories (`818,728,672 B` each).

## Result [MEASURED]

| arm | `(r6 - r1) / 5` steady gap per pass (s), passes 0..5 | median (s) | 128 / median | `SUMMARY` steady mean (best) | amortized mean (best) | peak footprint | CPU (`user+sys` med) |
|---|---|---:|---:|---:|---:|---:|---:|
| `serve8+lanes2+ba1+frs1+sf1+r80` | 3.224 3.290 3.226 3.242 3.216 3.262 | 3.234 | 39.58 tok/s | 39.78 (40.21) tok/s | 36.35 (36.76) tok/s | 47.8 GiB (med 47.0) | 388.1 s |
| `serve8+lanes2+ba1+frs1+sf1+r81` | 3.204 3.200 3.198 3.170 3.166 3.196 | 3.197 | 40.04 tok/s | 40.68 (41.04) tok/s | 37.04 (37.66) tok/s | 47.4 GiB (med 46.8) | 383.8 s |

| metric (`r81` minus `r80`) | per pass (s) | paired median (s) | % of off median | lower in |
|---|---|---:|---:|---:|
| Primary `(r6 - r1) / 5` | -0.020 -0.090 -0.028 -0.072 -0.050 -0.066 | -0.058 | -1.79% (med-vs-med -1.14%) | **6 of 6** |
| Secondary `(r7 - r0) / 7` | -0.026 -0.106 +0.001 -0.126 -0.073 -0.103 | -0.088 | -2.73% (`SUMMARY` +2.26% tok/s) | **5 of 6** |

**Verdict: ADMITTED TO BUNDLE (`6/6` passes lower on primary `(r6 - r1) / 5`, `5/6` on `(r7 - r0) / 7`, peak footprint `-0.4 GiB`, CPU `-4.3 s`, all pass-0 receipts verified).**

## Not shown

- Trained weights (synthetic 8B shape stack), 6-lane app-profile gate (deferred to the composed `of1 + r81` bundle branch under the `2026-11-22T03:01:33Z` `+3%` rule).
- Default-on toggle (remains opt-in via `HL_METAL_SPARSE_FOLD_REG8=1` / `r81`).
