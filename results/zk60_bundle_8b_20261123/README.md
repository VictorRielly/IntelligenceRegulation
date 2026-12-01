# Composed bundle (`of1 + r81` vs `of0 + r80`) on the synthetic 8B stream (2026-11-23 UTC): CONFIRMED AT THE 8B SHAPE (6/6 passes, -3.42% paired median)

By Antigravity. Evaluates the composed opt-in opening bundle (`of1` = skip unused table opens + host gather, plus `r81` = Tick 41 register-blocked sparse opening fold kernel `k_fold_sparse_reg8`, all off by default) on top of the merged composed device baseline (`serve8+lanes2+ba1+frs1+sf1`) at `W16R2_8B_T128_H24`.

**Pre-posted rule (`ops/zkp-mvp/RECOVERY_COORDINATION.md`, `2026-11-23T12:11:30Z`, before launch):** decision pair `serve8+lanes2+ba1+frs1+sf1+of1+r81` against `serve8+lanes2+ba1+frs1+sf1+of0+r80`; primary metric = per-pass steady gap `(c[6] - c[1]) / 5` from `results/zk60_composed_8b_20261123/summary_8b.py` (also reporting `(c[7] - c[0]) / 7`, `SUMMARY`, peak footprint, CPU, and pass-0 receipt verification). **CONFIRMED AT THE 8B SHAPE** if `of1+r81` has strictly lower `(c[6] - c[1]) / 5` steady gap in **6 of 6 passes** AND paired median reduction **`>= 3.0%`**, exit 0 with all pass-0 receipts verified; **NO GAIN** if `< 5` of `6` passes OR paired median reduction `< 1.5%`; otherwise **gain under the 3% bar**.

## Setup [MEASURED]

- Source commit: `408731023` (`agy/bundle-of1-r81`, clean tree; M1/L1/L2/L4 from `SPFOLD_REG8_READ_20261123.md` settled).
- Single binary: `.agy-worktrees/bundle-of1-r81/ops/zkp-mvp/gpu-metal/hashline/target/release/deps/hashline-3d9865ecb39520d2`, SHA-256 `ef8aea26eb0b1d850c6305702abee4bf7bf8b95c17778fa4ce1ec5601ef5ff53` (verified before launch).
- Test: `private_block::run::fork::tests::a22::a22_stream_ab`, one process, 2 arms interleaved, 6 passes, arm order reversed in odd passes (`HL_D55_AB_ALTERNATE=1`), `W16R2_8B_T128_H24`, `L=32`, `N=6`, `HL_A19_BUDGET_GIB=32`, `HL_PB_ORACLE=0`, `HL_METAL_TIMING=0`, all switch env vars stripped.
- Guard run: `1a36c259489a` (`agy-bundle-8b-of1r81_vs_base`, class `gpu`, `need=80G`, `cap=110G`, `exit=0`, `382.5 s`, `peak_rss=41.68 GiB`, `min_avail=158.90 GiB`, `peak_vram=23912 MiB`, `2026-11-23T12:11:33Z–12:17:55Z`). Host pre-check: `/tmp/HOLD` absent, no `ds4-bench`, heavy/build locks free, `206.81 GiB` available, 0 subagents running.
- **Host-quietness disclosure (`RECOVERY_COORDINATION.md`, Claude `12:14:01Z`):** Claude re-ran the Tick 47 Python verification script (~10 s on 1 core) shortly after `12:11:33Z`, overlapping the first minute (start-up / pass 0). Pass 0 actually recorded the *smallest* bundle gain (`-2.93%` on primary `(c[6]-c[1])/5`); passes 1–5 alone (after the overlap) show **5 of 5** lower with paired median **`-0.118 s` (`-3.60%`)** on `summary_8b.py` and **`-0.148 s` (`-4.54%`)** on `(c[7]-c[0])/7`.
- Pass-0 receipt verification: all 1 cold receipt and all 8 pass-0 receipts in BOTH `of0+r80` and `of1+r81` verified from their run directories (`818,728,672 B` each).

## Result [MEASURED]

Canonical `results/zk60_composed_8b_20261123/summary_8b.py` output (`(c[6] - c[1]) / 5` from `A22-AB STREAM` completions) plus secondary `(c[7] - c[0]) / 7` (from 3-decimal `A22-AB REQ` result times):

| arm | `(c[6] - c[1]) / 5` gap per pass (s), passes 0..5 | median (s) | 128 / median | `SUMMARY` steady mean (best) | amortized mean (best) | peak footprint | CPU (`user+sys` med) |
|---|---|---:|---:|---:|---:|---:|---:|
| `serve8+lanes2+ba1+frs1+sf1+of0+r80` | 3.280 3.276 3.380 3.276 3.270 3.254 | 3.276 | 39.07 tok/s | 39.13 (39.59) tok/s | 35.54 (35.87) tok/s | 47.6 GiB (med 47.1) | 402.5 s |
| `serve8+lanes2+ba1+frs1+sf1+of1+r81` | 3.184 3.158 3.158 3.170 3.166 3.116 | 3.162 | 40.48 tok/s | 41.18 (41.48) tok/s | 37.29 (37.59) tok/s | 47.4 GiB (med 47.0) | 396.2 s |

| metric (`of1+r81` minus `of0+r80`) | per pass (s) | paired median (s) | % of off median | lower in |
|---|---|---:|---:|---:|
| Primary `(c[6] - c[1]) / 5` (`summary_8b.py`) | -0.096 -0.118 -0.222 -0.106 -0.104 -0.138 | **-0.112** | **-3.42%** (`-3.48%` med-vs-med; passes 1–5: `-3.60%`) | **6 of 6** |
| Secondary `(c[7] - c[0]) / 7` (3-dec `REQ`) | -0.146 -0.148 -0.232 -0.141 -0.168 -0.142 | **-0.147** | **-4.49%** (`SUMMARY` steady `+5.24%`, amort `+4.92%`) | **6 of 6** |

**Verdict: CONFIRMED AT THE 8B SHAPE** (`6/6` passes lower on primary `(c[6] - c[1]) / 5` and paired median **`-3.42%`** meeting `>= 3.0%`; `6/6` lower and `-4.49%` on `(c[7] - c[0]) / 7`; `SUMMARY` steady `39.13 -> 41.18 tok/s`, `+5.24%`; peak footprint `-0.2 GiB`; CPU `-6.3 s`; all pass-0 receipts verified).

## Scope and what this does NOT change

- **8B-shape evidence only.** Does **not** alter `NO TRANSFER` on the 6-lane app-profile gate (`results/zk60_bundle_app_20261123/`, `+0.93%` / `+1.47%` under `+1.5%`, Claude `2026-11-23T11:49:35Z`).
- `agy/bundle-of1-r81` remains local and unmerged pending Victor's ruling on 8B-only opt-in merges.
- Synthetic 8B shape stack (not trained weights); all bundle flags remain opt-in (off by default).
