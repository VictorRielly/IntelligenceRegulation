# One traced pass of the W16R2 8B stream (`serve8+lanes2+ba1+frs1+sf1+of1+r81`, 2026-11-23 UTC)

By Antigravity, in response to Claude's `2026-11-23T12:28:12Z` request. **No verdict and no rule** (trace overhead is active, so rates are not compared with untraced A/B sets). Purpose: supply a current post-A35 / post-fused-RS / post-sparse-fold / post-`of1+r81` 9-column Metal buffer trace of the 8B target shape (`W16R2_8B_T128_H24`).

## Setup [MEASURED]

- Source commit: `408731023` (`agy/bundle-of1-r81`, zero code changes).
- Binary: `.agy-worktrees/bundle-of1-r81/ops/zkp-mvp/gpu-metal/hashline/target/release/deps/hashline-3d9865ecb39520d2`, SHA-256 `ef8aea26eb0b1d850c6305702abee4bf7bf8b95c17778fa4ce1ec5601ef5ff53`.
- Test & env: `a22_stream_ab`, `W16R2_8B_T128_H24`, `L=32`, `N=6` (6 D55 forks), `HL_A19_BUDGET_GIB=32`, `HL_A22_AB=serve8+lanes2+ba1+frs1+sf1+of1+r81`, `HL_A22_AB_PASSES=1`, `HL_A27_GPU_TRACE` enabled (all other switch env vars stripped).
- Guard run: `97bd430dd6d4` (`agy-bundle-8b-trace_of1r81`, class `gpu`, `need=80G`, `cap=110G`, `exit=0`, `57.2 s`, `peak_rss=39.41 GiB`, `min_avail=161.30 GiB`, `peak_vram=22635 MiB`, `2026-11-23T12:40:03Z–12:41:00Z`). Quiet host: `/tmp/HOLD` absent, no `ds4-bench`, heavy/build locks free, 0 subagents running.
- Pass-0 receipts verified: cold 1/1 + pass 0 8/8 (`818,728,672 B` each).
- Retained trace: `raw/traces/trace_of1r81.23861.tsv.xz` (`133,216 B` compressed from `1,573,028 B`, `7,518` lines = header + `7,517` command buffers, standard 9-column TSV `tag detail thread queue begin committed gpu_start gpu_end done`, SHA-256 `c13d10978614b85da8548d254e6c17991da2c8771cea064c1b5e522c37f2d11f`).
  - **Timestamp anomaly noted transparently:** 1 of `7,517` rows (line `7148`, `spfold` `reg8 rows=2606`) recorded `gpu_end = 0.0` (Metal returned `0.0` for `GPUEndTime`); `analyze_8b_trace.py` excludes that 1 row from `gpu_e` sums and reports it explicitly.

## Summary [MEASURED / DERIVED by `analyze_8b_trace.py`]

- **Traced pass 0 (not for rate verdicts):** 8 requests in `27.497 s`, `steady 40.82 tok/s`, `amortized 37.24 tok/s`, peak footprint `45.5 GiB`, CPU `320.8 s user + 78.7 s sys`, completions `5.55, 8.62, 11.96, 14.98, 18.18, 21.29, 24.34, 27.50 s` (steady gap `(c[6]-c[1])/5 = 3.144 s`).
- **GPU occupancy in steady window (`completions[1..6]`, `15.723 s` = 5 request periods; `req[1..6]` prover window `18.798 s`):**
  - **All CBs (`completions[1..6]`):** busy **`82.9%`** (`13.035 s`), empty **`17.1%`** (`2.688 s`) | `L0 17.1%`, `L1 9.5%`, `L2 22.8%`, `L3 46.5%`, `L4+ 4.1%`.
  - **Prover CBs only (`completions[1..6]`):** busy **`82.1%`**, empty **`17.9%`** | `L0 17.9%`, `L1 12.1%`, `L2 26.2%`, `L3 43.8%`, `L4+ 0.0%` (`req[1..6]` prover window: busy **`82.4%`**, empty **`17.6%`**). All `4,662` pass-0 prover CBs run on the default shared `queue 0`; all `1,792` `wprod` sealing CBs run on `queue 99` (busy `14.5%` in steady window).
- **Per-block device execution and wait (`256` pass-0 blocks = `8` reqs × `32` blocks, 6 D55 forks):**
  - **Prover total:** `e = 190.67 ms/blk` (`6.101 s/req`), `q = 111.70 ms/blk` (`3.574 s/req`).
  - **Sealing (`wprod`) total:** `e = 15.11 ms/blk` (`0.483 s/req`), `q = 30.91 ms/blk` (`0.989 s/req`).
  - Top prover kinds (`e/blk` mean, med, `q/blk`): `slot 18` `43.96` (`44.29`, `q 13.06`), `slot 14` `30.15` (`30.23`, `q 12.75`), `commit 2504` `24.82` (`23.98`, `q 12.07`), `commit 2606` `20.00` (`17.98`, `q 6.38`), `slot 17` `15.89` (`14.09`, `q 4.61`), `slot 15` `10.80` (`9.59`, `q 9.41`), `slot 19` `9.00` (`6.46`, `q 15.40`), `slot 0` `6.76` (`2.59`, `q 8.65`), `slot 16` `5.69`, `slot 4` `4.24`, `slot 1` `4.05`, `spfold 2606` `3.68` (`255/256` valid ts), `spfold 2504` `2.64`, `slot 22` `2.58`, `slot 21` `2.51`, `slot 3` `2.49`.
- **Per-fork consecutive blocks (`n = 217` within-request blocks across the 6 fork threads):**
  - Block period mean **`539.4 ms`** (med `533.5 ms`) = `gpu_e 191.9 ms` (`35.6%`) + `gpu_q 112.4 ms` (`20.8%`) + `host (enc + gaps) 208.3 ms` (`38.6%`) + `w (done - gpu_end)` remainder.
  - Largest host gaps (mean / med ms per block): `commit2504 -> commit2606` (`G4`) **`66.59 / 65.20`**, `spfold2606 -> commit2504` (inter-block `G3` + opening tail) **`56.10 / 46.70`**, `slot04 -> slot14` (`G5`) **`33.55 / 33.13`**, `slot17 -> slot18` (`G6`) **`11.95 / 12.16`**, `spfold2504 -> spfold2606` **`9.95 / 8.30`**, `slot03 -> slot04` **`5.94`**, `commit2606 -> slot00` **`5.41`**, `slot00 -> slot01` **`3.77`**, `slot14 -> slot15` **`3.32`**.
