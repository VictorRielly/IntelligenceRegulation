# D86 8B Stage 1 Interim Measurements (`9744205b8`, 2026-11-30 UTC)

**Scope:** Interim Stage 1 measurements requiring no new prover or verifier code:
1. **(a) Raw BF16 arm alone** on the frozen T128 Llama 3 8B workload (`sequence_sha256 = 76ab6e457e5b43450619e54dbb1adbadf6f99ad90825fe8c1f44a8813668bfff`, 6 warm + 48 timed = 9 waves of 6, MLX `0.29.3` / `mlx-lm 0.29.1`, full untied `128,256 × 4,096` `lm_head` argmax at row 127).
2. **(b) Synthetic 8B shape stream on current HEAD (`9744205b8`)** with the Nov 23 harness (`a22_stream_ab`, `W16R2_8B_T128_H24`, 32 blocks, synthetic diagonal test weights, D55 schedule, 6 fork workers, 32 GiB witness budget, 6 interleaved passes, defaults `serve8+lanes2` vs both GPU switches ON `serve8+lanes2+frs1+sf1`).

All `(a)/(b)` ratios below are **shape factor, test weights, not the frozen test**.

## (a) Isolated Raw BF16 Arm (`NousResearch/Meta-Llama-3-8B`, rev `315b20096dc7…`)

| Window | Positions | Seconds | Raw positions/s | GPU busy | CPU busy | Peak RSS / GPU memory |
|---|---:|---:|---:|---:|---:|---|
| **Steady** (waves 1..8, 48 req) | 6,144 | 3.810965 | **1612.19** | **94.02%** | 5.04% | Guard `15.08 GiB` RSS / `16092 MiB` VRAM (MLX `15672.01 MiB`, sampled `16590.25 MiB`) |
| **Cold / amortized** (waves 0..8, 54 req incl. `2.270 s` load) | 6,912 | 8.612007 | **802.60** | 45.40% | 10.80% | Guard `8448b8252404` (`exit=0`, `16.19 s`) |

- Wave durations (9 waves of 6): `0.5367 s, 0.4764 s, 0.4766 s, 0.4760 s, 0.4768 s, 0.4763 s, 0.4762 s, 0.4765 s, 0.4761 s`.
- Unique prompt BF16 argmax `next_tokens` at row 127 (`prompts[0..7]`): `[311, 300, 93791, 863, 445, 13, 279, 39200]` (repeated identically across all 54 requests).

## (b) Synthetic 8B Shape Stream on Current Head (`9744205b8`, Test Weights)

- Build guard: `701fb002df99` (`--class build`, `exit=0`, `215.5 s`, `5.00 GiB` RSS; binary SHA-256 `fb0fad09c1c80f58c45d3c8378d2abf107f98bec30af79323a012eaf24acbc82`).
- GPU guard: `3626b296a302` (`--class gpu`, `exit=0`, `403.5 s`, guard `peak_rss_gib = 33.99 GiB`, `peak_vram_mib = 23416 MiB`, test `phys_footprint` peak `47.2 GiB` in both arms; min free disk `88.28 GiB > 45 GiB`; pass 0 verified all 8+8+1 receipts at `818,728,672 B` each).

| Arm | Steady gap by pass (s), passes 0..5 | Median gap (s) | `128 / median` (pos/s) | Test steady mean (best) | Steady GPU busy (full-pass) | Steady CPU busy | Peak footprint / sampled GPU |
|---|---|---:|---:|---:|---:|---:|---|
| `serve8+lanes2` (defaults) | `3.548 3.530 3.586 3.572 3.576 3.534` | `3.560` | **35.96** | **36.41** (36.65) | **93.50%** (87.94%) | 59.89% | `47.2 GiB` / `22982 MiB` |
| `serve8+lanes2+frs1+sf1` (both GPU switches ON) | `3.302 3.282 3.268 3.272 3.296 3.310` | `3.289` | **38.92** | **39.32** (39.77) | **92.04%** (86.31%) | 58.16% | `47.2 GiB` / `23575 MiB` |

- Pair `serve8+lanes2+frs1+sf1` minus `serve8+lanes2`: `-0.246 -0.248 -0.318 -0.300 -0.280 -0.224 s` (`-6.93% -7.03% -8.87% -8.40% -7.83% -6.34%`), median **`-0.264 s` (`-7.42%`)**, lower in **6 of 6** passes.

## Interim Ratios `(a) / (b)` — **shape factor, test weights, not the frozen test**

| Synthetic 8B shape denominator | Statistic | Raw steady (pos/s) | Shape steady (pos/s) | Ratio `(a)/(b)` | Mandatory label |
|---|---|---:|---:|---:|---|
| `serve8+lanes2+frs1+sf1` (both GPU switches ON) | `128 / median_gap` (`summary_8b.py`) | 1612.19 | 38.92 | **41.43×** | **shape factor, test weights, not the frozen test** |
| `serve8+lanes2+frs1+sf1` (both GPU switches ON) | `A22-AB SUMMARY` steady mean | 1612.19 | 39.32 | **41.00×** | **shape factor, test weights, not the frozen test** |
| `serve8+lanes2` (defaults) | `128 / median_gap` (`summary_8b.py`) | 1612.19 | 35.96 | **44.84×** | **shape factor, test weights, not the frozen test** |
| `serve8+lanes2` (defaults) | `A22-AB SUMMARY` steady mean | 1612.19 | 36.41 | **44.28×** | **shape factor, test weights, not the frozen test** |
