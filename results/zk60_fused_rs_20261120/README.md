# `OPT-NEXT-1`: Fused DIF-INTT -> DIT-FWD Zero-Gather Coset RS Encoder (`HL_METAL_FUSED_RS=1`)

- **Date:** 2026-11-20 / 2026-11-22
- **Isolated Worktree / Branch:** `.agy-worktrees/fused-rs-encoder` (`agy/fused-rs-encoder`, rebased onto `03417dc5` as `3b080bd6` -> `ff67d541` -> `bed8c53e`, addressing all second-read conditions `M1`–`M3` + `L1` from `results/zk60_claude_review_20261116/FUSED_RS_REVIEW_20261122.md`)
- **Scope:** 100% `hashline`-only (5 existing files edited under `ops/zkp-mvp/gpu-metal/hashline/`, 0 `zkp-core` edits, 0 new `.rs` files), 100% proof-byte-identical, 0 transcript/verifier/protocol/Lean changes.
- **Switch & Startup Hygiene (`M3`):** `HL_METAL_FUSED_RS=1` (default OFF; `a22` arm words `frs0` / `frs1`). The 5 fused-RS compute pipelines are created **lazily** inside `Ctx.fused_rs_pipes: OnceLock` only on first enabled dispatch (`KERNELS` remains the exact 23 baseline kernels), leaving startup pipeline creation and failure modes unchanged when the switch is off.
- **Mechanism:** Replaces the 4-pass (`k_ntt_head` INTT -> `k_ntt_tail` INTT -> global bit-reversed gather + coset/ZK `k_ntt_head` FWD -> `k_ntt_tail` FWD) Metal RS encoding pipeline with a **3-pass zero-gather pipeline** for `log_n in 12..=14`, `inv_rate in {2, 4}`, `q <= n`:
  1. Pass 1 (`k_inv_dif_top_{1,2,3}`): coalesced scalar-register Gentleman-Sande DIF stages `log_n..12` (0 TG SRAM, 0 barriers).
  2. Pass 2 (`k_inv_fwd_fused_r{1,2}`): coalesced radix-4 DIF stages `11..1` + `1/n` scaling in 16 KiB `sh[2048]`, register-stashed zero-gather bit-reversal expansion into `inv_rate` contiguous forward DIT sub-tiles (fusing `MODE_ZK` blinding + coset shift `g^j` or `MODE_PLAIN` zero-pad), and pruned DIT forward stages `1..11` directly into `e`.
  3. Pass 3: unchanged `k_ntt_tail` (stages `12..=log_nn`) followed by unchanged `encode_hash`.

## 1. Static Audit, Build & Byte-Parity Gate (`17` Fused Shapes + `3` M1 Suites PASS)

- Independent static mathematical & MSL audit: **0 P0 issues**; 3 P1 improvements applied (anti-vacuity `FUSED_RS_CALLS` dispatch assertions, exact `q == n` / `q > n` / `log_n=15` / `inv_rate=8` boundary coverage, hoisted stage-2 twiddle & skipped dead `rev_bits` in `MODE_PLAIN`, test mutex).

| Gate | Guard Run ID | Class | Exit | Wall | Peak RSS | Peak VRAM | Result |
|---|---|---|---:|---:|---:|---:|---|
| Build (`gpu-metal` lib + `zk60_metal_commit` + `--no-default-features`) | `f6644dcef851` (`agy-fused-rs-build`) | `build` | 0 | 249 s | 4.49 GiB | — | PASS (0 warnings in edited files) |
| Parity (`a22_arm_parses_frs0_and_frs1` + 17-shape `m1_fused_rs_matches_reference_and_cpu_byte_for_byte` + 3 existing M1 suites under `HL_METAL_FUSED_RS=1`) | `e5704d61489f` (`agy-fused-rs-parity`) | `gpu` | 0 | 5 s | 0.70 GiB | 2,561 MiB | PASS (`5/5` tests, `13` ZK + `4` plain shapes, anti-vacuity counter verified) |
| Classifier exact-shape parity build (`zk60_metal_commit` test-only commit `f3bd2646`) | `06c48e7e3838` (`agy-fused-rs-cls-build`) | `build` | 0 | 7 s | 0.61 GiB | — | PASS |
| Classifier exact-shape parity (`device::m1_fused_rs_classifier_exact_shapes`: W16R2 A `2504×2^14 q=280 ir=2`, H `2606×2^14 q=280 ir=2`, boundary `38×2^14 q=256 ir=4`, all keyed, CPU + `frs0` vs `frs1`) | `4f3205b85117` (`agy-fused-rs-cls-parity2`) | `gpu` | 0 | 1 s (0.94 s test) | 2.61 GiB | 3,920 MiB | PASS (`3/3` exact classifier shapes, `FUSED_RS_CALLS` anti-vacuity verified) |
| Post-review (`M1`–`M3`, `L1`) rebased build on `03417dc5` (`bed8c53e`, `gpu-metal` `-j 4 --lib --test zk60_metal_commit --no-run`) | `02567d83480b` (`agy-fused-rs-m13-build2`) | `build` | 0 | 171 s | 4.47 GiB | — | PASS (0 warnings in edited files) |
| Post-review (`M1`–`M3`, `L1`) GPU parity on `bed8c53e` (`HL_GPU=1 HL_GPU_REQUIRED=1`, BOTH default switch-off AND `HL_METAL_FUSED_RS=1`, parallel test threads under shared `METAL_TEST_LOCK`) | `c7ab1d955595` (`agy-fused-rs-bed8c53e-parity`) | `gpu` | 0 | 61 s (1.88 s test) | 3.98 GiB | 5,949 MiB | PASS (`7/7` both arms; `14` ZK incl. `(12,4,4096)` + `4` plain + `4` classifier shapes incl. traced W16R2 `38×2^14 ir=2 q=280`, exact `FUSED_RS_CALLS` deltas) |
| Post-review `--no-default-features` check on `bed8c53e` (`--lib --test zk60_metal_commit`) | `67ffc39a45b9` (`agy-fused-rs-bed8c53e-nofeat`) | `build` | 0 | 6 s | 1.32 GiB | — | PASS |
| Full `--lib` suite in worktree (`bed8c53e`, `--features gpu-metal`) | `48ffc82f0cf8` (`agy-fused-rs-lib-suite`) | `build` | 101 | 548 s | 12.44 GiB | — | `965` passed (`a22_arm_parses_frs0_and_frs1` PASS); all `45` failures are untracked local fixture paths absent from isolated worktree (`HL_R13_LOADER_FIXTURES` / pre-lane toy receipt) |

## 2. Quiet Alternating `a22_stream_ab` A/B (`W16R2_8B_T128_H24`, `L=32`, `N=6`, 6 Alternating Passes)

- **Guard Run ID:** `54ff6717786d` (`agy-fused-rs-ab-l2`, `--class gpu`, `exit=0`, `wall=405s`, `peak_rss=33.30G`, `min_avail=158.75G`, `peak_vram=25,387 MiB`).
- **Arms:** `serve8+lanes2+ba1+frs0` (stock `f323bb82` baseline) vs `serve8+lanes2+ba1+frs1` (`HL_METAL_FUSED_RS=1`).
- **Pre-registered PASS rule:** `<= -3.0%` (`>= 105 ms/req`) steady gap reduction in `6/6` pairs (KILL `< 1.5%`), 100% byte-identical.
- **Verdict:** **CLEAR PASS — unanimous `6/6` wins, `-6.20%` median (`-6.14%` mean) steady gap reduction (`-220.4 ms/req` median, `+6.53%` steady throughput `35.86 -> 38.20 tok/s`, best `38.59 tok/s`), and `-0.3 GiB` lower peak footprint (`47.0 -> 46.7 GiB`).**

| Pass | `frs0` steady tok/s (gap s) | `frs1` steady tok/s (gap s) | Gap delta (ms) | Gap reduction | Tput gain | Peak GiB (`frs0` / `frs1`) |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 35.67 (3.5884) | 37.87 (3.3800) | -208.5 | +5.81% | +6.17% | 45.3 / 45.9 |
| 1 | 35.87 (3.5684) | 38.18 (3.3525) | -215.9 | +6.05% | +6.44% | 46.6 / 46.3 |
| 2 | 35.98 (3.5575) | 38.09 (3.3605) | -197.1 | +5.54% | +5.86% | 46.2 / 46.4 |
| 3 | 35.76 (3.5794) | 38.27 (3.3447) | -234.8 | +6.56% | +7.02% | 46.1 / 46.4 |
| 4 | 35.73 (3.5824) | 38.22 (3.3490) | -233.4 | +6.51% | +6.97% | 46.8 / 46.6 |
| 5 | 36.14 (3.5418) | 38.59 (3.3169) | -224.9 | +6.35% | +6.78% | 47.0 / 46.7 |
| **Summary** | **mean 35.86 (best 36.14)** | **mean 38.20 (best 38.59)** | **med -220.4 / mean -219.1** | **med +6.20% / mean +6.14%** | **+6.53% mean** | **max 47.0 / 46.7** |

Per-request phase medians (`n = 48` requests/arm, `[MEASURED]`):
- `frs0`: `seal 2.990 s`, `prove 3.942 s` (`commit 0.324`, `forks 3.514`, `join 0.075`), `wait 0.344 s`, mean latency `15.004 s`, amortized `32.98 tok/s`.
- `frs1`: `seal 2.821 s` (`-169 ms`), `prove 3.642 s` (`-300 ms`: `commit 0.297` `-27 ms`, `forks 3.279` `-235 ms`, `join 0.073`), `wait 0.299 s` (`-45 ms`), mean latency `14.218 s` (`-786 ms`), amortized `34.93 tok/s` (best `35.28`).

## 3. Strategic Takeaway & Composition Potential

- `OPT-NEXT-1` (`frs1`, `-6.2%` steady gap, `0` extra RAM) and our C2/C3 speedup bundle (`sf1` + `Opt 4` + `w16_histograms_cols`, `-4.9%` steady gap) operate on **completely disjoint kernels** (`commit A + commit H` vs opening folds + `mask_open` + histograms).
- Because both cut **device-side execution** directly without changing proof bytes, transcript order, RNG streams, or `zkp-core`, they are projected to compose cleanly on `W16R2_8B_T128_H24`.
- **Independent 6×5 Classifier App-Profile Replication (Claude, 2026-11-22T00:08:45Z, `results/zk60_fused_rs_app_20261121/`):** 2 sets × 4 legs (`off, on, on, off`, guard runs `62a672e9fe14`, `eb24a2825522`, `6226d3b93af4`, `1b44cef2d0d4`, 270/270 switch-on receipts accepted by `check-serve`). Mean gain **`+2.95%`** across 4 pairs (`+4.43%`, `+2.87%`, `+3.06%`, `+1.43%`; verdict: **"transfers, under the bar"** vs `+3.0%` bar); traced pair `+4.9%` (`42.49 -> 44.59 tok/s`, prover execution `-17.0 ms/block` + commit-to-start wait `-8.6 ms/block`, block wall `-26.8 ms/block`). Turning the switch on in the app stays Astra's call; default remains OFF.
