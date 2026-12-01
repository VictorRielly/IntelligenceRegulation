# D86 8B Route 1 (v2): frozen matched run

Date 2026-12-01. **Scope: benchmark-only, verifier not reviewed.** This is the
unmerged W16R2 D55 8B overlay with Route 1 scheduling (v2). Proofs come from the
v2 Metal prover and are checked by the rebuilt v1 CPU guest. Astra's
`d86_8b_matched.py` ran unchanged (SHA-256 `4cf197d2…f32f`, checked before and
after the run). The schedule is frozen: 2 lanes, 6 fork workers, seal pool 8,
32 GiB witness budget. What changed and why is in
`D86_8B_ROUTE1_V2_CHANGES.md`. Full numbers are in `D86_8B_ROUTE1_RESULT.json`
and `D86_MATCHED_8B_ROUTE1_COLLECT.json`, which is the driver's own `collect`
output.

## Verdict against Sol's frozen bands

The bands are from `D86_DENSE_WIDTH_SCALING_SCREEN.txt`, `3202ecbd…`.

| | Measured (48 timed requests, 6,144 positions) | Band | In band |
|---|---:|---|---|
| Raw BF16 | **1,611.15 positions/s** | 1,246–1,870 | yes |
| Proof (v2) | **34.92 positions/s** | 33.7–43.1 | yes |
| Factor | **46.14x** | 29–56x (70.9x refutes) | yes |

**Verdict: PASS.** All three measurements are jointly inside their bands, and the
factor is far below the 70.9x refutation line. Stage 3 (v1) measured 30.62
positions/s at 52.65x and got NEITHER. On the steady window, v2 runs at 1.141x
the v1 proof rate.

## Rates and factors

| Window | Raw | Proof | Factor |
|---|---:|---:|---:|
| Steady (48 timed) | 1,611.15 | **34.92** | **46.14x** |
| Pure cadence (128 / mean of 47 gaps, 3.597 s) | — | 35.58 | — |
| Cold / amortized (54 requests, 6,912 positions) | 830.05 | 33.17 | 25.02x |
| Through all CPU checks (prover start to last guest check, 394.74 s) | — | 17.51 | 47.40x |
| … the same, without the 66.1 s lock wait below (328.64 s) | — | 21.03 | 39.47x |

Notes:
- **The 66.1 s lock wait.** Another agent's guarded build (`agy-d86-v2-prover-build`,
  run `1ee507c0a108`, 61.3 s) took the heavy lock between my prover arm and my
  guest arm. It had waited through the whole prover arm, so neither measured
  window overlaps it. That wait still counts in the through-all-checks clock as
  measured.
- **Raw cold window.** The raw arm's cold 54-request window was slower than in
  Stage 3 (830 vs 1,127 positions/s); its steady window matched (1,611 vs 1,612).
  The cold and through-all-checks factors move with that first raw wave, not
  with the prover.

## Against P2's price (`P2_8B_TOKEN_STAGES_PRICING.md`, section 3)

| | P2 priced (detached finisher) | Measured |
|---|---|---|
| 48-request matched window | 34.7–36.0 positions/s | **34.92 (inside)** |
| Pure cadence | 35.4–36.8 positions/s | **35.58 (inside)** |
| Critical path | 3.48–3.62 s/req | 3.597 s mean gap; 3.665 s effective |

## Where the time goes (48 timed requests, mean per request)

| Phase | v1 (Stage 3) | v2 | Where it runs in v2 |
|---|---:|---:|---|
| Seal (32 witnesses) | 3.161 | 3.340 | `seal_turn` |
| Bounds commit | 0.215 | 0.229 | `seal_turn` |
| Stage IN | 0.139 | 0.134 | lane, **outside both turns** |
| 32 block forks | 3.318 | 3.392 | `prove_turn` |
| d55 join | 0.055 | 0.052 | `prove_turn` |
| Stage OUT | 0.598 | 0.786 | **detached** from the lane |
| Write (36 segments) | 0.336 | 0.268 | **detached** from the lane |
| `prove_turn` held | 4.111 | **3.445** | — |

- **The three constraints are now nearly equal.** Per request:
  - seal turn: 3.569 s;
  - prove turn: 3.445 s;
  - lane front loop (seal + bounds + IN + head + prove turn) over 2 lanes: 3.574 s.

  The measured mean gap is 3.597 s. `prove_wait_s` averaged 0.000, so the forks
  never waited for the turn. `prove_turn` was held for 94.0% of the steady
  window.
- **Overlap contention is visible.** Stage OUT rose from 0.598 s to 0.786 s, but
  it is off the critical path. Seal rose by 0.18 s and the forks by 0.07 s.
- **Utilisation.** Steady GPU busy was 91.37% (v1: 86.64%). Steady CPU busy was
  54.23% (v1: 54.42%).

## Resources

| Arm | Guard | Wall | Peak RSS | Guard peak GPU |
|---|---|---:|---:|---:|
| raw | `3af2c92a39be` | 15.7 s | 15.09 GiB | 17,385 MiB |
| prover (v2) | `9ea68e54a380` | 227.4 s | **34.26 GiB** | 24,505 MiB (sampled 24,621) |
| guest (v1 CPU) | `57cb1281293d` | 120.1 s | 13.04 GiB | — |

All peaks are far below the 200 GiB stop line.

## Latency

- **In service** (seal start to write end), 48 timed requests: median 8.236 s,
  mean 8.202 s, p95 8.481 s. v1 median: 8.242 s.
- **Completion gaps** (47): min 3.218 s, median 3.602 s, p95 3.744 s, max 3.753 s.
- **Guest verification** (each receipt plus both owner checks): median 3.495 s,
  max 3.622 s.

## Correctness

- **The v1 guest accepted all 54/54 v2 receipts.** All 54 had distinct frame sets
  and distinct published statements, `whole_run_floor_bits` was at least 95, and
  both owner checks passed on every receipt.
- **Next tokens matched BF16 on 54/54** (`mismatched_decision_indices = []`).
- **Receipts were deleted after the guest accepted them.** All 54 receipt
  directories are gone; every `frame_set_sha256` and `statement_sha256` is kept
  in the JSON ledger. Free disk afterwards: 138.4 GiB.

## Gate before the run (`D86_8B_ROUTE1_GATE.json`)

One trained request, prompt 0, proved by the v2 prover (guard `9201668fe4bb`,
26.43 GiB):

- **(a)** The v1 guest accepted it at 97 bits (at least 95 required), with all
  36 frames verified and both owner checks passed (guard `d5eb57a63ab8`).
- **(b)** Its next token is 311, equal to the Stage 3 BF16 argmax for prompt 0.
- **(c)** The v1 guest refused all six single-byte tamper controls (stage IN,
  d55 head, fork 17, boundary opening, tail S1 tag, stage OUT); no statement was
  published (guard `72c104b2011e`).

The audit ran under guard `f9efe300ca24`: no seeded-coin tokens or symbols, and
both default paths refuse without the switch.

## Builds (`D86_8B_ROUTE1_MANIFEST.json`)

- **v2 Metal prover:** guard `c818c51f3061`, SHA-256 `b2392ef5…7361`.
- **v1 CPU guest:** rebuilt from HEAD `6007ebf2` plus the v1 patch (guard
  `68ba5e94fba7`). Its SHA-256 is `d2dd0d6e…04d6`, which **does not match** the
  v1 manifest's `e2bc97d1…dc40`; the byte length is identical (3,022,464).
  - Probable cause: the binary embeds 25 absolute source paths of its path
    dependencies, and this build ran in a different directory from the original.
    That cause is not proven, because the original binary is gone.
  - Every patched v1 source file hashes equal to the v1 manifest.
  - HEAD differs from the v1 base `1862951e` only in two test files.
