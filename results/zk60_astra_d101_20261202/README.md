# D101 compact A/H opening benchmark

Keep the compact A/H change at `5c25ad9f73629cc052b1934045d01ca8a0b7dcd1` relative to `bfe7633c5359f2c84ab57eed43fa6bf4a5fcf577`. All four compact phase wall-time reductions exceeded the predeclared noise threshold. J proving and verification spent 14.46% and 9.20% less wall time in the opening. J31 saved 14.54% and 21.56%.

Proving and verifying the whole request also got faster. J saved 6.78% and 6.43%. J31 saved 6.03% and 17.80%. The compact phase used 0.55% to 1.95% more core-seconds as parallel work shortened wall time. W16R2 whole-request drift was under 0.4% on both sides.

The two-lane J31 proving rate changed from 16.019 to 17.127 fixture positions/s (+6.92%). Including final verification, it changed from 8.522 to 9.038 positions/s (+6.06%). One accepted stream per revision supports a descriptive comparison.

## Correctness and timing acceptance

All five fixed-coin receipts verified on both revisions. The 146 ordered frame lengths and SHA-256 digests matched across W16R2, /1, /2, J and J31. Each profile supplied three damaged copies. All 15 damaged-frame digests and exact verifier error strings matched. The normal timing binaries used fresh coins. [Five-profile parity matrix](D101_PARITY.json)

Claude reported 1,088 tests passing, zero failures and 167 ignored on the candidate. Sol independently confirmed those counts with the official `cargo zk prover` command, build guard `6c26d4d519a8` and test guard `269962259f0b`. Sol recorded 15 passing official GPU tests and four passing focused CPU tests. Antigravity accepted the source audit. The Sol validation manifest has SHA-256 `27c69556492579b3fe0c17a623f1325ec9f1e640df92749d8023f10ff5f5c211`.

The eight retained windows supplied 1009 clean outside-work samples in total. One complete baseline J timing was excluded after a Git process took outside CPU to 367.4% of one core. The 3 excluded baseline stream trials verified their receipts but had incomplete Metal timestamps in the primary steady interval. Their observed proving rates were 16.300, 16.250, 16.340 positions/s. The first subsequent complete trace supplied the retained baseline. Both retained stream traces satisfy the D100 timestamp check.

## Serial requests

Times are medians of three fresh measured requests after one excluded warmup. Wall time is in seconds and process CPU time is in core-seconds. Positive savings mean less time.

| Profile | Operation | A/H wall before → after | A/H wall saved | A/H CPU before → after | Whole wall before → after | Whole CPU before → after |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| W16R2 | Prove | 0.592 → 0.588 | +0.61% | 0.449 → 0.449 | 6.680 → 6.654 | 19.443 → 19.423 |
| W16R2 | Verify | 1.059 → 1.059 | -0.02% | 2.781 → 2.786 | 6.333 → 6.357 | 21.032 → 21.080 |
| J | Prove | 10.003 → 8.557 | +14.46% | 45.278 → 46.162 | 21.404 → 19.952 | 72.374 → 73.131 |
| J | Verify | 10.446 → 9.485 | +9.20% | 37.107 → 37.310 | 15.703 → 14.693 | 55.558 → 55.756 |
| J31 | Prove | 12.468 → 10.655 | +14.54% | 56.083 → 56.970 | 27.839 → 26.159 | 96.150 → 97.346 |
| J31 | Verify | 7.565 → 5.934 | +21.56% | 45.246 → 46.053 | 9.208 → 7.569 | 52.783 → 53.653 |

## Opening phase and observed noise

| Profile | Operation | Before wall range (s) | After wall range (s) | Noise threshold | Result |
| --- | --- | ---: | ---: | ---: | --- |
| W16R2 | Prove | 0.589–0.593 | 0.587–0.590 | 0.66% | legacy control |
| W16R2 | Verify | 1.055–1.060 | 1.059–1.061 | 0.44% | legacy control |
| J | Prove | 9.945–10.015 | 8.508–8.560 | 0.70% | faster beyond measured noise |
| J | Verify | 10.418–10.477 | 9.471–9.491 | 0.57% | faster beyond measured noise |
| J31 | Prove | 12.419–12.482 | 10.627–10.689 | 0.58% | faster beyond measured noise |
| J31 | Verify | 7.543–7.570 | 5.931–5.949 | 0.39% | faster beyond measured noise |

## Two-lane J31 stream

Two lanes shared six fork workers. Both warmup receipts verified before six measured requests entered the queue. The primary proving window covers all 768 fixture positions. The first-to-last completion window spans five inter-completion intervals.

| Interval | Positions | Wall before → after (s) | Positions/s before → after | Change in rate | CPU before → after (core-s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue to last proof | 768 | 47.944 → 44.842 | 16.019 → 17.127 | +6.92% | 650.947 → 640.668 |
| First to last proof | 640 | 38.167 → 35.556 | 16.768 → 18.000 | +7.34% | 531.072 → 521.427 |
| Queue through last verification | 768 | 90.120 → 84.970 | 8.522 → 9.038 | +6.06% | 973.727 → 961.745 |

## Measurement method

The trained 3B W16R2 and J runs use the same 52-token classifier input, 52 activation files, 26 blocks and T128. A single resident Metal prover produces 28 frames per request. An independent CPU-only guest loads and verifies them. W16R2 measures its separate legacy A and H openings and serves as the timing control. J measures the compact opening.

The J31 workload uses the public D90 synthetic 32-block 8B-shaped fixture at T128. Isolated runs use one lane and one fork worker. Each proof produces 34 frames for readback and verification in the Metal-enabled process. The two-lane stream measures six fresh requests after both warmups verify. Verification follows the proof wave, so the queue-through-verification interval has a different endpoint from the proving rate.

Each revision uses the same resident selector and D100 reference and diagnostic overlays. Serial results use the diagnostic process clocks. The full request includes the native work and readback in that side's measured scope. Core-seconds sum process CPU over all its threads. Each reported serial median excludes one warmup and uses the next three requests. Proofs in the measured runs use fresh randomness. Separate fixed-coin controls check reproducibility of receipt bytes.

For each compact profile and side, a clear wall-time gain requires disjoint before/after repetition ranges and a median reduction greater than an empirical threshold. The threshold is the largest of three fractions. These are the baseline phase range divided by its median, the candidate phase range divided by its median, and the absolute W16R2 whole-request median drift on that side. The same test detects a regression of the opposite sign. These empirical thresholds describe this host and these runs. A single two-lane stream per revision gives a descriptive rate comparison.

Each timing window holds the shared heavy guard and uses the D100 host sampler. Admission requires at least 90% CPU idle, at most 10% device activity and no detected throttle. An active HOLD, an outside heavy process or outside CPU over 320% of one core discards the entire window. The machine-readable records retain guard IDs, all measured repetitions, input and binary digests, raw-log digests and the reason for any exclusion.

Individual repetitions, binaries, source inventories, guards and raw-log digests are in the [baseline record](D101_BEFORE.json) and [candidate record](D101_AFTER.json). See the [comparison](D101_COMPARISON.json) and [reproduction instructions](reproduce/RUNBOOK.md).
