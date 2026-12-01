# T-F1: device busy in the last 0.38 s of the 8B fork window

Benchmark-only, verifier not reviewed. One trained 8B request (prompt 0 of the frozen workload), six fork workers, solo; measurement only (no proof byte changed).

## Verdict: inconclusive

- Device busy fraction, last 0.38 s of the fork window: **0.610**
- Device busy fraction, middle waves (2.15 s, 1.38 to 3.53 s): **0.865**
- Ratio last / middle: **0.705** (PASS needs <= 0.5; FAIL needs >= 0.9; between is inconclusive)
- Sensitivity, fixed middle (0.8 s to end - 0.4 s): busy 0.765, ratio 0.797
- Mean command buffers executing at once, last / middle: 1.08 / 2.17 (ratio 0.497)
- Coarse ioreg 'Device Utilization %' (0.25 s samples), last / middle: 89.0 / 92.0

Replicate (same binaries, second request, same script): last 0.571, middle 0.866, ratio 0.659, verdict inconclusive; fork wall 3.380 s (this run: 3.852 s; gate (d): 3.387 s). Replicate files: TF1_RESULT_replicate.json.

## Reading

The device had spare capacity in the tail, but less than the PASS line asks for: with two forks running, command buffers were on the device about 57 to 61 % of the time against about 86 to 87 % with six forks, and the average number of command buffers in flight halves. That is evidence that part of the 0.32 to 0.37 s tail is not device-limited, and it does not meet the 'at most half' criterion. It also does not meet the FAIL criterion (within 10 %), so the 2 % recoverable-gain floor is neither confirmed nor refuted by this trace. The last two forks run at 0.32 to 0.40 s of core time against about 0.5 s at six concurrent, so they are faster alone, as the handoff read.

## Method and resolution

- device busy: union (>= 1 executing) of Metal command-buffer [GPUStartTime, GPUEndTime] intervals of the prover process, all queues, from the existing HL_A27_GPU_TRACE trace, clipped to each 50 ms bin; the GPU clock is the Mach host clock the fork stamps use
- resolution: 50 ms bins (command-buffer timestamps themselves are sub-millisecond); fork stamps from mach_absolute_time
- caveat: a command buffer executing is not the same as the GPU being full: busy fraction counts time with at least one command buffer on the device, not the share of its cores; mean_concurrent_cbs is the summed command-buffer time per bin over the bin width
- corroboration: whole-device 'Device Utilization %' from ioreg every 0.25 s (coarse), listed in ioreg_samples
- trace cost: the A27 trace formats one line per command buffer (a mutex and a buffered write); it perturbs the run slightly, which the fork wall below (served event) lets the reader judge
- command buffers in the fork window: 577 (of 976 in the process); out-of-order stamps: 0; call sites: {'batch': 385, 'commit': 64, 'spfold': 64, 'gather': 64}
- fork stamps: mach_absolute_time at the start and end of each fork's `prove_one` (and at the worker's receive), per worker; the feed loop's loop-start, witness-ready and handoff stamps per block are in `TF1_RESULT.json` (`feed`).
- middle waves: from the end of the last of forks 0-5 to the start of the first of forks 30-31.

## Gates

- CPU guest built from the v2 overlay without the timing patch: accepted = True, frames verified 36, whole-run floor 97 bits, input/output owner checks True/True, receipt frame set unchanged by the check: True
- next token 311 (expected 311): match = True
- receipt 823958512 bytes, frame-set sha256 5ed5919ea0628bd55733893f390edd454481b51067d8902ef93dca5c29b190fa
- schedule: {'prover_lanes': 2, 'fork_workers': 6, 'seal_pool': 8, 'witness_budget_gib': 32, 'shared_blocks': True, 'bounds_ahead': True, 'fused_rs': True, 'sparse_fold': True, 'oracle': False}
- guard runs: prover f24502249e1d (peak RSS 27.0 GiB, peak VRAM 22651 MiB), guest 2393df153e2c (peak RSS 11.1 GiB)
- replicate guard runs: prover bb64db70844b, guest 8cc3899f0c0e
- builds (guard class build): Metal prover = v2 overlay + tf1_timing.patch, sha256 a7d4177375cb12693973577ad315ad99e7fe939f6f32b56cb713d20c4f808ac9; CPU guest = v2 overlay only, sha256 6af4de95460d3a925080a24a49aa9d240f15b0ce679a7ef4a89d834ce231dbe7
- tf1_timing.patch sha256 bf7baf8462907f89f75503d5109af0fbaf25725ba847b437f2198d2e060df236; v2 overlay patch sha256 fcc9330d0f1e526072cd54baaa825f14f1a5fb45a5c391c878c28b7615db484b

## Per-fork table (seconds from the fork window start)

| k | worker | start | end | core |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0.000 | 1.365 | 1.365 |
| 1 | 5 | 0.000 | 1.376 | 1.376 |
| 2 | 1 | 0.000 | 1.374 | 1.374 |
| 3 | 3 | 0.000 | 1.366 | 1.366 |
| 4 | 4 | 0.000 | 1.375 | 1.375 |
| 5 | 2 | 0.000 | 1.366 | 1.366 |
| 6 | 0 | 1.365 | 1.929 | 0.564 |
| 7 | 2 | 1.366 | 1.931 | 0.564 |
| 8 | 3 | 1.366 | 1.929 | 0.563 |
| 9 | 1 | 1.375 | 1.940 | 0.565 |
| 10 | 4 | 1.375 | 1.940 | 0.565 |
| 11 | 5 | 1.376 | 1.941 | 0.565 |
| 12 | 3 | 1.929 | 2.481 | 0.552 |
| 13 | 0 | 1.930 | 2.475 | 0.545 |
| 14 | 2 | 1.931 | 2.479 | 0.549 |
| 15 | 1 | 1.940 | 2.481 | 0.541 |
| 16 | 4 | 1.940 | 2.512 | 0.572 |
| 17 | 5 | 1.941 | 2.497 | 0.556 |
| 18 | 0 | 2.475 | 2.983 | 0.509 |
| 19 | 2 | 2.480 | 3.004 | 0.525 |
| 20 | 1 | 2.481 | 3.028 | 0.547 |
| 21 | 3 | 2.481 | 3.031 | 0.550 |
| 22 | 5 | 2.497 | 3.048 | 0.551 |
| 23 | 4 | 2.512 | 3.048 | 0.536 |
| 24 | 0 | 2.983 | 3.529 | 0.545 |
| 25 | 2 | 3.004 | 3.530 | 0.526 |
| 26 | 1 | 3.028 | 3.537 | 0.510 |
| 27 | 3 | 3.031 | 3.537 | 0.507 |
| 28 | 5 | 3.048 | 3.548 | 0.500 |
| 29 | 4 | 3.048 | 3.559 | 0.511 |
| 30 | 0 | 3.529 | 3.852 | 0.323 |
| 31 | 2 | 3.530 | 3.852 | 0.322 |

Worker finish times: {'0': 3.8522, '1': 3.5375, '2': 3.8524, '3': 3.5373, '4': 3.5592, '5': 3.5479}; 3 workers finished more than 0.3 s before the window end; idle worker-seconds to the window end 1.2284 (0.2047 s of wall over six workers).

Fork window 3.852 s; the served-event fork wall is 3.852 s (gate (d): 3.387 s). The first wave of this run took longer than gate (d)'s first wave; the replicate's did not (see the replicate file).

## 50 ms bins (busy fraction; mean command buffers in flight; forks running)

| bin | from s | busy | in flight | forks |
|---:|---:|---:|---:|---:|
| 0 | 0.00 | 0.000 | 0.00 | 6 |
| 1 | 0.05 | 0.000 | 0.00 | 6 |
| 2 | 0.10 | 0.333 | 0.33 | 6 |
| 3 | 0.15 | 0.544 | 0.54 | 6 |
| 4 | 0.20 | 0.467 | 0.47 | 6 |
| 5 | 0.25 | 0.361 | 0.36 | 6 |
| 6 | 0.30 | 0.449 | 0.45 | 6 |
| 7 | 0.35 | 0.770 | 1.48 | 6 |
| 8 | 0.40 | 0.368 | 0.71 | 6 |
| 9 | 0.45 | 0.166 | 0.32 | 6 |
| 10 | 0.50 | 0.000 | 0.00 | 6 |
| 11 | 0.55 | 0.000 | 0.00 | 6 |
| 12 | 0.60 | 0.000 | 0.00 | 6 |
| 13 | 0.65 | 0.000 | 0.00 | 6 |
| 14 | 0.70 | 0.952 | 2.34 | 6 |
| 15 | 0.75 | 0.691 | 1.72 | 6 |
| 16 | 0.80 | 0.632 | 1.40 | 6 |
| 17 | 0.85 | 0.200 | 0.53 | 6 |
| 18 | 0.90 | 0.000 | 0.00 | 6 |
| 19 | 0.95 | 0.689 | 1.82 | 6 |
| 20 | 1.00 | 0.000 | 0.00 | 6 |
| 21 | 1.05 | 0.183 | 0.18 | 6 |
| 22 | 1.10 | 1.000 | 2.65 | 6 |
| 23 | 1.15 | 1.000 | 2.81 | 6 |
| 24 | 1.20 | 0.050 | 0.06 | 6 |
| 25 | 1.25 | 0.270 | 0.73 | 6 |
| 26 | 1.30 | 0.598 | 1.40 | 6 |
| 27 | 1.35 | 0.251 | 0.46 | 12 |
| 28 | 1.40 | 0.797 | 1.40 | 6 |
| 29 | 1.45 | 0.890 | 2.09 | 6 |
| 30 | 1.50 | 0.835 | 1.74 | 6 |
| 31 | 1.55 | 0.774 | 1.74 | 6 |
| 32 | 1.60 | 0.340 | 0.50 | 6 |
| 33 | 1.65 | 1.000 | 3.00 | 6 |
| 34 | 1.70 | 1.000 | 2.99 | 6 |
| 35 | 1.75 | 1.000 | 3.00 | 6 |
| 36 | 1.80 | 1.000 | 2.97 | 6 |
| 37 | 1.85 | 0.901 | 2.36 | 6 |
| 38 | 1.90 | 0.567 | 1.34 | 12 |
| 39 | 1.95 | 0.651 | 1.41 | 6 |
| 40 | 2.00 | 1.000 | 2.79 | 6 |
| 41 | 2.05 | 0.870 | 2.35 | 6 |
| 42 | 2.10 | 0.722 | 1.27 | 6 |
| 43 | 2.15 | 0.755 | 1.62 | 6 |
| 44 | 2.20 | 1.000 | 2.72 | 6 |
| 45 | 2.25 | 1.000 | 2.98 | 6 |
| 46 | 2.30 | 1.000 | 3.00 | 6 |
| 47 | 2.35 | 1.000 | 2.86 | 6 |
| 48 | 2.40 | 0.986 | 2.71 | 6 |
| 49 | 2.45 | 0.504 | 1.06 | 11 |
| 50 | 2.50 | 0.617 | 1.49 | 7 |
| 51 | 2.55 | 0.923 | 2.11 | 6 |
| 52 | 2.60 | 0.667 | 0.94 | 6 |
| 53 | 2.65 | 1.000 | 2.93 | 6 |
| 54 | 2.70 | 0.878 | 1.66 | 6 |
| 55 | 2.75 | 1.000 | 2.40 | 6 |
| 56 | 2.80 | 1.000 | 3.00 | 6 |
| 57 | 2.85 | 0.987 | 2.77 | 6 |
| 58 | 2.90 | 1.000 | 2.33 | 6 |
| 59 | 2.95 | 0.952 | 2.28 | 7 |
| 60 | 3.00 | 0.747 | 1.51 | 11 |
| 61 | 3.05 | 0.744 | 1.67 | 6 |
| 62 | 3.10 | 0.983 | 2.69 | 6 |
| 63 | 3.15 | 0.778 | 1.77 | 6 |
| 64 | 3.20 | 0.803 | 1.68 | 6 |
| 65 | 3.25 | 1.000 | 2.53 | 6 |
| 66 | 3.30 | 1.000 | 2.89 | 6 |
| 67 | 3.35 | 1.000 | 2.79 | 6 |
| 68 | 3.40 | 1.000 | 2.86 | 6 |
| 69 | 3.45 | 0.994 | 2.41 | 6 |
| 70 | 3.50 | 0.770 | 1.15 | 8 |
| 71 | 3.55 | 0.523 | 0.92 | 3 |
| 72 | 3.60 | 0.481 | 0.64 | 2 |
| 73 | 3.65 | 0.176 | 0.20 | 2 |
| 74 | 3.70 | 0.719 | 1.29 | 2 |
| 75 | 3.75 | 0.827 | 1.61 | 2 |
| 76 | 3.80 | 0.587 | 1.13 | 2 |
| 77 | 3.85 | 0.000 | 0.00 | 2 |

The last bin is shorter than 50 ms. Raw spans and stamps: `tf1_trace.json`; run script: `run_tf1.py`; patch: `tf1_timing.patch`.
