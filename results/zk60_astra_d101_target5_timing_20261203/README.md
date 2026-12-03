# Target 5 serial timing and the legacy hold

**HOLD.** The grouped first-W2 calculation met every required serial gain on trained J and synthetic J31. The ordinary legacy W16R2 proof and check passed their no-regression lines. The equal-instrumentation W16R2 whole proof took **45.8 and 46.2 ms longer** in the two orders, beyond the registered **0.20 ms** spread. The equal-instrumentation legacy check also crossed its regression line in the forward order. The ordinary two-lane J31 stream is pending. [Registered criteria](../../docs/zkmatrix-poc/ZK60_D101_TARGET5_PLAN.md)

## Gains and controls

Each saving is parent time minus candidate time. Forward ran parent then candidate. Reverse ran candidate then parent. Spread is the larger absolute change between the two parent medians or the two candidate medians. The ordinary trained check used four threads.

| Profile and clock | Forward saving | Reverse saving | Spread |
| --- | ---: | ---: | ---: |
| Trained J checker first-W2 | 3.255 s (78.24%) | 3.258 s (78.29%) | 0.0017 s |
| Trained J prover first-W2 | 1.498 s | 1.498 s | 0.0005 s |
| Trained J ordinary full check | 3.257 s | 3.279 s | 0.0139 s |
| Trained J ordinary full prove | 1.854 s | 1.593 s | 0.272 s |
| Synthetic J31 checker first-W2 | 1.845 s (78.22%) | 1.927 s (78.54%) | 0.094 s |
| Synthetic J31 prover first-W2 | 1.844 s | 1.935 s | 0.101 s |
| Synthetic J31 ordinary full check | 1.833 s | 1.918 s | 0.081 s |
| Synthetic J31 ordinary full prove | 1.967 s | 2.107 s | 0.093 s |
| Legacy W16R2 ordinary full check | −6.56 ms | 15.02 ms | 11.91 ms |
| Legacy W16R2 ordinary full prove | 4.05 ms | 0.95 ms | 54.34 ms |
| Legacy W16R2 diagnostic full check | −25.99 ms | 3.43 ms | 18.50 ms |
| Legacy W16R2 diagnostic full prove | −45.83 ms | −46.20 ms | 0.20 ms |

The ordinary trained J check fell from 10.265 to 7.008 s forward and from 10.273 to 6.994 s reverse. Synthetic J31 is the 32-block workload. Its timings have their own input, proof and checker configuration. All twelve windows passed quiet admission and contention checks on the first attempt. [Trained J paired medians](windows/J-decision.json) · [Synthetic J31 paired medians](windows/J31-decision.json) · [Legacy paired medians](windows/W16R2-decision.json)

## Where the legacy diagnostic time went

The archived reader partitions the exact median request from each diagnostic window into exclusive intervals. For each matched order the interval changes sum to the whole-request change. In the forward proof comparison, witness sealing took 79.63 ms longer while block sumcheck and the native-run residual fell by 23.66 and 13.42 ms. In reverse, witness sealing took 8.55 ms less and the native-run residual rose by 38.13 ms. The A/H opening group rose by 3.16 and 0.18 ms. The largest contributors differ between orders. W16R2 had zero grouped calls in the separate activation controls. The available clocks leave the cause unresolved. [Matched legacy phase partitions](LEGACY_PHASES.json) · [Observed activation and controls](../zk60_astra_d101_target5_controls_20261203/README.md)

The forward legacy diagnostic check spent an extra 24.91 ms in block sumcheck. That phase fell by 1.16 ms in reverse. The three measured whole-proof times within each legacy diagnostic window spanned 32–95 ms. The registered rule uses the **between-window medians**, which give the 0.20 ms spread above. [Per-request clocks and admissions](windows/W16R2-results.json)

## Scope and reproduction

The candidate was integrated revision `2ab2c4881` and the parent was its first parent `44b706eaa`. The source inventory records all twelve serial executables, the fixed fixture, and both sets of build guards. The diagnostics used the same exclusive first-W2 clocks on both revisions. Ordinary programs used their release code. The twelve accepted windows verified **80 distinct receipts and 2,432 frames**, with a minimum 97-bit floor. Peak RSS was **19.11 GiB** and peak GPU memory was **6.15 GiB** across those windows. [Source and builds](SERIAL_SOURCE.json) · [Resource and receipt audit](SERIAL_AUDIT.json) · [Reproduction](reproduce/RUNBOOK.md)

Each archived window includes every measured repetition, ordinary and diagnostic medians, verifier outcomes and hashes of its raw host observations. The binary and phase records support serial performance claims. The two-lane queue-to-last-proof and queue-through-last-independent-check criteria remain open. [Trained J windows](windows/J-results.json) · [Synthetic J31 windows](windows/J31-results.json)
