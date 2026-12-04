# Target 5 legacy W16R2 attribution

**The registered follow-up clears the W16R2 hold.** The candidate proof took 34.63 ms longer than its parent in the forward order. Adding an uncalled routine to the parent increased that same clock by 54.92 ms. In reverse, the candidate exceeded both comparison lines. The verifier stayed within its parent/candidate spread in each order. Neither clock met the two-order attribution rule. The ordinary two-lane J31 stream is a separate open criterion. [Decision and all six medians](DECISION.json) · [Original serial result](../zk60_astra_d101_target5_timing_20261203/README.md)

| Registered native clock | Candidate minus parent, forward / reverse | Layout minus parent, forward / reverse | Parent/candidate spread | Orders clearing both lines |
| --- | ---: | ---: | ---: | --- |
| Whole prove | +34.63 / +32.46 ms | +54.92 / +30.03 ms | 12.85 ms | Reverse only |
| Whole check | +13.40 / +1.56 ms | −17.30 / −1.41 ms | 20.29 ms | Neither |

Claude registered the six windows in parent, candidate, layout, layout, candidate, parent order. Each window used one warmup and nine measured requests. Proving used eight threads and the independent CPU verifier used four. The attribution line required the candidate-minus-parent delay to exceed both the larger absolute same-revision spread and the absolute layout-minus-parent change in **each** order. A qualifying slowdown on either whole prove or whole check would have retained the hold. Applying the same comparison to independent caller clocks gives the same per-order outcomes. [Measured requests, caller clocks and admissions](WINDOWS.json)

The six within-window ranges were 56.4, 79.3, 90.1, 84.1, 92.1 and 86.4 ms for whole prove, and 40.3, 58.6, 28.0, 33.0, 21.6 and 33.6 ms for whole check. The original three-repetition diagnostic remains part of the record. This result resolves the registered attribution decision. The precise cause of the observed time shifts remains open. [Original phase partitions](../zk60_astra_d101_target5_timing_20261203/LEGACY_PHASES.json)

## What the layout control changes

Parent and candidate reused the exact four diagnostic classifiers from the original run at `44b706eaa` and `2ab2c4881`. Sol reconstructed the parent's 368 diagnostic example sources and added an uncalled 5,280-byte routine in `bat_kernel.rs`. In each CPU and Metal executable the layout control and candidate increased the final text section by exactly 5,280 bytes over the parent. The retained routine comprises 1,319 AArch64 no-ops and a return, with a static anchor and zero direct branches into the routine. Individual functions can occupy different addresses in the two executables. [Independent executable inventory](BINARY_INVENTORY.json) · [Sol's source, build and linked-code checks](LAYOUT.json)

## Verification and storage

All six quiet guards succeeded on their first attempt. The 60 distinct receipts passed independent CPU verification and input-owner checks at a 97-bit floor. The audit reconciles all 1,680 ordered frame sizes and SHA-256 values against the retained inventory and each native proving log's segment sizes. Peak RSS was 16.77 GiB and peak GPU memory was 6.09 GiB. [Frame, guard and release audit](AUDIT.json)

After each guard ended, the runner hashed the 280 frames and recorded each statement and frame inventory. It then released that window's freshly generated binary payloads before creating the next window's wrapper directory. The clocks, verifier statements, logs and frame digests were retained. Fresh coins produce new receipts on regeneration. [Reproduction instructions](reproduce/RUNBOOK.md)
