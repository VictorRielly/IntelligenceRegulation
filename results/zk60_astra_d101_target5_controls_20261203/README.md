# Target 5 candidate correctness and activation

**The candidate executed the predicted grouping on every eligible fixed-coin block and preserved every tested proof and refusal.** All five profiles passed. Independent first-parent CPU executables also accepted eight fresh candidate receipts. The registered speed gates require separate measurements. [Baseline count](../zk60_astra_d101_target5_baseline_20261203/README.md) · [Acceptance plan](../../docs/zkmatrix-poc/ZK60_D101_TARGET5_PLAN.md)

| Profile | Active prover blocks | Active intact verifier blocks | Low trees executed per active block | Low trees avoided per active block |
| --- | ---: | ---: | ---: | ---: |
| W16R2 | 0 of 26 | 0 of 26 | — | — |
| /1 | 26 of 26 | 26 of 26 | 60,320 | 286,720 |
| /2 | 26 of 26 | 26 of 26 | 60,320 | 286,720 |
| J | 26 of 26 | 26 of 26 | 60,320 | 286,720 |
| J31 | 32 of 32 | 32 of 32 | 60,320 | 286,720 |

The observer counted **347,040 actual high-scale leaf additions** per active block, followed by **60,320 nonzero low-tree executions**. The fixed controls touched 60,320 of the 110,592 possible suffix-and-column pairs. They contained zero cancelled cells, zero all-zero cells and zero individual zero-valued deposits. W16R2 and the later unpaired J and J31 calls showed zero activation. Each avoided depth-eight tree removes 255 low-tree field products. That gives **73,113,600 fewer low-tree products per active block**, or 1,900,953,600 per trained J receipt and 2,339,635,200 per synthetic J31 receipt on each side. These counts exclude the cost of building the groups and accumulating high scales. [Per-block operation records](ACTIVATION.json)

The diagnostic placed an observer immediately after the actual field addition at a high-scale leaf. The same recursive arithmetic body served the ordinary and observed calls. An independent interval counter tracked expected visits and occupied pairs, while the low-tree counter advanced after a nonzero flush returned. For each admitted block, actual additions and distinct destinations agreed with the baseline interval union. The worker’s scale array measured 8,192 bytes per active tile. Up to eight tile calls ran simultaneously in these fixed-control builds. The two shared vectors had capacity for 512 bytes of suffix references and 3,267 bytes of group IDs per call. These are payload capacities. The largest recorded RSS across the candidate controls was 18.21 GiB, and the largest sampled GPU allocation was 6,238 MiB. [Native source, storage and guard records](SOURCE.json)

## Proof bytes, refusals and CPU readback

The ordinary candidate matched the first parent on all **146 ordered frame lengths and SHA-256 digests** and all **15 damaged-frame digests and exact verifier errors**. The counted candidate matched the ordinary candidate on the same corpus. All five intact receipts verified in both comparisons. [Parent and candidate parity](PARITY.json) · [Counted and ordinary parity](OBSERVED_PARITY.json)

Separate CPU-only first-parent executables accepted **eight fresh candidate receipts comprising 248 frames**. W16R2, /1, /2 and J each passed the trained parent verifier’s full proof and private input-opening checks. For four public synthetic J31 receipts, a separate parent process reconstructed the statement and checked all 34 frames against the producer’s native inventory before verifying. Every receipt passed at a 97-bit floor. A subsequent reader reopened the frames and confirmed their SHA-256 digests. [CPU readback and frame inventories](CROSS_CPU.json)

A dense arithmetic witness separated two cases absent from the fixed receipts. Two nonzero deposits cancelled in one cell, and a second cell received only a zero deposit. Both skipped the low tree. A third cell flushed. Seven deliberately unsupported inputs declined before writing any weights or activating the kernel. The standalone suite passed 42 tests with one existing test ignored at each of one, three and eight Rayon threads. [Witness and exact decline cases](reproduce/witness.rs.txt) · [Verified witness runs](SOURCE.json)

Sol’s candidate `a6fb204c4` and its parent `7895240ac` supplied the controls. All six native crate trees matched on each side of the integration `2ab2c4881` and its actual first parent `44b706eaa`. The only changed native files were `bat.rs` and `bat_kernel.rs`. [Integration tree comparison](INTEGRATION.json) · [Reproduction](reproduce/RUNBOOK.md)
