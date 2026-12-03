# Target 5 baseline for first-W2 claim evaluation

**Target 5 passed its baseline count gate.** The two independent counters agreed on all 788 primary compact-block observations across the prover and verifier, including all four compact profiles with both fixed and fresh randomness.

The paired BAT call visits 347,040 aligned 256-column intervals per compact block. Grouping visits by the exact last eight field coordinates and the physical column interval gives **60,320 distinct pairs**. The other **286,720 visits (82.62%)** repeat a pair. Sharing one depth-eight equality tree across each pair could avoid **73,113,600 field products per block**, before accounting for the cost of grouping and accumulating scales. A 26-block trained J receipt exposes 1,900,953,600 such products on each side. The 32-block synthetic J31 receipt exposes 2,339,635,200 on each side. [Fixed native census](FIXED_CENSUS.json) · [Fresh native census](FRESH_CENSUS.json)

| Profile | Fixed eligible blocks per side | Fresh receipts | Fresh eligible blocks per side | Later unpaired calls per side, fixed / fresh |
| --- | ---: | ---: | ---: | ---: |
| W16R2 | 0 | 2 | 0 | 0 / 0 |
| /1 | 26 | 2 | 52 | 0 / 0 |
| /2 | 26 | 2 | 52 | 0 / 0 |
| J | 26 | 2 | 52 | 1 / 2 |
| J31 | 32 | 4 | 128 | 1 / 4 |

The trained profiles used the pinned 52-token classifier input, 128 positions and 26 blocks. J31 used a public synthetic 32-block fixture that varies its input by request. Each admitted call had 36 A rows, 40 H rows, two widths of 1,048,576, extent 128 and seven row variables. Of 3,267 terms, 1,681 carried evaluation points. The 24 short terms fell below depth eight. All 1,657 long terms had valid dyadic alignment and shared 27 exact suffixes. Each W16R2 receipt traversed 26 owned blocks on each side. Its eligible-call count was zero. The later unpaired calls in J and J31 had width 524,288 and occurred outside the compact block scope. Actual candidate activation was zero throughout this baseline. [Observer definitions](../zk60_sol_d101_target5_plan_20261203/BASELINE_SCHEMA.md)

## How the counts were checked

Sol’s observer sets one bit per absolute interval in a bitset keyed by all sixteen canonical field limbs. The second observer stores each qualifying term as one half-open interval, sorts by exact suffix and position, then merges overlapping and touching intervals. Every eligible native caller asserted equality of long-term count, key count, visits and occupied cells. The outer reader joined separately logged counts by the public block index and actual protocol role. It then checked every corresponding prover and intact verifier row. [Independent interval implementation](reproduce/oracle.rs.txt) · [Native source and binary identities](SOURCE.json)

The registered ceiling was 110,592 occupied pairs per compact fixed block. An independent pre-run calculation from the previous 110-block inventory tightened the ceiling to 73,632. The observed 60,320 clears both. The proposed kernel still needs actual high-scale deposits, low-tree flushes, cancellation counts, exact parity and the registered checker and prover timing gates. [Registered plan](../../docs/zkmatrix-poc/ZK60_D101_TARGET5_PLAN.md) · [Pre-run arithmetic bound](PREVIOUS_BOUND.json)

## Proof and verification controls

All five fixed-coin receipts passed their native intact verifiers. Every one of the 146 ordered frame lengths and SHA-256 digests matched the ordinary parent. For each profile, the same three mutations produced identical damaged-frame digests and identical verifier errors. The refusal attempts have separate call counts in the fixed census. [Ordered frames and refusals](PARITY.json)

All twelve fresh receipts verified and had distinct ordered frame inventories. An independent readback reopened all 360 frames. The eight trained receipts used separate Metal prover and CPU verifier processes. The four synthetic J31 receipts used the native in-process checker after writing and reading back the full 34-frame receipt. All twelve verified at a 97-bit floor. The /1 and /2 input-owner checks also verified the private opening against the 52-token input, and all 104 additional block observations matched the main verifier. [Fresh receipts and ordered digests](FRESH_RECEIPTS.json)

The six native crate trees at the inspected production commit `7895240ac7f3` matched the retained first parent `932d6a828d7e`. A second clean staging reproduced all three observer source inventories. One request for build admission expired while the fixed proof job held the shared slot. The subsequent build passed. In an earlier fresh run, J produced two additional verified receipts with the same counts. The resident prover then rejected the /1 selector before producing a proof for it. The complete run used the supported release commands for each profile and generated all twelve receipts anew. The earlier two J receipts are recorded separately. [Native provenance and superseded run](SOURCE.json) · [Reproduction](reproduce/RUNBOOK.md)
