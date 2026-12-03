# Where proving time goes after D101

Opening and authenticating the A and H commitments takes **6.462 s of a 17.991 s trained J proof** and **5.116 s of its 10.301 s verification**. Building those commitments takes another 6.118 s on the prover. The first W2 batch claim evaluation is the largest component shared by both sides, at **1.922 s proving and 4.156 s verifying**. On the synthetic 8B J31 prover, the seven first-fold device rounds narrowly lead that batch evaluation. The previous terminal-pair fusion and equality-table cache have both completed their gates. These measurements rank the work that a different algorithm would have to improve. [Phase and subphase measurements](COMPUTE.json) · [Terminal-pair experiment](../zk60_astra_d101_target3b_20261203/README.md) · [Equality-table experiment](../zk60_astra_d101_target4_candidate_20261203/README.md)

The trained J commitment slowdown in the rejected equality-table build occurred predominantly **before the first Metal commitment command was submitted**. That interval grew by 447 and 516 ms in the two orders. The J process already exhibited a smaller difference in its first two commitments, before it used the equality table for the first time. Allocation, memory residency and host scheduling remain possible contributors. [Per-arm breakdown](COMMIT_ATTRIBUTION.json)

## Current serial costs

The refresh reuses eight admitted windows with 860 clean contention samples and 56 verified warm and measured receipts. The six measured native requests for each serial profile and side have complete Metal intervals. The reference column uses a separately built release binary. Wall and process CPU cover a whole request. Metal covers the union of device execution intervals within that request. Each number is the median of the relevant observations. The matched native inventory is identical across all six crates at the measured first parent and production checkpoint `dac2da98b`. [Source manifest](../zk60_astra_d101_target4_candidate_20261203/SOURCE.json) · [Reproduction and scope definitions](reproduce/RUNBOOK.md)

| Profile | Side | Native wall, s | CPU, core-s | Metal, s | Release wall, s | Three largest native phases by wall, s |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Trained 3B W16R2 | Prove | 6.666 | 19.409 | 2.571 | 6.630 | Sumcheck 2.328, witness sealing 1.545, A/H commit 0.950 |
| Trained 3B W16R2 | Check | 6.328 | 21.038 | 0 | 6.313 | Sumcheck 1.770, verifier preflight 1.296, block load 1.193 |
| Trained 3B J | Prove | 17.991 | 56.553 | 4.091 | 17.874 | A/H opening 6.462, A/H commit 6.118, sumcheck 2.411 |
| Trained 3B J | Check | 10.301 | 38.370 | 0 | 10.279 | A/H opening 5.116, sumcheck 1.777, verifier preflight 1.300 |
| Synthetic 8B J31 | Prove | 23.968 | 77.448 | 5.685 | 23.845 | A/H opening 8.380, A/H commit 7.739, sumcheck 3.998 |
| Synthetic 8B J31 | Check | 4.591 | 30.006 | 0 | 4.579 | A/H opening 3.055, sumcheck 0.968, block orchestration 0.139 |

A/H opening also leads prover process CPU at 29.329 core-s on J and 36.909 core-s on J31. The block sumcheck leads traced prover GPU execution at 1.543 s on J and 2.337 s on J31. GPU intervals inside those native phases can overlap host work. In the original D100 study, J prove/check took 21.537/15.717 s and J31 took 27.924/9.200 s. The current measurements include the three retained D101 changes. Individual experiments supply the matched comparisons for each change. [Original D100 study](../zk60_astra_d100_20261202/README.md) · [Full rankings by wall, CPU and Metal](COMPUTE.json)

## Inside the opening

The subphase observer covers the whole tower call and its wire encode or decode. Its exclusive clocks sum to the enclosing duration on each of the 696 measured block/side observations across J and J31. The native phase above wraps the tower method inside that block. The two totals therefore have different boundaries. Within each column below, every subphase time is an exclusive median of per-request sums. A dash indicates a prover-only operation.

| Scope, s per request | J prove | J check | J31 prove | J31 check |
| --- | ---: | ---: | ---: | ---: |
| Opening including wire | 6.562 | 5.199 | 8.503 | 3.158 |
| First W2 batch claim evaluation | 1.922 | 4.156 | 2.405 | 2.411 |
| First-fold backend rounds | 1.839 | — | 2.467 | — |
| First-fold backend begin | 0.906 | — | 1.130 | — |
| Batch NTT | 0.111 | 0.741 | 0.144 | 0.423 |

For a trained J request, even a 10% isolated reduction in first-W2 evaluation would save only about 0.192 s proving and 0.416 s checking if all other work stayed fixed. This arithmetic gives a scale for evaluating proposals. The serial trained prover uses eight lane threads and its independent checker uses four. Both sides evaluated the same first-W2 term geometry. The 2.16× checker/prover ratio measures elapsed time at those capacities. The independent executable timing and receipt parity gates determine whether a whole-request improvement exists. [Direct clocks](COMPUTE.json)

## Where the Target 4 regression starts

The table gives candidate minus parent for matched forward and reversed orders. Each arm used one warmup and three timed repetitions. Spread is the larger within-setting difference between order medians. Each of 1,856 A/H calls across both profiles and all warm and measured requests issued exactly three synchronous wide-commit commands. The host portions and submit-through-completion portion reconcile to each call's wall clock. All command buffers in these A/H phases supplied valid device clocks. CPU is process-wide user plus system time. Rows of paired medians need not add exactly. [Clocks, source digests and order comparisons](COMMIT_ATTRIBUTION.json)

| Trained J A/H commitment metric | Forward delta, ms | Reverse delta, ms | Spread, ms |
| --- | ---: | ---: | ---: |
| Whole commitment | +473.07 | +538.92 | 52.00 |
| Host interval before first submit | +446.82 | +515.95 | 48.15 |
| Between completed command and next submit | −2.66 | −0.19 | 5.22 |
| Host interval after last completion | −0.15 | +0.38 | 0.44 |
| Submit through synchronous completion | +34.92 | +18.97 | 11.30 |
| Of which submit to device start | −2.42 | +0.73 | 2.28 |
| Of which device execution | +42.04 | +18.59 | 13.36 |
| Process CPU, core-ms | +414.22 | +520.48 | 76.10 |

The pre-submit change is 94% and 96% of the paired whole-phase change. On the first A/H pair of the fresh warmup process, pre-submit time was 234.86/231.80 ms on the parent and 254.10/253.03 ms on the candidate. Both commitments completed before that process's first recorded compact fold. J31 provides a workload control. Its total A/H deltas were +5.57/+55.96 ms against a 50.93 ms spread, and pre-submit time changed −19.14/+18.40 ms against a 45.03 ms spread. Trained J peak tracked RSS was 19.12/19.15 GiB for the parents and 19.02/19.12 GiB for the candidates. Capacity samples cannot identify paging, cache residency or short-lived allocation work. [Complete trained J windows](../zk60_astra_d101_target4_candidate_20261203/J.json) · [Complete synthetic J31 windows](../zk60_astra_d101_target4_candidate_20261203/J31.json)

The first interval includes compact source preparation, CPU coin generation and salts, encoded-output allocation and zeroing, session acquisition, first-chunk upload and command encoding. The only changed native file implements first-fold planning and execution. Existing stamps separate pre-submit work from queueing and execution but cannot assign a causal share to any of those host operations. The uninstrumented whole-proof clock stayed inside its 159 ms spread in both orders. [Source construction](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs) · [CPU salt generation](../../ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs) · [Metal commitment](../../ops/zkp-mvp/gpu-metal/hashline/src/gpu/metal_wide_commit.rs) · [Source and ordinary-clock comparison](../zk60_astra_d101_target4_candidate_20261203/README.md)

A diagnostic could hold the trained J executable fixed and switch cache eligibility off/on/on/off in fresh processes. Match workers, fixture and warmup, retain three steady repetitions per arm and count actual cache entries. Time the source and salt generation, output zeroing, session acquisition, upload and encoding. Record wall, process CPU and fault deltas, plus the first A/H pair before activation as a control. Require the same direction in both orders outside the larger within-setting spread. If enabled versus disabled in the same executable cannot account for the shift, compare a matched-instrumentation parent to the disabled candidate to test build- or harness-dependent effects. This is a proposed diagnostic. The recorded decision on the candidate stands.

## Two-lane synthetic J31 throughput

Both baseline windows used two lanes, six workers per lane and a shared eight-slot fork pool. Each had 192 observed steady fork-slot acquisitions and reached eight active slots. The six steady requests account for 768 positions. The intervals partition queue entry through the last produced proof. Traced execution is the union on the device clock. A submitted interval runs from host submission through command completion on the GPU. The whole-device meter separately samples all GPU activity. [Stream windows and readback](COMPUTE.json)

| Queue to last proof | First parent window | Second parent window |
| --- | ---: | ---: |
| Wall, s | 39.593 | 39.766 |
| Padded positions/s | 19.397 | 19.313 |
| Traced Metal execution, s | 27.779 | 27.871 |
| Submitted work with no traced execution, s | 3.682 | 3.591 |
| No traced command outstanding, s | 8.132 | 8.304 |
| Mean process cores used | 12.50 | 12.53 |
| Whole-device meter | 81.2% | 77.8% |

The original shared-turn schedule spent 15.788 s with no command outstanding and delivered 15.84 positions/s. The newer stream still spends about eight seconds without an outstanding command. Assigning those gaps to one serial subphase would require correlated lane and subphase records. A separate headline window on the retained schedule measured 20.041 synthetic positions/s. [Original schedule](../zk60_astra_d100_20261202/README.md) · [Serving comparison](../zk60_astra_d101_headline_20261203/README.md)

## Trained request lengths

The trained headline processed 6,144 positions over 48 steady requests. The frozen template contributed 3,456 prefix tokens and 48 suffix tokens, private text contributed 822 and trailing padding contributed 1,818. The active lengths ranged from 87 to 93. Even the two shortest complete requests need 174 positions together. A separate serial fixture with 52 content tokens needs 125 positions. The measured serving rates were 26.153 padded positions/s and 3.499 content tokens/s. Sol's companion study counts the work that a distinct prefix-sharing protocol could avoid and identifies the checks it would still require. [Headline and corpus](../zk60_astra_d101_headline_20261203/J.json) · [Prefix reuse and proof obligations](../zk60_sol_prefix_reuse_20261203/README.md)
