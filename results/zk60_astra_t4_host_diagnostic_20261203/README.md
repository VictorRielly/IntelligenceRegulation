# What the Target 4 host diagnostic found

**The original 447/516 ms trained J pre-submission slowdown did not recur.** Switching the cache on in one executable changed this interval by −12/−1 ms. Rebuilding the parent with the same probes and comparing it to the cache-disabled candidate changed it by +50/−11 ms. Both interventions missed the pre-registered majority thresholds of +223/+258 ms. CPU salt generation was the largest host operation at 3.3–3.4 s per request. Its small changes reversed with order in the build comparison. The evidence supports retaining the original Target 4 decision and leaves the cause of the historical slowdown unresolved. [Pre-registered decision](PLAN.md) · [Original crossover](../zk60_astra_d101_target4_candidate_20261203/README.md) · [Original timing attribution](../zk60_astra_d100_refresh_20261203/README.md)

## The two controls

Each row shows the increase in milliseconds in forward and reversed order. Spread is the larger absolute difference between the two medians for either setting. Each arm used one warm and three measured requests in a fresh trained J process with eight prover threads and one first-fold slot. A separate four-thread CPU checker accepted each published 28-frame receipt at the 97-bit floor. Each arm also ran two original release prove/check controls on the same fixture. The client and independent diagnostic checker had identical executable digests across both series. [Sources, binaries, exclusions and build guards](SOURCE.json)

| Metric, ms per request | Cache enabled minus disabled | Spread | Candidate disabled minus parent | Spread |
| --- | ---: | ---: | ---: | ---: |
| Before first wide-commit submission | −12.30 / −1.03 | 7.31 | +50.13 / −11.09 | 81.22 |
| Whole A/H commitment | −8.55 / +11.94 | 12.00 | +53.88 / −30.22 | 106.47 |
| Salt generation, wall | −10.89 / −2.26 | 7.45 | +53.92 / −10.45 | 76.89 |
| Salt generation, caller CPU | −10.88 / −2.30 | 7.46 | +53.93 / −10.45 | 76.89 |
| Source packing | +0.06 / +0.48 | 2.91 | −4.61 / −1.44 | 5.94 |
| Zeroing encoded output | −0.05 / −0.28 | 0.25 | +0.29 / +0.05 | 0.38 |
| First raw upload | −0.21 / −0.01 | 0.20 | −0.12 / +2.56 | 2.27 |
| Device execution inside A/H commitment | +2.57 / +23.86 | 14.31 | +2.50 / −17.30 | 16.15 |

In the first matched-build arm pair, the salt change was +53.92 ms wall and +53.87 ms process user time. The reverse pair gave −10.45 ms wall and −10.38 ms process user time. In both pairs the salt bucket recorded 4,096 minor and zero major faults in each arm. Output zeroing also showed zero paired change in minor or major faults. Salt voluntary-switch deltas were zero in every pair. The matched-build involuntary-switch changes were +1/0. No measured host subphase increased beyond spread in both orders of the build comparison. The warmup's first A/H pair, completed before any fold in that process, changed −3.79/−1.07 ms against 6.32 ms spread. The historical change remains unattributed across page faults, scheduling and binary layout. [Matched-build stage and counter comparisons](BUILD.json) · [Same-binary stage and counter comparisons](CACHE.json)

## Cache activation and whole-proof clocks

The enabled candidate recorded exactly 26 cached sessions, 182 completed cached rounds, 3,762,304 dispatched cached tile-rounds and 93,184 table entries per warm or measured request. All four counts were zero in each disabled setting. Every observed proof recorded 208 first-fold device commands and 156 A/H wide-commit device commands. The earlier fixed-coin observer independently checked actual cache reads in the shader. [Warm and steady readback in the same binary](CACHE_ARMS.json) · [Parent and disabled-candidate readback](BUILD_ARMS.json) · [Actual shader activation check](../zk60_astra_d101_target4_candidate_20261203/ACTIVATION.json)

In the observed same-binary comparison, enabling the cache reduced whole-proof time by 172/154 ms against 46 ms spread. The original candidate release executable used as the ordinary control was identical in all four arms and always ran its original cache path. Even that control moved by −113/−42 ms between the two pairs. In the matched-build comparison the diagnostic whole-proof change was +64/−16 ms against 151 ms spread. The original release candidate compared to original release parent changed −127/−274 ms against 208 ms spread. These ordinary and observed clocks have different interventions. A new production performance decision would require its own registered release and stream comparisons. [Same-binary clocks](CACHE.json) · [Matched-build clocks](BUILD.json)

Across the eight accepted arms, 48 receipts verified and all 1,238 contention samples passed. Peak tracked RSS was 19.14 GiB and peak sampled GPU memory was 6.14 GiB. Two first attempts produced verified results and required same-order repetitions because one sample exceeded the 320% outside-CPU limit in each. Reverse cache-on reached 415.4% and the last parent reached 333.6%. The coordinator disclosed two unit-test processes before the first window. Process checks preceded native admission, and the first actual timing started at 15:24:55 UTC. The second window began under the ten-minute notice rule at 16:11:22 UTC. [Guards and exclusion timestamps](SOURCE.json) · [Reproduction](reproduce/RUNBOOK.md)
