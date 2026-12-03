# D101 Target 1b — W2 BAT claim weights

**Astra recommends keeping Target 1b.** On the public synthetic 32-block 8B-shaped J31 fixture, the change reduced first-W2 claim-weight time by 52.6% for proving and 54.1% for verification. Both run orders cleared the observed spread. On trained 3B J, the median compact opening fell by 24.8% for proving and 46.2% for verification.

The candidate is `3a36c9a3b`, based on `08b28a8df`. When both children of a clipped equality-tensor node are in the tile, it computes the right weight once and subtracts it from the parent weight to obtain the left weight. Both versions retain the same ordered output weights.

## J31 crossover

Each run used one Metal proving worker, the CPU verifier, one excluded warmup and one measured request. Each request produced 34 native frames, which were reread and verified. The four fresh processes ran in parent, candidate, candidate, parent order. The table reports mean wall seconds across the two runs per setting. The W2 test required improvement in both orders beyond the observed within-setting spread.

| J31 scope | Parent prove | Candidate prove | Reduction | Parent verify | Candidate verify | Reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First-W2 claim weights | 4.991 | 2.367 | 52.6% | 5.201 | 2.385 | 54.1% |
| Compact A/H opening including wire | 10.951 | 8.393 | 23.4% | 6.021 | 3.128 | 48.1% |
| Native prove / verify call | 24.470 | 21.731 | 11.2% | 7.463 | 4.485 | 39.9% |

First-W2 proving reductions were 52.4% and 52.8%. Verification reductions were 54.2% and 54.1%. The largest within-setting spreads were 0.8% and 0.5%, respectively. The direct timer covers 32 first-W2 claim scopes per side. Another timer counts the 64 later scopes separately. The native proof call ends before publishing frames, and the verification call starts after reread.

## Trained 3B J

Each setting used the same pinned classifier input and recorded activation planes. Each run used an excluded warmup and three measured requests in the instrumented build, alongside a reference run. The table reports the median of the three instrumented measurements. The parent ran first.

| Trained J scope | Parent prove | Candidate prove | Reduction | Parent verify | Candidate verify | Reduction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Compact A/H (s) | 8.531 | 6.418 | 24.8% | 9.500 | 5.113 | 46.2% |
| Compact A/H (core-s) | 45.816 | 29.327 | 36.0% | 37.347 | 20.032 | 46.4% |
| Whole request (s) | 19.971 | 17.823 | 10.8% | 14.732 | 10.300 | 30.1% |
| Whole request (core-s) | 73.020 | 56.518 | 22.6% | 55.838 | 38.379 | 31.3% |

## Correctness and scope

The five fixed-coin profiles matched the parent on all 146 ordered frame lengths and digests. All intact receipts verified. The 15 damaged receipts had identical damaged-frame digests and exact verifier errors. The first execution exceeded the outside-CPU limit during Spotlight indexing. The complete fresh retry passed under guard `b65bc958f198` with 208 clean samples. The parent control sources were independently restaged and matched the published Target 1 control inventories. [Parity record](PARITY.json)

Claude’s merged-tree suite passed 1,088 tests. Sol’s standalone equality comparison passed 15 test/worker combinations at one, three and eight workers. Astra measured the synthetic J31 and trained 3B J workloads on the shared Metal host. Trained 8B inference, stream throughput and other GPU hardware are outside this measurement.

[J31 comparisons](J31.json) · [Trained J comparisons](TRAINED_J.json) · [Source identities](SOURCES.json) · [Reproduction](reproduce/RUNBOOK.md)
