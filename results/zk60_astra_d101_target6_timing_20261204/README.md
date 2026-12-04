# Target 6 decision on trained J

**The serial salt-fill change missed its keep threshold.** The forward order saved 0.599 s in A/H salt allocation and draw. The registered minimum was 1.000 s in each order. Claude requested the reverse comparison for the record and released the remaining J31, W16R2 and two-lane stream series to the Lean team. Those three profiles have no Target 6 timing observations. [Registered criteria](../../docs/zkmatrix-poc/ZK60_D101_TARGET6_PLAN.md)

| Clock or resource | Forward parent | Forward candidate | Saved | Reverse candidate | Reverse parent | Saved | Within-side spread | Both orders |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Aggregate salt wall time (s) | 3.339 | 2.740 | +0.599 | 2.744 | 3.363 | +0.619 | 0.024 | Miss |
| Whole proof (s) | 16.340 | 15.632 | +0.708 | 15.586 | 16.319 | +0.733 | 0.046 | Pass |
| Independent check (s) | 6.972 | 6.988 | -0.016 | 7.012 | 7.005 | -0.007 | 0.034 | Pass |
| Peak RSS (GiB) | 19.270 | 19.120 | +0.150 | 19.180 | 19.150 | -0.030 | 0.120 | Pass |
| Peak GPU memory (GiB) | 5.623 | 5.626 | -0.003 | 6.111 | 5.625 | -0.486 | 0.486 | Miss |

Savings equal parent minus candidate. Whole-proof time also required a gain of at least 0.500 s in each order. Each required gain had to exceed the larger within-side spread. Checker time and memory had to stay within their respective spreads. [All clocks and decision rules](COMPARISON.json)

Each window ran one ordinary warmup plus one measured proof and check, then one diagnostic warmup plus nine measured proofs and checks. The salt clock sums 52 allocation-and-draw intervals for 3.25 GiB per request. Counting overlapping intervals once gave savings of +0.599 s forward and +0.619 s reverse. Median caller-thread CPU savings were +0.599 s forward and +0.619 s reverse. The trace also records process CPU across the caller intervals. [Per-request observations](COMPARISON.json)

Four quiet windows verified 48 distinct receipts and 1,344 frames. The minimum reported floor was 97 bits. The runner read back each frame, synced its size and SHA-256 to the inventory, and then released the payload. [Window audit](AUDIT.json) · [Frame inventories](receipts/)

Outside host activity excluded 1 additional timing attempt. The audit lists the affected guards and the separate inventories for their 12 independently checked receipts. Only quiet windows contributed to the decision. [Excluded inventories](receipts/excluded/)

The reverse-order GPU peak also missed its relative limit. It rose 498.000 MiB against a within-side spread of 497.484 MiB, an excess of 0.516 MiB. All four windows stayed under the absolute 32 GiB GPU cap. [Unrounded capacity observations](COMPARISON.json)

The measured revisions were first parent `562f38edf` and candidate `740bca7b5`. [Source and executable hashes](SOURCE.json) · [Source review](../zk60_astra_d101_target6_source_review_20261204/README.md) · [Correctness controls](../zk60_astra_d101_target6_controls_20261204/README.md) · [Reproduction](reproduce/RUNBOOK.md)
