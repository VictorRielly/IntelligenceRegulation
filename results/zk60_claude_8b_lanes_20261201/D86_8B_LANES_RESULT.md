# D86 8B prover lanes, outside the frozen protocol: 2, 3 and 4 lanes

Label on every number below: **outside the frozen protocol: N lanes**. Benchmark-only, verifier not reviewed. Antigravity's v2 overlay (Route 1 + Route 2B), rebuilt from its published patch; the trained Llama 3 8B T128 stream (6 warm + 48 timed requests, 54 receipts, each checked by the CPU guest and compared with BF16's next token). Only the lane count changed (`--lanes` and the schedule pin); see the `.diff` files in this folder. The two-lane row is Antigravity's published run, not a new run.

| Lanes | Steady proof pos/s | Raw pos/s | Steady factor | Cold pos/s (factor) | Through all checks pos/s (factor) | GPU busy / CPU busy (steady) | Peak RSS GiB / GPU MiB | Median latency, in service / from wave (s) | Receipts accepted / next token = BF16 |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 35.70 | 1611.55 | 45.15x | 33.84 (33.72x) | 21.07 (54.15x) | 90.6% / 48.7% | 36.38 / 24729 | 7.56 / 89.7 | 54/54, 54/54 |
| 3 | 37.79 | 1610.99 | 42.63x | 35.54 (32.17x) | 22.00 (51.97x) | 92.9% / 52.3% | 43.75 / 24698 | 10.58 / 85.5 | 54/54, 54/54 |
| 4 | 37.65 | 1610.70 | 42.78x | 35.64 (32.08x) | 21.79 (52.47x) | 93.2% / 52.1% | 53.42 / 24934 | 13.44 / 85.6 | 54/54, 54/54 |

Per-request stage means over the 48 timed requests (seconds):

| Lanes | seal | bounds | stage IN | 32 forks | join | stage OUT | disk write | mean completion gap | pure cadence pos/s | forks-only pos/s |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 3.035 | 0.375 | 0.334 | 3.299 | 0.061 | 0.172 | 0.260 | 3.530 | 36.26 | 38.80 |
| 3 | 3.144 | 0.497 | 0.419 | 3.326 | 0.173 | 0.246 | 0.262 | 3.321 | 38.54 | 38.48 |
| 4 | 3.128 | 0.539 | 0.404 | 3.340 | 0.168 | 0.206 | 0.249 | 3.334 | 38.39 | 38.33 |

Guard run ids (raw / prover / guest): 2 lanes: 314cfb192f81 / b3488bb7192d / 2e90d842ecc8; 3 lanes: 16d4729cc8c3 / 04754a393d2a / 33741f254541; 4 lanes: 0a82f8fe3d11 / b64817ccfcab / fb97a015f8c4.

## Reading

More lanes hid the seal, and the speed then stopped at the forks. Going from two to three lanes raised the steady proof rate from 35.70 to 37.79 positions/s (+5.9%), and the completion gap fell from 3.53 s to 3.32 s. At three lanes the gap is within 0.06 s of the 32-fork time alone (3.326 s, which is 38.48 positions/s), so the seal (3.14 s a request), bounds, stage IN, join and stage OUT are all overlapped with another request's forks; nothing is left to hide. The fork stage runs one request at a time on the GPU (GPU busy 92.9%, up from 90.6%), so it is now the limit. A fourth lane changed nothing (37.65 positions/s, within run-to-run noise of 37.79; gap 3.33 s, forks 3.34 s) and cost 10 GiB more memory and a longer in-service latency (13.4 s against 10.6 s at three lanes and 7.6 s at two). The factor against raw BF16 is 42.6x at three lanes and 42.8x at four, against 45.2x at two (the raw rate in each run differs by less than 0.1%); a lower factor here means a faster proof (1,611 / 37.79 is 42.6x). The ceiling with this overlay is about 38.5 positions/s (forks only), which is a 41.9x factor; going further needs faster forks, not more lanes. One run per lane count, so a difference under about 1 position/s is not resolved.
