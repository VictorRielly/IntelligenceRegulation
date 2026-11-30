# Shieldstral 3B candidate integration results

Completed 2026-11-30T00:39:32Z on the Apple M3 Ultra. Exact commit `806a0d64124d854cf018e0e58009fd701baf4ec3`.

**All eight suites, six archive replays and the full trained parity and GPU failure checks passed.** The eight suites contained 1,352 passes, zero failures and 162 ignored cases. The separately compiled CPU guest accepted a fresh 46,161,056-byte proof from the Metal-enabled prover. Native proving took 74.794 s and CPU verification took 11.773 s. [Suite counts](D84_BATCH2_NATIVE_SUITES.json) · [Trained proof measurements](D84_BATCH2_TRAINED_RESULT.json)

## Reproducibility and failure handling

Each completed deterministic run reproduced every trained block frame's length and SHA-256, the transcript state and its cumulative draw count against the tagged single-worker run. The 26 block frames totaled 42,398,544 bytes, with 34,237 cumulative transcript draws at the last block. The test harness deliberately stopped before publication after recording all 26 block frames. The separate ordinary publisher used fresh randomness and exercised a required-device failure after the first source upload. [All 26 reference records, controls and guard IDs](D84_BATCH2_INTEGRATION_GATE.json)

| Candidate configuration | Result | Injected upload failures reached | Published files |
| --- | --- | ---: | ---: |
| cpu-1 | 26/26 matched | 0 | 0 |
| cpu-3 | 26/26 matched | 0 | 0 |
| cpu-8 | 26/26 matched | 0 | 0 |
| metal-8 | 26/26 matched | 0 | 0 |
| metal-8-optional-decline | 26/26 matched | 26 | 0 |
| metal-required-decline | Required GPU refusal before first block publication | 1 | 0 |

The clean Metal run recorded 364 resident hits and 0 host declines. With optional GPU failure, the counts were 0 and 208, respectively. The required-device publisher removed its incomplete receipt and owner output. [Control implementation](batch2_trained_controls.py) · [Collected evidence](D84_BATCH2_INTEGRATION_GATE.json)

## Archived receipts

Both rebuilt executables accepted all 28 frames of each frozen receipt. GPU execution was disabled in both replays. [Binary pins, log digests and native verification timings](D84_BATCH2_ARCHIVE_REPLAYS.json)

| Rebuilt executable | Installed W16R2 | Compact /1 | Tagged /2 |
| --- | --- | ---: | ---: |
| Metal-enabled | Accepted | 12.872 s | 11.525 s |
| CPU-only | Accepted | 12.170 s | 12.497 s |

This qualification covers the three-change development candidate on the 3B model. The separately timed stream and inference measurements determine sustained throughput and the raw-inference-to-proof overhead factor. [Baseline, historical tests, model quality and memory comparison](TEST_REPORT_BATCH2.md)
