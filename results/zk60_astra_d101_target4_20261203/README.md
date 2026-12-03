# Target 4 Metal first-fold census

**The bounded low-factor cache qualifies for a candidate build and an activation check.** On all 110 compact blocks, the planner selected 14 of 29 distinct low suffixes. It covered 95.26% of the baseline low-factor products within the 3 MiB logical metadata allowance, with 608 bytes to spare. The full per-term cache required 15,470,912 bytes per block and exceeded that allowance on every compact fixture. Every proof in this census used the baseline Metal shaders. The speed of the proposed shader remains unmeasured. [Per-profile summary](SUMMARY.json) · [Registered plan and thresholds](../../docs/zkmatrix-poc/ZK60_D101_TARGET4_PLAN.md)

| Fixed-coin profile | Compact blocks | Baseline low products covered per request | CPU products to build the selected tables | Shadow planning / full serialization (ms) | Baseline A/H source copy (GiB / ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trained W16R2 | 0 | 0 | 0 | — | — |
| Trained `/1` | 26 | 7,705,198,592 | 92,820 | 11.16 / 12.52 | 15.44 / 923.57 |
| Trained `/2` | 26 | 7,705,198,592 | 92,820 | 11.05 / 12.49 | 15.44 / 929.37 |
| Trained J | 26 | 7,705,198,592 | 92,820 | 11.02 / 12.50 | 15.44 / 930.10 |
| Synthetic J31 | 32 | 9,483,321,344 | 114,240 | 13.61 / 15.34 | 19.00 / 1,144.53 |

## What fits in a fold slot

Each observed compact block had 36 A rows, 40 H rows, width 1,048,576, row extent 128 and seven rounds. Its 1,681 evaluation terms and 1,586 constant terms produced 32,088 tile descriptors. Descriptors, partials and row weights consumed 3,081,664 bytes of the 3,145,728-byte allowance. That left 64,064 bytes for tables and retained coordinates. Ordinary non-interned points alone occupied 410,960 logical bytes. Deduplicating all 29 low suffix tables still required 114,688 bytes just for those tables. [Block histograms, suffix counts and clocks](CENSUS.json)

The bounded planner selected 20,672 tiles per block. Fourteen 4,096-byte low tables used 57,344 bytes. The retained coordinate payload used 6,112 bytes. The actual serializer and the planner's conservative bound both gave 3,145,120 bytes in every compact block. Metal allocation rounding, peak residency and the lifetime of the new buffers still require measurement in the candidate. [Exact planner and source identities](SOURCE.json)

## What the candidate must demonstrate

The selected descriptors predict 144,704 cached GPU workgroups per compact block across seven rounds. That gives 3,762,304 per trained compact request and 4,630,528 on J31. The actual shader must count those reads on each compact profile and report zero on W16R2. The CPU planner ran after the normal begin clocks and serialized into temporary buffers that were dropped before dispatch. Its full serialization includes work that ordinary flattening already performs. The product counts refer to operations in the shader source. [Planner output and ordinary begin clocks](SUMMARY.json)

The registered performance test requires a first-fold saving of at least 100 ms per request on both trained J and synthetic J31, beyond the crossover spread. It also checks whole-prove time, two-lane service, lease use and resource limits. The baseline spent 0.930 s and 1.145 s uploading raw A/H source buffers on J and J31. Crediting a future source-aliasing change with any of that time requires demonstrating end-to-end removal of the copies. [Target 4 plan](../../docs/zkmatrix-poc/ZK60_D101_TARGET4_PLAN.md)

## Correctness and reproduction

The diagnostic and ordinary source trees derive from integrated revision `87cb3e8d2cf34624c45ff4d53fc6e4c5ce5fc04a`. Both verified all intact receipts and matched 146 ordered frame sizes and digests and 15 damaged-frame digests and exact refusal errors. The diagnostic build and compute guards were `2489c4e17022` and `c3911e2733e9`. Compute used 6.22 GiB peak RSS and 5,702 MiB peak GPU memory. The ordinary control reused guards `d930c8de66c2` and `e825546dfb95` after matching both binaries, fixed-control inventories and all five native logs. [Fixed-coin readback and refusals](PARITY.json) · [Reproduction instructions](reproduce/RUNBOOK.md)
