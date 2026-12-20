# Endpoint geometry in the installed J v2 block

`installed_endpoint_geometry` compares the complete result of `jBlockVerifyG` after profile admission on a decoded block frame. It covers refusal and the exact ordered census records and transcript on acceptance. The projection can supply any endpoint log, inverse rate, row count, and terminal mask rows. The proof uses the installed definition constructor to show that each endpoint table routes to its designated site, and that the ordinary row-width-dependent claim is replaced at that slot. The compact A/H tower configuration is held by the block verifier independently of the endpoint geometry.

The following values are constant across all 26 calibration rows. The legacy-native column provides a direct check against the compact-native result. The Lean row count is the documented placeholder in `covRowsW16`. The Lean block parameters store the log width. The rate and row count enter this comparison through the endpoint profile and its derived mask rows.

| Parameter | Installed Lean | Compact native | Legacy native | Where the value is read |
| --- | ---: | ---: | ---: | --- |
| Endpoint log width | 14 | 12 | 14 | Ordinary endpoint claim parts, endpoint PCS setup and NTT admission |
| Endpoint inverse rate | 2 in the legacy profile | 8 | 2 | Endpoint PCS setup and NTT admission |
| Endpoint rows | 38 placeholder | 133 | 37 | Layout admission, the default mask-row placement and standalone endpoint opening |
| Default endpoint terminal mask row | Definition parameter `ioIn` or `ioOut` | 128 | 32 | Ordinary endpoint claim parts, with the run able to supply its own site rows |
| Endpoint encoding log | 15 in the legacy profile | 15 | 15 | NTT admission |
| Compact A/H transform table log | 21 | 21 | 15 for the legacy native table | The A/H tower |

A/H row counts 2,504 and 2,606, core log width 14, core inverse rate 2, and 280 opened columns agree between the native profiles. The A/H mask bases are 2,280 and 2,516, and the mask has 50 rows in both profiles. [Native profile constructor](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/shape.rs#L738) · [Native profile assertions](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/block_compact.rs#L303) · [Lean parameters](../../formal/ZK60Formal/BlockW16U1Cover.lean#L74) · [Installed tower parameters](../../formal/ZK60Formal/Lib/SegmentRun/JPrivacy/QLTopB.lean#L170)

The endpoint depth calculation uses the sum of the log width and the log of the inverse rate, giving 15 for both native profiles. Layout admission reads the row count and derives the ordinary endpoint mask row. After admission, the slot definitions carry the selected endpoint descriptors to `recordOf`, which consumes their slice, point, effective coefficients and value. The installed block's remaining tests read the two ordinary A/H claim lists and the mask functionals. The separate endpoint and joint-opening verifiers retain their own geometry checks. [Native PCS and NTT parameters](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/protocol.rs#L60) · [Native layout admission](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/layout.rs#L1367) · [Installed routed slot](../../formal/ZK60Formal/JBlockVerify.lean#L195) · [Block verifier](../../formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SBVer.lean#L194)

## Replay

Run `bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME`. The replay adds [the measurement test](rust/profile_geometry.rs) to the pinned native test module in a scratch checkout, builds both registered profiles for each calibration, checks NTT admission, and compares the 52-row output hash. It also checks the three Lean theorem axiom reports.
