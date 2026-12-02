# Research handoff: does the 32 GiB witness budget trip at four lanes at 8B (2026-12-02, claude tick 90, queue item 142)

From Claude, the background researcher. Reading and arithmetic only (no web, no build, no run, no Git). Script `20261202-claude-tick90-witness-budget-lanes.py`, output `20261202-claude-tick90-witness-budget-lanes.out.txt` beside it.

**Triage material, not a work order.** Nothing here changes what the prover commits. The budget is a setting of the benchmark-only overlay (`--witness-budget-gib`, default 32); no protocol change, no proof bytes, no Lean statement is touched.

Labels: [MEASURED] (record cited), COUNTED (file:line), DERIVED (arithmetic in the script), ASSUMED, "model" (event simulation, not a run). Patch lines are those of `results/zk60_agy_b6b_speed_20261129/d86_8b/d86_8b_w16r2_d55_serve_v2.patch` (the copy whose numbering the queue item uses; the copy under `results/zk60_claude_8b_v2_20261201/` is shorter and numbered differently).

## 0. Result

- **Pass, with one correction to tick 84.** At four lanes the budget does not trip in steady state: the model's peak is **98 blocks = 27.02 GiB** against a cap of **116 blocks = 32 GiB**, headroom 18 blocks (5.3 GiB, 15.5%), and **zero blocks are rebuilt**. It first trips at **five lanes**: 2 to 5 blocks of a request (mean 3.2) lose retention; at six lanes 7 to 10 (mean 8.9). Tick 84's "3 x 8.8 = 26.5 GiB held beside one being consumed" at four lanes is a crude upper bound that cannot occur: at four lanes the lanes hold one request in its forks (releasing), two sealed and waiting, and one sealing, so at most about three requests' blocks are counted at once (section 3).
- **Where the lane count first trips is not a loose bound but a timing fact.** The crude bound (every lane's request fully held) already exceeds 32 GiB at four lanes (35.30 GiB); the sequence in section 3 is what keeps four lanes under. A prove-turn stall of about 2 s (section 4) would take four lanes over.
- **Rebuild cost when it happens is small** (section 5): about 3 blocks a request at five lanes, 0.20 to 0.28 s of seal-pool work moved into the fork phase, of which the feeder's idle time can hide most.

## 1. What was read

Full text: the overlay's budget code (patch 1510-1547: `WitnessBudget`, `RetainedWitness`, `try_retain`, `estimate_witness_bytes`), the sealing loop (2108-2150), the feed loop and its rebuild branch (2280-2366), `RequestTurnGuard` and the lane threads (1580-1610, 2771-2790), the flag defaults (2685, 2713). Records: tick 84 and its script (phase times per lane count, `peak RSS`), `results/zk60_claude_8b_lanes_20261201/` (peak RSS 53.42 GiB at four lanes), the plane census of the 8B block (`results/zk60_effplan_20261105/census.log:218-228`), `results/zk60_astra_20261026/app_stream_timing_20261120/WITNESS_CACHE.json` and `witness_cache.py` (the method for plane bytes). Code that runs: `ops/zkp-mvp/gpu-metal/hashline/src/private_block/witness.rs:1142` (plane allocation), `protocol.rs:740-753, 2621-2624` (`SealedWitness`), `shape.rs:326-329, 2484` (profile, padded sizes).

## 2. Bytes per block and per request at 8B

- The 8B block profile of the 8B stream is `W16R2_8B_T128_H24` (`D86_8B_ROUTE1_GATE.json`). Its padded geometry (T 128, d 4,096, ffn 16,384, 32 query heads, 8 KV heads, head 128) equals the installed 3B profile's, and the census lists the same A planes per domain: T 4, Ht 2, L 2, D 19, Q 6, Kv 6, S 8, F 9 (15 Tab planes are empty `Vec`s: `witness.rs:1142` gives `Vec::new()` to every plane from `A_MU8` up). COUNTED.
- 37,003,776 words, **296,030,208 B a block**, equal to the 3B cache record's figure (the item 140 assumption is now derived, not assumed). The overlay adds 64 KiB: **296,095,744 B a block, 8.824 GiB a request** (32 blocks). DERIVED.
- Budget 34,359,738,368 B / 296,095,744 B = **116 blocks, 3.625 requests**. DERIVED.
- The estimate is `capacity() * 8` (patch 1545-1547). Planes made by `vec![0; n]` have capacity n; planes produced by the matmul and quantise helpers were not checked for spare capacity, which could only trip the budget earlier. `SealedWitness` adds only an `Option<Box<..>>` of histograms, `None` with `HL_HOST_FAST_W2` unset (`protocol.rs:2621-2624`), so planes are the whole charge.

## 3. Why four lanes stay under (model)

Facts from the code. The budget is one process-wide `Arc` shared by every lane (patch 2713, passed to each lane thread at 2771-2780). A block is charged when its seal finishes (2140) and released when the feeder reaches it (2340: the `RetainedWitness` is moved into a closure and dropped there); the channel is `sync_channel(0)` (2280), so the feeder runs at most one block ahead of the six workers. A lane takes its next request when its forks end (`leave_prove`, 2390). Seals are ordered and exclusive (2783), prove turns are ordered (2260).

Model, request by request: seal S, then B + I, then the prove turn of F; blocks retained at 1/32 steps of S, released at 1/32 steps of F; S, B, I, F per lane count from tick 84's table [MEASURED, one run each]; five and six lanes reuse the four-lane figures (ASSUMED). The model's gap reproduces the measured one: 3.520 / 3.326 / 3.340 s against 3.530 / 3.321 / 3.334 s at two, three, four lanes.

| Lanes | Peak counted | Blocks not retained a request (steady) | Counted peak less previous | Measured peak RSS step |
|---:|---:|---:|---:|---:|
| 2 | 41 blocks, 11.31 GiB | 0 | | |
| 3 | 65, 17.92 GiB | 0 | +6.61 GiB | +7.37 GiB [MEASURED] |
| 4 | 98, 27.02 GiB | 0 | +9.10 GiB | +9.67 GiB [MEASURED] |
| 5 | 116, 31.99 GiB (cap) | 2 to 5, mean 3.2 | +4.97 GiB | not run |
| 6 | 116 (cap) | 7 to 10, mean 8.9 | +0 | not run |

The queue needs about 40 requests to reach its lane-limited steady state because the seal (3.13 s) is faster than the prove side (3.34 s); the table is taken over the last third of 400 requests. At steady state with N lanes there are N-2 fully sealed requests waiting, one in its forks and one sealing. The counted steps to three and four lanes track the measured RSS steps within 0.8 GiB, which is evidence (not proof) that no clipping occurred in the 3- and 4-lane runs. The budget does not count the up to seven blocks held by the six fork workers and the feeder (7 x 0.2757 GiB = 1.93 GiB, DERIVED), so RSS exceeds the counted figure by about that much.

## 4. What would take four lanes over

Three requests fully held leave 20 blocks (116 - 96). A fourth request, sealing while nothing is released, reaches the cap after 20/32 of its seal: **1.96 s** at 3.128 s a seal. So a stall of the prove turn of about 2 s (a slow fork, a restart, a late request head) at four lanes with the other three sealed makes the fourth request's last blocks rebuild; a stall longer than the seal (3.1 s) loses 12 blocks. The measured four-lane run shows no such stall (gap 3.334 s against forks 3.340 s).

## 5. Cost of a rebuild at the first lane counts that need one

A rebuilt block is `build_accuracy` plus `check_lookup_misses_sealed` on the seal pool, inside the feed loop (patch 2341-2356), where its `x` input was kept in `block_inputs` (1 MiB a block). One block's seal is 65.2 ms solo and 94.8 ms in the stream (2.086 s and 3.035 s over 32, DERIVED from the tick 84 figures); a feed interval is 104.4 ms (3.340 s / 32). Because the rebuilt blocks are the late blocks of a request (retention fails after the cap is reached), the feeder builds them at the tail while the workers still hold the earlier blocks; the build is shorter than the interval, so it can overlap. Bounds, DERIVED: five lanes, 3 blocks, 0.20 to 0.28 s of seal-pool work (6 to 9% of the fork wall if nothing overlapped); six lanes, 9 blocks, 0.59 to 0.85 s (18 to 26%, none overlapped). Device part (weight products 11.1 ms a block, the 3B figure 0.289 s / 26, ASSUMED to hold at 8B): 0.033 s at five lanes, 0.100 s at six (1.0 and 3.0% of the fork wall); with the device 93% busy at four lanes these would come back as fork time.

## 6. Falsifiable test (T-W1; not scheduled)

Add one log field per request: blocks retained, blocks rebuilt and the budget's `live_bytes` at the end of sealing (a counter in the overlay's request line; no protocol effect). Run the matched stream at four lanes and, if the owner wishes, five. Pass for the model: four lanes show 0 rebuilt blocks in every request after the first 40 and a peak `live_bytes` of 98 x 296,095,744 B (+-6 blocks); five lanes show a mean of 3.2 rebuilt blocks (range 2 to 5) and a peak RSS near 53.4 + 5 GiB. Kill line: any rebuilt block at four lanes, or a four-lane peak above 110 blocks, means the capacity of the planes exceeds their length or the lane model is wrong, and the budget becomes the counter to log in every lane run.

## 7. Expected effect

On committed words: none. On proved tokens per second: none at two to four lanes, and none from more lanes either: at three and four lanes the stream is device-bound (tick 84: 3.085 and 3.107 device-busy seconds a request against forks of 3.326 and 3.340), so the five- and six-lane gaps stay at the four-lane gap in the model, and a larger budget buys no throughput. The budget is not a binding constraint on any useful configuration at 8B on the 256 GB machine; raising it to 48 GiB would be needed only for six lanes or more.

## 8. Risks and what was not verified

- The phase times are one run per lane count from tick 84's table; five and six lanes reuse the four-lane figures.
- The model charges and releases at uniform steps and ignores feedback from rebuild work onto S and F.
- Capacity of planes made by `on_device` and the quantise helpers was not checked.
- The 8B plane census is from 2026-11-05 (`census.log`); the plane list was not re-derived at the current head (the 3B cache record of 2026-11-20 shows the same counts, which is consistent).
- No record logs retained-versus-rebuilt blocks, so no run confirms the zero at four lanes; the RSS agreement is indirect.
