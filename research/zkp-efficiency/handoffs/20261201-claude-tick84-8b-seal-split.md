# Research handoff: where the 8B seal's 3 s a request go, and what would shorten it (2026-12-01, claude tick 84, queue item 140)

From Claude, the background researcher. Reading and arithmetic only (no web, no build, no run, no Git). Script `20261201-claude-tick84-8b-seal-split.py`, output `...seal-split.out.txt` beside it.

**Triage material, not a work order.** Nothing here changes what the prover commits. Any seal change that moves refusal order, hand-over order or what a sealed witness carries needs the owner's ruling and a re-run of the A33 byte gates; the lane count is a schedule setting of a benchmark-only overlay.

Labels: [MEASURED] (record cited), COUNTED (file:line), DERIVED (arithmetic in the script), ASSUMED, "priced, not measured".

## 0. Result

- **Verdict: partial pass, with a stated hole.** The seal's block loop splits by measured shares from an older solo profile (Batch 8); 0.38 s of the 2.09 s solo seal (18%) is not attributable to any record, because the overlay logs one window for the whole seal (`seal_win`, patch `d55_serve.rs`, `prove_front_half`). The counters a measured run needs are in section 6.
- **At two lanes the seal needs 0.463 s less (15.3% of S) to reach the fork floor of 3.299 s**; each second off S is half a second off the gap. Priced steady ceiling at two lanes: 38.20 positions/s (45.15x to 42.19x), against 37.79 measured at three lanes. No lever below finds that much with support.
- **New ceiling: at three and four lanes the stream is device-bound.** Device-busy seconds per request (gap x GPU busy) are 3.085 (three lanes) and 3.107 (four) against fork wall 3.326 and 3.340. [DERIVED]

## 1. What was read

Full text: the v2 stage 3 record, the lanes record, the sealing part of the overlay `d55_serve.rs` (inside `d86_8b_w16r2_d55_serve_v2.patch`; seal at patch lines 2108-2182, feed loop 2339-2366), gate (d) in `D86_8B_STAGE2_V2_QUALIFICATION.json`, Batch 8 (`results/zk60_claude_batch8_sealing_split_20261117/REPORT.md`), A33 (`results/zk60_a33_seal_dedup_20261117/README.md`), the 3B phase split (`d80_3b_gpu_phase_split/measured/`). Code that runs: `ops/zkp-mvp/gpu-metal/hashline/src/private_block/protocol.rs:714-790, 3243, 3305-3307`, `witness.rs:750-830`, `zk.rs:302-322`.

## 2. What the seal is in the overlay

Per request, on the lane thread and the 8-thread `seal_pool`, inside the exclusive `seal_turn`: `honest_inputs` and the stage-IN miss scan; then 32 sequential iterations of `build_accuracy` then `check_lookup_misses_sealed(..., true)` (block k+1 needs block k's output plane, so the loop is a chain); then `out_values` (final norm and the 128,256-row head product on the host), `witness_from_values`, `byte_misses`, `seal_endpoints` (two endpoint commitments with an NTT) and the statement. The sealed witness is kept if the 32 GiB budget allows (`--witness-budget-gib 32`), else rebuilt inside the fork phase on the same pool (patch 2339-2352).

Two facts that differ from Batch 8's tree:
1. `public_checked = true` in the overlay and `build_accuracy` is called without `check_accuracy_for_shape` (patch 2127, 2138), so both the repeated public check (A33, 0.275 s measured) and the build's weight scan (0.128 s) are absent. COUNTED.
2. The scan runs on the 8-thread `seal_pool` (`install`), where Batch 8's CS-3 ran on the lane thread with the global pool.

## 3. The split

Solo, [MEASURED] 2.085644 s (gate (d), one trained request, nothing else running); in the stream 3.034778 s, a stretch of x1.455. [DERIVED]

| Part (Batch 8, synthetic 32-layer W16R2 8B T128 H24 stack, solo, sampler shares at 2.183 s) | s | In the overlay |
|---|---:|---|
| repeated public check in CS-3 | 0.349 | gone |
| weight scan inside the build | 0.128 | gone |
| CS-3 histograms (`w16_histograms_cols` 0.250, looked/exp/act 0.128) | 0.378 | stays |
| `assign_with` (limb planes, scatters) | 0.302 | stays |
| pad, `true_words`, norm_a, zero | 0.054 | stays |
| middle of block (scores, softmax, PV, requantisation, norm_m) | 0.531 | stays |
| waiting for the device (`wait_done`) | 0.440 | stays |
| **Block loop that remains** | **1.706** | |
| **Unattributed residual to the measured 2.086** | **0.380 (18%)** | token-side seal, trained against synthetic, 8 against 32 threads |

Antigravity's cross-review moved the middle and wait groups to 19.8% and 24.3% of the pass; the total is unchanged. The residual is NOT separated by any record. Scaled by the stretch (ASSUMED uniform), the stream's 3.035 s is about 2.48 s block loop and 0.55 s residual. Pool use in Batch 8: 2.9 of 8 workers running on average; 84% asleep. [MEASURED, synthetic, solo, sampled]

## 4. Three levers, priced for the frozen two-lane setting (priced, not measured)

Model: gap(d) = max(3.299, 3.530 - d/2); steady = 35.70 x 3.530 / gap. [DERIVED, script]

| d off S (s) | gap (s) | steady (pos/s) | gain |
|---:|---:|---:|---:|
| 0.10 | 3.480 | 36.21 | +1.4% |
| 0.20 | 3.430 | 36.74 | +2.9% |
| 0.30 | 3.380 | 37.28 | +4.4% |
| 0.463 | 3.299 | 38.20 (floor) | +7.0% |

1. **More seal threads or the GPU: upper bound d = 0.50 s, expected near 0.** The parallel content is 0.680 s solo (histograms 0.378, `assign_with` 0.302); halving it at best is 0.34 s solo, 0.50 s in the stream. But only 2.9 of 8 workers are busy, so doubling threads does not halve it, and the chain (0.99 s solo: middle, norm, device wait) cannot be threaded. Moving histograms to the device adds GPU work to a device that is 90.6% busy, so each ms there can return as fork time.
2. **A seal that starts earlier (more than two requests in flight): measured, not priced.** It is the third lane: 37.79 positions/s (+5.9%), seal hidden, memory +7.37 GiB peak RSS (36.38 to 43.75; the fourth lane +9.67). [MEASURED] Planes are about 8.8 GiB a request if the 8B block holds the 3B block's 296 MB of planes (ASSUMED from `WITNESS_CACHE.json`: 296,030,208 B a block x 32); a fourth lane then approaches the 32 GiB retention budget (3 x 8.8 = 26.5 GiB held beside one being consumed), where non-retained blocks are rebuilt inside the fork phase. Forks were 3.340 s at four lanes against 3.326 at three, no visible rebuild cost; not checked.
3. **A shorter witness pass: nothing left that is counted above 0.1 s.** The two items Batch 8 found are already removed. The block loop's remainder is a dependency chain plus device waits. Of the 0.38 s residual nothing is known.

So for two lanes the seal levers add up, with support, to under 0.1 s (+1.4%); the 7% is available only through the third lane or through shortening S+B+I together (B and I are 0.71 s, hidden outside the prove turn and counted in lane occupancy).

## 5. The new ceiling: the 32 block forks

Forks, trained 8B, one request solo, six workers [MEASURED, gate (d)]: wall 3.387 s; thread-seconds summed over workers 18.871: commit calls 3.385 (17.9%), sumcheck rounds 7.607 (40.3%), the rest, host work, 7.880 (41.8%; 1.31 s of wall at six workers). Worker utilisation 92.8%; 32 forks over six workers leave a last wave of 2 forks (their cores 0.37 s against 0.79 s for the first six). Thread-seconds include queueing behind other workers, so they are not device-seconds.

Device side [DERIVED]: GPU busy x gap = 3.198 s a request at two lanes, 3.085 at three, 3.107 at four. At three lanes the forks (3.326 s) are 93% device-busy; a gain needs fewer device seconds, not more overlap.

Which phases dominate at 8B: **no 8B GPU phase split exists in the retained records.** The 3B split is [MEASURED], 26 blocks, one resident request, solo: zero-check slots 14 to 18 48.3%, commit H 12.2%, commit A 11.6%, the seal's own weight products 11.1% (0.289 s), other prover slots 6.4%, gathers and open folds 6.2%, slot 19 3.7%. Its "8B proxy" column is the classifier's D65 screen, ASSUMED, not 8B.

Non-protocol lever above 2%: none supported by reading. The queue's own record is that ticks 46 to 48 closed the round kernels at 0.6 to 1.8%, while two items above 2% (3.4 to 3.9% and 3.0%) were found by benching in the speed lane; a bench, not a reading, decides. One reading-derived item sits on F: with `HL_HOST_FAST_W2` unset (the overlay's environment) the histograms the seal collects are dropped (`protocol.rs:3307`) and the fork recounts them; reuse is item 62's. Its size is unpriced; the host share of F bounds it at 1.31 s of wall, which is useless as a cap. The queue records the second host bundle as +0.9 and +1.5% at the app profile (NO TRANSFER); that it is this switch is not verified.

## 6. Counters a measured run would need

Clocks inside `prove_front_half` for: honest_inputs plus the stage-IN scan; per block the build, `assign_with`, scan and pack; `out_values` with the head product; `byte_misses`; `seal_endpoints`; plus seal-pool busy workers, the GPU trace of the 288 weight-product buffers (queue wait; Batch 7 gave +0.46 s beside a proof on the older stream) and retained-versus-rebuilt blocks per request at three and four lanes.

## 7. Risks and what was not verified

- Batch 8 is a synthetic stack (one block repeated), solo, sampled (+21 to +28% wall); the shares are not the trained stream's.
- Pricing assumes the gap changes by d/2 until the floor and that the forks do not stretch; the fork time rose 0.027 s from two to three lanes.
- One run per lane count; differences under 1 position/s are not resolved.
- 8B plane bytes per block assumed equal to the 3B block's.
- Not verified: whether any rebuild happens at four lanes; the threads of `out_values`.
