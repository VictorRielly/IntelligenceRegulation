# Research handoff: the last wave of 32 forks on six workers at 8B, and whether order or worker count changes it (2026-12-01, claude tick 86, queue item 141)

From Claude, the background researcher. Reading and arithmetic only (no web, no build, no run, no Git). Script `20261201-claude-tick86-8b-fork-tail.py`, output `...fork-tail.out.txt` beside it. Clock at writing 2026-12-01T12:15Z.

**Triage material, not a work order.** Nothing here changes what is committed or any proof byte. A change that moves when the next request's forks start is a schedule change in the benchmark-only overlay (`d55_serve.rs` inside `d86_8b_w16r2_d55_serve_v2.patch`); it needs the A33-style byte gate (gate (c), v1 against v2, 36 segments) re-run, and the owner's ruling before it goes near the installed app.

Labels: [MEASURED] (record cited), COUNTED (file:line), DERIVED (arithmetic in the script), ASSUMED, "priced, not measured".

## 0. Result

- **Verdict: partial pass.** The tail is counted from the 32 recorded core times by a replay of the feed loop; the replay reproduces the recorded wall to 0.020 s (3.367 against 3.387 s). The tail costs **0.197 s of wall against the steady rate (5.8% of the 3.387 s fork wall), 0.222 s (6.6%) counted as idle worker-time after the queue empties**. Both are over the 2% line. Priced, not measured.
- **The fail branch is half met:** the per-fork times carry queueing (the two last forks run faster because fewer forks share the device), so the tail cannot be separated from contention by reading. The trace that settles it is in section 6.
- **Order does not matter; worker count was never varied at 8B.** All 32 forks have one shape (ASSUMED equal), so the order changes nothing the schedule can use. Every 8B record uses six workers (`--fork-workers 6` in all five drivers; default `uint_flag(..., "--fork-workers", 6, 1, 32)`, patch 2683).
- **The cap is the device, not the idle workers:** at three lanes the device is busy 3.085 s of a 3.321 s gap, so the gap cannot fall by more than 0.236 s (7.1%) whatever the schedule does. The tail alone (0.197 s) and the start ramp (0.248 s) together exceed that headroom, so only part of 0.445 s is available.

## 1. What was read

Full text: gate (d) of `results/zk60_agy_b6b_speed_20261129/d86_8b/D86_8B_STAGE2_V2_QUALIFICATION.json` (32 core times, windows, Metal counters); the feed loop and worker loop of the overlay (patch lines 2262-2372); `fork_pool_threads` and `fork_pools` (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/run_fork.rs:1242-1301`); the lanes record (`results/zk60_claude_8b_lanes_20261201/D86_8B_LANES_RESULT.md`) and tick 84's script for the lane figures. Not read: raw device traces (none exist for the 8B forks).

## 2. How the forks are scheduled

COUNTED, patch 2279-2372: `fork_workers` threads (6) each pull from a rendezvous channel (`sync_channel(0)`); the lane thread feeds blocks k = 0..31 in ascending order, taking the retained sealed witness or rebuilding it on `seal_pool` inside the feed loop; each worker runs its fork inside its own 6-thread rayon pool (`fork_pools`, ceil(32 cores / 6) = 6, `run_fork.rs:1259-1260`). The exclusive prove turn is held from before the first fork to after the last has joined (`enter_prove` patch 2260, `leave_prove` 2390). So the next request's first fork cannot start while the last two of this request run.

## 3. The count

[MEASURED, gate (d), one trained request, nothing else running] wall 3.387436 s; core sum 18.871316 s over six workers; utilisation 92.8%; idle 1.453 worker-seconds (0.242 s of wall).

Waves of the recorded core times (forks 0-5, 6-11, ...): means 0.786, 0.618, 0.536, 0.556, 0.525 s, then **0.375 s for the last two**. [DERIVED] A first-free replay (workers pull, k ascending) gives worker finish times 2.996, 3.045, 3.048, 3.050, 3.365, 3.367 s: **four workers stop between 0.32 and 0.37 s before the end**; idle after the queue empties 1.332 worker-seconds = 0.222 s of wall = 6.6%. Replay wall 3.367 s against the record 3.387 s.

Against the steady rate [DERIVED]: forks 12-29 average 0.539 s core at six concurrent, 0.0898 s of wall a fork. Two forks at that rate would take 0.180 s of wall; they took 0.377 s. **Tail excess 0.197 s (5.8%).** The first six forks (all starting together) take 0.787 s against 0.539 for a steady wave: **start-ramp excess 0.248 s (7.3%)**. Together 0.445 s; the flat steady-rate model gives 2.874 s against 3.387 s (excess 0.513 s: tail 0.197 and ramp 0.248, the remaining 0.07 s being waves 2 and 4 running a little above the steady mean).

Reading: a fork's core time falls from 0.79 s (six start in lockstep and meet the same device phases together) through 0.54 s (desynchronised) to 0.37 s (two forks). At two concurrent the throughput is 2/0.377 = 5.3 fork-seconds per second against 6/0.539 = 11.1 at six: the machine has about half its steady fork capacity unused in the last 0.38 s. The two last forks also run at the core time nearest to a solo fork, 0.37 s, which is the only figure in the record near an unqueued fork.

## 4. Device share removed (priced, not measured)

[MEASURED, lanes record] device busy per request, gap x GPU busy: 3.198 s (two lanes), **3.085 s (three)**, 3.107 s (four); headroom to the gap 0.332, **0.236** (7.1%), 0.227 s. The device is shared with other lanes' seal work, so this is the cap for any schedule change at unchanged device work: the gap cannot go below 3.085 s at three lanes, which is 41.49 positions/s on the 128-position request (+7.6% on the 3.321 s gap).

Priced at three lanes, from the measured gap 3.321 s (37.79 positions/s measured; 38.54 is the pure cadence):

| Part recovered | d (s) | gap (s) | pure cadence 128/gap (pos/s) | gain |
|---|---:|---:|---:|---:|
| one third of the tail | 0.066 | 3.255 | 39.32 | +2.0% |
| the whole tail | 0.197 | 3.124 | 40.98 | +6.3% |
| tail and ramp, capped at device-busy | 0.445 | 3.085 | 41.49 | +7.6% |

These are ceilings. A schedule that starts the next request's forks while the last two of this one run adds contention at the moment the two last forks are fastest, so some of the gain returns as longer forks. Which third of the 0.197 s survives is unmeasured.

## 5. Order and worker count

- **Order:** the 32 blocks share one shape; per-fork times fall by wave, not by k within a wave (0.787 for k 0-5, 0.62 for 6-11, 0.375 for 30-31), so the order carries no signal in the record. No order beats another here. ASSUMED: equal work per block; the record has no start stamps.
- **Worker count:** last-wave size by W is 2 (W = 5, 6, 10), 4 (W = 7), a full wave at W = 4, 8, 16, 32. A full last wave removes the partial wave but changes pool threads (ceil(32/W): 4 at W = 8, 8 at W = 4) and the concurrency that sets the 0.54 s core time. A11 chose six threads on a sweep (4, 5, 6, 8, 12, 24) at N = 6 workers only (`run_fork.rs:1225-1230`); no 8B record at another worker count was found in the five drivers or the records read. Not priced.
- **The structural fix is not a count:** it is to stop holding the turn to the last join (release when the queue is empty) with fork workers that span requests. The pools are one per worker index, process-wide (`POOLS`, `run_fork.rs:1281`), so two requests' worker w would share one 6-thread pool unless the workers stay one set fed from one queue. That is overlay scheduling, not protocol.

## 6. Test (not scheduled)

**T-F1, one trace, no code.** One trained request at 8B, six workers, solo: for the fork window record per fork its start and end stamps and, in 50 ms bins, the device busy fraction (the harness already has `HL_METAL_TIMING`-style spans). Pass for the 5.8% figure: device busy in the last 0.38 s at most half the busy fraction of the middle waves, which says the idle workers had device capacity to use; fail: busy within 10% of the middle waves, then the tail is device-limited and recoverable gain is under 2%. Then **T-F2**, a bench of the release-at-empty-queue schedule at three lanes, one run per arm, gate (c)'s byte identity as the acceptance, kill line gain under 1 position/s (the run-to-run noise the lanes record states).

## 7. Effect and risks

- Committed words per request: none. Proved tokens per second: ceiling +6.3% (tail) to +7.6% (tail and ramp) at three lanes, priced; a third of the tail is +2.0%. Not measured; no decision follows from this document alone.
- Single run (gate (d) solo, one request); the stream's fork window is 3.326 s at three lanes, not 3.387 s, so tail figures at stream conditions can differ.
- Core times include queueing; the waves are read as contention. The rendezvous feed makes dispatch order follow free workers, so the replay's start times are ASSUMED to match the real ones.
- Not verified: whether the stream's last two forks are slower or faster than solo; memory for a request whose forks overlap the next one's (forks hold `SealedWitness` planes, about 8.8 GiB a request ASSUMED, tick 84); whether `fork_pools` can serve two overlapping requests.
