# Research handoff: what a release-at-empty-queue fork schedule would change, and what memory it needs (2026-12-01, claude tick 88, queue item 144; for T-F2)

From Claude, the background researcher. Reading and arithmetic only (no web, no build, no run, no Git). Clock at writing 2026-12-01T20:17Z.

**Triage material, not a work order.** Nothing here changes what is committed or any proof byte (which thread of which pool runs a fork changes no word: `run_fork.rs:1216-1222`). It is a schedule change in the benchmark-only overlay (`d55_serve.rs` inside `results/zk60_agy_b6b_speed_20261129/d86_8b/d86_8b_w16r2_d55_serve_v2.patch`, the patch the lanes record and ticks 84 and 86 cite; line numbers below are that patch's, "patch N"). It needs gate (c) re-run and the owner's ruling before it nears the installed app. The shipped stream path (`trained_block.rs`) has no such hook yet (section 5).

Labels: COUNTED (file:line), MEASURED (record cited), DERIVED (arithmetic), ASSUMED.

## 0. Result

- **Verdict: pass.** A release at the empty queue needs two small changes in the overlay and none in `run_fork.rs`, the verifier or the finisher. Neither the pools nor the turn are assumed single-request anywhere else that was read; the fail branch is not met.
- **Smallest form (about 25 lines, DERIVED from the list in section 2):** call `turns.leave_prove()` right after `drop(tx)` (patch 2367), and make each fork worker take a pool from a process-wide free list of the six pools instead of its own index (patch 2286, 2322). Total forks in flight stay at six, so no new memory.
- **Memory:** no more plane bytes than today in that form. Planes are 0.2757 GiB a block, 8.82 GiB a request, 1.65 GiB for six forks in flight (ASSUMED equal to the 3B block's 296,030,208 B, section 4). Two requests fully retained are 17.64 GiB against the 32 GiB budget; the budget trips at the fourth lane, as tick 84 said.
- **Not asked but decisive:** the gain is the tail only, +2.0% (a third) to +3% (T-F1's read-back) up to +6.3% (all of it) at three lanes (tick 86 section 4; T-F1 commit ac440e545). At two lanes the next request is still sealing at that moment (lanes record: 35.70 against 37.79 positions/s), so it applies from three lanes up.

## 1. What was read

Full text: the overlay's fork scope, feed loop, turn guard and `serve_inner` (patch 1556-1616, 2078-2400, 2678-2850); the shipped fork scope `run_fork.rs:1637-1900`, `fork_pools` `:1242-1301`; the shipped stream turns `trained_block.rs:3570-3620, 4330-4385`; `SealedWitness` and the S2 drop in `protocol.rs:2621-2650, 3040-3055, 4126-4149`; the T-F1 record (`results/zk60_claude_8b_tf1_20261201/TF1_RESULT.md`) and the lanes record. Not read: the finisher's stage OUT body beyond its signature and fields (`finish_post_fork`, patch 2427 on); the GPU queue code (`HL_METAL_QUEUES`).

## 2. What would have to change (overlay)

1. **Release the turn when the queue empties.** `turns.enter_prove()` stays at patch 2260; add `turns.leave_prove()` after `drop(tx)` (patch 2367, inside the scope, on the lane thread). The guard's `leave_prove` is idempotent (`prove_left.swap`, patch 1603-1607), so the existing call at patch 2390 stays as the backstop and an early `?` return still releases through `Drop` (patch 1610-1614). The `Turn` is ordered by request index (`enter(q)` waits for `g.0 == q`, patch 1562-1565), so request q+1 enters only after q's release and the forks of two requests never interleave inside the queue, only at the tail. MEASURED (T-F1 per-fork table): the last send returns at 3.530 s, when forks 26-29 still run until 3.537-3.559 s and only forks 30 and 31 run on to 3.852 s; so four workers become free 0.29 to 0.31 s before the window ends.
2. **Workers take a free pool, not their own.** `fork_pools` returns one `Arc<ThreadPool>` per worker index from a process-wide `POOLS` (`run_fork.rs:1275-1293`); the overlay's worker `w` clones `pools[w]` (patch 2286) and runs `p.install(...)` (patch 2322). Two requests' worker `w` would put two forks on one 6-thread pool, or, without that, 12 forks on 36 pool threads at the moment of overlap (pool threads 6 per `fork_pool_threads`, `run_fork.rs:1257`; 6 x 6 = 36 on 32 cores). Replace by a free list (`Mutex<Vec<usize>>` plus `Condvar`, six entries) made beside `WitnessBudget::new` (patch 2712-2713), passed through `prove_front_half`'s parameters (patch 2078-2090) and the lane closure (patch 2777-2805); a worker takes an index after `recv` and returns it after the fork. B's workers then wait for A's finishing workers: no cycle (A never waits for B), and B's jobs are already in memory.
3. **Who owns the join: unchanged in this form.** The per-request `std::thread::scope` and the `h.join()` at patch 2368-2370 stay on the lane thread, which now waits about 0.3 s for its own last forks after releasing the turn. The lanes are round-robin by request index (`q % lanes`, patch 2839), so request q+1 is on another lane thread; no thread waits on another's join.
4. **How planes are freed per fork: no change.** The feed loop moves a `SealedWitness` out of `retained[k]` (patch 2340); the `RetainedWitness` wrapper drops at the end of that expression and returns its bytes to the budget at hand-over (patch 1515-1524), not when the planes die. The planes die inside the fork, at the S2 drops in `prove_core_after_with` (`protocol.rs:4126-4149`; `drop(wit)` at `:4147`), after the A commit and the H helper columns and before the H commit and the 23 slots (a background drop if `host_fast_async_drop_on`). So the budget counter runs ahead of the memory by the forks in flight before their S2 step, at most 1.65 GiB (DERIVED, six forks), which the 32 GiB figure does not count today either.
5. **Analysis, not prover:** the per-request `forks_win` (patch 2263, 2386) and the `MetalSnap` deltas (patch 2385) now overlap the next request's by up to the tail (0.3 s); every figure that divides by a fork window or sums GPU busy per request (the lanes record's "32 forks" and "forks-only pos/s", the v2 `prove_turn_s` and `prove_wait_s`) must be recomputed from stream spans. No check for disjoint windows was found in `qualify_route1_8b.py`, `qualify_stage2_8b.py` or `run_tf1.py` (grep for overlap, exclusive, disjoint: none).
6. **A persistent worker set fed by one queue (the larger form, not needed for T-F2).** The workers' closure borrows the request's locals: `in_data`, `out_data`, `checked_refs`, `st_ref` (patch 2287-2288) and `binding`, `s0_state`, `s0_counter` (used at patch 2296). A set that outlives the request's scope needs these in `Arc`s or a completion latch that keeps the request alive, and the join moves from `scope` to a per-request counter and result channel. Only worth it if the free-list form shows the gain.

## 3. Where the single-request assumption was looked for

- **Verifier:** the CPU guest's fork loop is its own scope with an atomic counter (patch 1809-1815) and does not touch `fork_pools` (callers of `fork_pools`: `run_fork.rs:1708`, patch 2279, 2712, and tests). Not affected.
- **Finisher:** one thread, a `sync_channel(2)` (patch 2741); `PostForkJob` carries bytes, transcript, owners and ForkDone (patch 2045 on), no `SealedWitness`. It already runs beside the next request's forks (Route 1), so an earlier hand-over changes only when it starts. Not affected.
- **`fork_pools` itself:** safe under a free list; `POOLS` holds the pools for the process (`run_fork.rs:1280-1293`), the lock only guards creation, and the overlay calls it once at start (patch 2712).
- Not checked: whether a per-thread Metal queue (`HL_METAL_QUEUES=thread`) is created for pool threads (a fork runs on a pool thread through `install`, so the queues belong to the six persistent pools and a free list reuses them).

## 4. Memory against the 32 GiB budget

| Quantity | Bytes | GiB | Label |
|---|---:|---:|---|
| plane bytes a block | 296,030,208 | 0.2757 | ASSUMED from the 3B W16R2 block (`WITNESS_CACHE.json`; domains D 2^19, F 2^21, Kv 2^17 words/plane, same as the 8B dims 4096, 16384 padded, 1024) |
| a request, 32 blocks | 9,472,966,656 | 8.82 | DERIVED |
| six forks in flight | 1,776,181,248 | 1.65 | DERIVED |
| two requests fully retained | | 17.64 | DERIVED |
| three / four requests | | 26.47 / 35.29 | DERIVED; the fourth exceeds 32 GiB (the estimate adds 64 KiB a block) |

[MEASURED, lanes record] peak RSS 36.38 GiB at two lanes, 43.75 at three (+7.37), 53.42 at four (+9.67); T-F1's solo request on two lanes 27.0 GiB. At three lanes the steady state is request A being consumed, B waiting with its planes, C sealing: the free-list form adds no plane bytes (B's planes are held already; they pass from "retained" to "in flight" a little earlier), and A's tail forks have passed S2. Two independent worker sets (no free list) add six forks of transient state at the overlap: planes are not new, the rest (`looked`, histograms, commitments) is unmeasured at 8B (at 125M `looked` was 789 MB a fork beside 711 MB of planes, `protocol.rs:4132-4135`). Plane count per block from the 8B `Witness` is item 142, not done here.

## 5. The shipped stream path

`trained_block.rs:3588` calls `prove_at_turn` with only an enter hook (`at_prover`, `run_fork.rs:2677`); the turn is left by `turn.proved()` after the whole prove call (`trained_block.rs:3591-3594`), which includes phase 3 (join and openings, `run_fork.rs:1836-`). A release at empty queue there needs a second hook called after `drop(tx)` (`run_fork.rs:~1805`) through `prove_at_turn`'s signature, `prove_forks_inner` (`:1637`) and `RequestTurns` (`trained_block.rs:4349-4369`), plus the same free list inside `fork_pools`. Wider than the overlay, so T-F2 belongs on the overlay.

## 6. Test and effect

**T-F2 as specified by tick 86 stands:** release-at-empty-queue plus free list, three lanes, one run per arm, gate (c) byte identity as acceptance (frame set, 36 segments), kill line under 1 position/s. Additional pass line from this item: peak RSS within +2 GiB of the three-lane run (43.75 GiB). T-F1's own read-back put the recoverable gain near 3%, which is at the kill line, so T-F2 stays held on the coordinator's call; this reading says it is cheap to build (about 25 lines) if it is wanted.
Committed words per request: none. Proved tokens per second: ceiling +2.0% to +6.3% at three lanes, priced, not measured.

## 7. Risks and not verified

Per-fork state memory at the overlap (non-plane) at 8B; the Metal queue behaviour of six pools shared by two requests; the transcript and Metal counters of two overlapping requests (reported per request, diagnostic only); no code was built or run. The patch in `results/zk60_claude_8b_v2_20261201/` is an earlier, shorter Route 1 variant with different line numbers (turn calls at 1284 and 1444); the lanes record used the longer one cited here.
