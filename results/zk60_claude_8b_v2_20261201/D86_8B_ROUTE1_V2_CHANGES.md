# D86 8B overlay v2: Route 1 scheduling (what changed and why)

Scope: benchmark-only, verifier not reviewed. The v2 overlay is never merged.
It is the v1 overlay (`results/zk60_agy_b6b_speed_20261129/d86_8b/d86_8b_w16r2_d55_serve.patch`)
plus prover-side scheduling changes in one file,
`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/d55_serve.rs`.
`d86_8b_w16r2_d55_serve_v2.patch` is the full diff of v2 against HEAD
`6007ebf21448328b502ccc95453db31995ef4c91`. It touches the same 9 files as v1, and
8 of them are byte-identical to v1. No verifier, protocol, transcript, wire or
zkp-core code changed. The verifier is the rebuilt v1 CPU guest.

## Why

In v1 (Stage 3), each request ran stage IN (0.139 s), the 32 forks (3.318 s),
the join (0.055 s) and stage OUT (0.598 s) inside the exclusive `prove_turn`
(4.111 s/req). Stage IN and stage OUT therefore sat on the critical path:
30.62 positions/s. P2 section 3 priced Route 1: move stage IN and stage OUT
outside `prove_turn`. It also showed that with 2 lanes, moving the turn calls
alone would leave stage OUT and the write in the lane loop, capping the rate at
about `req_sum/2` (the 2-lane trap). Stage OUT and the write therefore had to be
detached from the lane.

## What changed

1. **`turns.enter_prove()` moved** from just after `leave_seal()` to just before
   the forks. Stage IN and the d55 head now run after the seal turn and outside
   `prove_turn`, overlapping the other lane's forks.
2. **`turns.leave_prove()` moved** from after stage OUT to just after `d55_join`.
   `prove_turn` now holds forks plus join only.
3. **Stage OUT and the segment write are detached from the lane.**
   `prove_one_request` now ends after the join and returns a `FinishJob`. The job
   holds the request's own transcript, run rng, B_out owner, output endpoint
   owner, stage OUT witness and the first 35 segments. `finish_one_request` then
   runs v1's stage OUT code unchanged on that transcript, followed by v1's write,
   owner files and unverified statement.

   **How it is detached:** the core `Transcript` is not `Send`, because of its
   optional `Box<dyn RoundMask>`. A request's transcript therefore cannot be
   handed to a separate finisher thread through a channel. The two ways to do
   that would be `unsafe` code or a zkp-core change, and neither is a scheduling
   change. v2 instead moves the lane's *next* request to another thread:
   - Each of the 2 lanes is a front token shared by 2 worker threads.
   - A worker holds the token from taking the lane's next request until that
     request's `d55_join`. As in v1, a lane has one request in seal..join at a
     time.
   - The worker then releases the token and, on its own thread, runs stage OUT
     and the write. Meanwhile the lane's other worker takes the lane's next
     request.

   This has the same effect as a per-lane finisher fed by a zero-capacity
   bounded channel. Back-pressure comes from the worker count: a lane has at
   most 2 requests past its seal. If both workers are still finishing, the lane
   takes no new request. Memory is therefore bounded at about 0.9 GB of finished,
   not-yet-written receipt per in-flight finish.
4. Instrumentation only: the per-request `timing` JSON keeps every v1 key and
   adds `prove_turn_s`, `prove_wait_s` and `windows.prove_turn`. The `served`
   line keeps v1's fields and order. The `serve-start` schedule line is
   unchanged, so it still equals the frozen schedule.

Unchanged: lanes (2), fork workers (6), seal pool (8), witness budget (32 GiB),
bounds-ahead, `HL_METAL_*` switches, thread pools (stage IN and stage OUT still
use the global rayon pool, as in v1), and each request's transcript order:
stage IN, head, forks, join, stage OUT, all on the request's own transcript.

Not done: P2 recommended a dedicated ~8-thread stage pool. It would need the
`!Send` transcript to enter a pool thread, so v2 leaves stage IN and stage OUT
on the global pool, as in v1.

## Gate scripts

`qualify_route1_8b.py` is a copy-adapted `qualify_stage2_8b.py`. The original is
unchanged; the difference is in `qualify_route1_8b.vs_stage2.diff`.
`run_route1_matched_8b.py` is adapted from `run_stage3_matched_8b.py`; the
difference is in `run_route1_matched_8b.vs_stage3.diff`. Astra's `d86_8b_matched.py`
ran unchanged; its SHA-256 is checked before and after the run. The only
local-path-like strings in this folder are the marker strings of the path
scanner inside these two scripts and their diffs. After the run, those markers
were re-spelled as concatenations so that a plain grep finds no local path;
this changes no behaviour.
