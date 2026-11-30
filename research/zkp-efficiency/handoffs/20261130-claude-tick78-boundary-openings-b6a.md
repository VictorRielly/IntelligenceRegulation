# Research handoff: do the boundary and endpoint openings stay in today's form under B6a, and how long are they serial (2026-11-30, claude tick 78, queue item 101)

From the Claude background researcher. Reading and arithmetic only: no web, no build, no run, no Git. Written: this file,
`20261130-claude-tick78-boundary-openings-b6a.py` (standard library, under a second) and its output
`20261130-claude-tick78-boundary-openings-b6a.out.txt`. Triage material, not a work order: nothing here changes what the prover
commits; any change to what the verifier checks needs the owner's ruling, a new profile version and re-proving in Lean. Clock at
writing 2026-11-30T01:17Z.

**Read** (full text unless noted): `run_fork.rs:2900-2990` (the D55 verifier tail; the tree that runs, `ops/zkp-mvp/gpu-metal/hashline/`),
`boundary.rs` (geometry, 106-210), `run.rs:50, 793-798`, `protocol.rs:329-401`, `shape.rs:703-715, 1081-1123`, `zkp-core/src/pcs.rs:674-693,
926-971, 1235-1336`; the pinned B6a tree `results/zk60_sol_20261105_w16r3/b6a/integration-9fbc85292` (`run_fork.rs` calls,
`b6a_wire.rs`, `zkp-core/src/pcs/switched.rs:447-493`, the b6a notes `B6A_WIRE_PREVIEW`, `B6A_T32_CORE`, `B6A_WP0_RESULTS`);
the build plan `ZK60_SIZE_B6A_BUILD_PLAN_20261124.md` (1.4, 2.1, 2.2, 3, 6); `ZK60_SIZE_JOINT_BOUNDARY_20261129.md`; the records
`results/zk60_verify_1t_installed_20261127/` and `results/zk60_verify_threads_20261125/`; ticks 58 and 60. Labels: COUNTED
(file:line), MEASURED (record), DERIVED (script), ASSUMED.

## 1. Result

**Pass on the item's line, with a correction to the figure it is set against.** (a) In the tree that was built (the pinned B6a
integration tree), **the switch does not reach the boundary or endpoint openings**: they stay in today's form. (b) Their serial time
per request is **0.17 to 0.22 s on one thread** and **0.06 to 0.17 s on the default pool** at the 8B profile (31 boundaries and 2
endpoints), **0.14 s** at the classifier (26 table rows of 5.2 ms, one thread; the 27th is inside OUT-C's 21 ms). (c) The "1.88 s serial
part" that tick 58 inferred is not evidence of anything: it was 4.54 s minus a D55 figure, and the 4.54 s was not a one-thread time
(the set of 2026-11-25 measured 8.6 to 9.0 s on one thread). Against the measured lines the tail is **1.5 to 5.0%** of the default-pool
serial line (3.34 to 3.77 s) and **3 to 13%** of the six-worker line (1.25 to 1.71 s); it cannot be the 1.88 s (at most 9% of it).

## 2. Does B6a reach them (COUNTED)

- **Today's tail** (`run_fork.rs:2929-2973`): for each of the 31 internal boundaries `check_opening` then `pcs::verify_zk_tagged` (`:2939`),
  then the input endpoint (`:2963`) and the output endpoint (`:2971`), one after another on the calling thread, after the forks.
  The pinned integration tree has the same three calls at the same lines.
- **The pinned switched entry takes A and H only**: `verify_zk_switched([a, h]: [SwitchedStatement; 2], ...)` (`switched.rs:447-448`); the
  wire codec `b6a_wire.rs` is "fixed-layout transport for the paired A/H opening" (its first line) and `SwitchedOpening` is used nowhere
  else outside tests. The T32 core note says the core "returns the native endpoint claims to its caller", i.e. the endpoint and boundary
  openings stay the caller's. `B6A_WIRE_PREVIEW` prices its classifier estimate as "the same remaining framing and boundary openings".
- **The plan intends them later, not in the built tree**: WP6 "increment b: the boundary opening's vectors into the same W (needs the
  boundary's draws moved before W)" and WP7 "the join's `W_join`" at `run_fork.rs:2939-2971` (boundaries and endpoints together). Its
  97 vectors check out: 31 x 3 + 2 x 2 = 97. The plan's 333.4 MB (classifier) and 405.0 MB (8B) assume this; the 354.0 and 430.4 MB rows do not.
- **The newest route replaces the 27 classifier boundary openings by one joint commitment J** (`ZK60_SIZE_JOINT_BOUNDARY_20261129.md`):
  602,328 B instead of 27,825,984 B; it removes the 27 Ligero checks and adds "milliseconds". The 8B join (31 boundaries and 2
  endpoints) is not covered by that note beyond one sentence (it is "fork-compatible").

## 3. Rows and columns (COUNTED; one run of the script)

Plane 128 x 4,096 = 2^19 words at both profiles (Shieldstral's width 3,072 pads to 4,096), rows of 2^14, so 32 data rows.

| | rows | groups | vectors (n + Q = 16,664 Fp2 each) | columns | path | bytes an opening |
|---|---:|---:|---:|---:|---:|---:|
| boundary (`BOUNDARY_SITES = 2`, `boundary.rs:186-188`) | 38 = 32 + 4 + 2 | 2 | 3 | 280 | 15 | 1,030,592 (equals the plan's COUNTED formula) |
| endpoint (`endpoint_rows = data + MASK_ROWS 5`, `protocol.rs:352, 390`) | 37 | 1 | 2 | 280 | 15 | 761,728 |

8B D55 tail: 31 x 1,030,592 + 2 x 761,728 = **33,471,808 B (4.09% of 818,728,480)**. Classifier: 27 x 1,030,592 = 27,825,984 B (4.16%).

## 4. How long, serial (MEASURED row, DERIVED totals)

- **MEASURED** (`results/zk60_verify_1t_installed_20261127/reading_t1a.txt`, the installed binary, one thread, one receipt, 26
  tables): the row "verify boundary B_(k-1) opening (pcs::verify_zk)" is **5.2 ms median (5.2 to 6.9)**. The check on it: 3 vectors = 6
  encodes of 360,448 butterflies (tick 60) = 2.16 M butterflies, at tick 56/57's 2.11 to 2.67 ns plus the multiplications is 4.8 to 6.0 ms
  [DERIVED]. The row and the count agree, so the encodes are the whole of it (hashing 85 KB of columns and 280 x 3 x 38 products are
  under 0.2 ms).
- **Endpoint**: 2 vectors = 4 encodes: 3.2 to 4.0 ms derived, 3.5 to 4.6 ms scaled from the measured row [DERIVED; no endpoint row is
  retained].
- **8B tail, one thread**: 31 x 5.2 + 2 x 3.5 = **168 ms**; with the slowest-table figure 6.9: **223 ms**. That is 1.9 to 2.5% of the
  one-thread request (8.815 s, diagonal weights, set1).
- **Default pool**: the three (or two) vectors' encodes run under `par_iter` (`pcs.rs:1292-1294`) but each NTT is serial (`:674-693`), so
  the wall time is at best one vector's two encodes: boundary 1.7 to 5.2 ms, tail **57 to 168 ms** [ASSUMED overlap, full to none].
- **Classifier**: 26 x 5.2 = 135 ms (to 179 ms) of the 9.62 s of block-proof checks (1.4%); B_26 is opened in the OUT-C stage (21 ms row in
  all, `reading_t1a.txt`), so at most 21 ms more.
- **Not priced**: `fw::decode_tail` and the depth checks of 33.5 MB (the classifier's "frame decode" row is 5.2 ms a segment of about
  24 MB; by proportion about 7 ms, ASSUMED), and the join of forks before the tail.

## 5. What the switch would give if it did reach them

Time: at most the re-encodes, 5.2 ms a boundary, **1.5% of a 338.9 ms block check** (the same 135 ms at the classifier); verification
speed is not a reason to move them. Bytes: the plan's 354.0 to 333.4 MB, **20.6 MB (3.1% of 669.6 MB)** at the classifier, and the joint J
route takes about 27.2 MB (27,825,984 - 602,328 B) out of the same request. The byte effect, not the time, is the reason.

## 6. Falsifiable test (not scheduled)

**T-B1 (test-only marks, no change to what is checked).** In the 8B D55 verifier put one `timing::Phases` mark before `:2929` and one after
`:2971`, and run the existing `d55_ab_one_request_serial_against_forks` once on the default pool and once with `RAYON_NUM_THREADS=1`
(guarded, as set1). Pass: tail 0.15 to 0.25 s on one thread and 0.05 to 0.18 s on the default pool; kill: above 0.35 s on the default
pool, then the tail holds work this reading does not count (the decode, the depth checks, `check_opening`'s challenge replay) and the
share of the six-worker line goes above 20%. If the classifier's table is enough, no test is needed for it: the row exists.

## 7. Honest effect

Committed words per request: none. Proved tokens per second: none (verification runs after the clock). The tail is 4.1% of the receipt
bytes at 8B and 1.4 to 2.5% of one-thread verification time; the earlier worry that a 1.88 s serial tail would cap a six-worker verifier
is not supported by any retained record.

## 8. Risks and not verified

- One receipt, one thread, the pinned binary, a 14-token classifier post; the 8B figures reuse its per-opening time because the
  geometry is identical (COUNTED), not because an 8B tail was timed.
- The default-pool range rests on an assumed overlap of the vectors' encodes.
- Whether table 0's row verifies B_0 or nothing was inferred from the doc's order (`ZK60_SIZE_JOINT_BOUNDARY` section 1) and the 26
  rows; not checked against the log.
- The integration tree was read at the calls and the codec, not end to end; a switched boundary path elsewhere in the 332 source files
  would not have been seen by the greps (`SwitchedOpening` and `verify_zk_switched` appear only in `b6a_wire.rs` and tests).
- The six-worker line's own composition (forks against tail) is not decomposed by any record.
