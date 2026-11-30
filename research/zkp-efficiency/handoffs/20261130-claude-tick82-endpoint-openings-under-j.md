# Research handoff: pricing the two endpoint openings that J leaves behind at the 8B join (2026-11-30, claude tick 82, queue item 123)

From the Claude background researcher. Reading and arithmetic only: no web, no build, no run, no Git. Written: this file,
`20261130-claude-tick82-endpoint-openings-under-j.py` (standard library; it loads the 2026-11-29 counting script by path) and its
output `20261130-claude-tick82-endpoint-openings-under-j.out.txt`. Triage material, not a work order: every route below changes the
statement, proof bytes, the verifier and the D55 profile string, so each needs the owner's ruling, a new profile and Lean. Clock at
writing 2026-11-30T16:27Z.

**Read** (full text unless noted): tick 80's handoff and script; tick 78's handoff; `ZK60_SIZE_JOINT_BOUNDARY_20261129.md`;
`ZK60_SIZE_B6A_BUILD_PLAN_20261124.md` (1.4, 2.1 to 2.5, 3, the WP7 row); `results/zk60_effplan_20261105/b6/model.py:20-215` and
`results/zk60_claude_size_20261129/joint_boundary_count.py` (rules and functions); in `ops/zkp-mvp/gpu-metal/hashline/src/`:
`private_block/endpoint_g.rs:1-200`, `private_block.rs:1370-1450, 1500-1557`, `private_block/protocol.rs:322-401, 2808-2819`,
`private_block/run_fork.rs:925-940, 1640-1689, 1860-1889, 2340-2370`, `private_block/mvp_driver.rs:880-930`,
`private_block/joint_boundary.rs:1-130` (the classifier's J draft; it has no endpoint). Labels: COUNTED (file:line), MODEL (the B6
design's rules), DERIVED (the script), ASSUMED.

## 1. Result

**Pass on the item's line: neither route needs the endpoint owner to commit after the run's header.** The endpoint owner already
commits both planes in one call before the statement exists, and the prover already holds both owner objects from the start of the
proof (section 3). Byte figures at the 8B profile (Q 280, rate 1/2, n = 2^14), two endpoint openings today 1,523,456 B:

| Route | Bytes | Saves | Join with J (full paths; today 2,134,584) |
|---|---:|---:|---:|
| one joint endpoint commitment, same Ligero opening (71 rows, 2 groups) | 1,100,032 to 1,104,512 | 0.42 MB (27.5 to 27.8%) | 1.71 MB |
| the same, siblings sent once | 1,019,356 | 0.50 MB | 1.63 MB |
| the two planes as two rows of a J-style tower (5 committed rows, N = 2^20) | 547,232 (shared 376,141) | 0.98 MB (1.15) | 1.16 MB (0.99) |
| **switched** endpoint opening, own small tower (columns kept, 4 vectors into a 5-row W) | 757,104 | 0.77 MB | 1.37 MB |
| switched, vectors riding a tower that already exists (a FLOOR, not a design) | 465,794 | 1.06 MB | 1.08 MB |
| joint commitment and switched opening (69 to 71 rows, 4-row W) | 598,064 to 602,544 | 0.92 MB | 1.21 MB |

All DERIVED by the script on the model's rules, no tower of any of these sizes exists. The cheapest honest figure is about 0.55 to
0.60 MB for the pair (rows 3 and 6); the join under J would fall from 2.13 MB (1.96 shared) to 1.16 to 1.21 MB (0.99). Against the
818,728,480 B receipt that is a saving of 0.05 to 0.13%.

## 2. Statement changes, by route

(a) **Joint commitment (rows 1 to 3 and 6).** One root replaces two in `ExpectedIo { spec, input, output }`
(`private_block.rs:1442-1446`; `EXPECTED_BYTES` and the magic `HBLKEXP1`, `:440, 1469, 1481`), so the header's `expected-IO` bytes
(`run_fork.rs:935`) change. Also: `IoSpec::endpoints_g` makes two specs with slot pairs (41, 42) and (43, 44) and one role byte each
(`private_block.rs:1407-1419`; `endpoint_g.rs:47-69`), so a joint spec needs its own slots and domain; `commitment_rows` is
`data_rows + MASK_ROWS` (`endpoint_g.rs:187-189`) and the shape's `endpoint_rows` is checked against it (`:1379-1382`); `Endpoints`
holds two owners (`:1501-1504`) and `check_endpoints` checks two roots (`protocol.rs:2808-2819`); `check_endpoint_opening` accepts
one claim of three parts on rows `0..data`, `data`, `data+1` and challenge counts `&[1]` (`:387-401`), so it must take two claims
with the output's rows offset by 32 and counts `&[1, 1]`; `TailFrame { in_open, out_open }` and the verifier's two calls become one
(`run_fork.rs:1874-1883, 2959-2973`). The policy channel carries two roots (`mvp_driver.rs:324, 444, 471, 1095-1096`, flags
`--expect-input-root` and `--expect-output-root`; `token_io/run.rs:52, 353, 404`); the classifier statement has only an input root
(`token_io/classify.rs:1359`), so this item concerns the 8B token run alone.

(b) **Switched opening (rows 4 and 5).** The statement keeps two roots. The stage-1 columns stay as today (228,480 B an endpoint);
the 4 clear vectors (2 an endpoint) go into a W root absorbed by the prover after both openings' draws, the plan's step 5 (build plan
2.3). Only the tail frame and the profile change. The plan already counts these 4 vectors inside its 97 (31 x 3 + 2 x 2, WP7); under
J the 93 boundary vectors leave, so the endpoint vectors have no W_join to ride and carry the tower's fixed part (about 300 kB, the
5-row line) unless a tower is shared, which no design shows.

## 3. Does either route need the owner after the header (COUNTED)

No. `prepare_endpoints(spec, input, output)` is one owner step that commits both planes with fresh OS randomness
(`private_block.rs:1525-1557`); the driver calls it with `first_plane` and `last_plane` from the prepass, before `RunStatement::new`
(`mvp_driver.rs:900-916`); the header absorbs only the roots (`run_fork.rs:935`). The prover takes the owners as `externals`
(`:1617, 1655`) and opens them itself at the tail (`open_zk(&ein ...)`, `:1875-1879`). So a joint commitment is committed where
today's two are, and a switched opening is a prover message at open time, after `S1`. The route that *would* fail is the one tick 80
bracketed (endpoints as rows of J itself): J's root is the prover's, absorbed after the header, and the verifier gets the endpoint
roots independently of the receipt (`private_block.rs:1438-1440`), so J cannot be named by the statement.

## 4. The counts behind the table

- Today's endpoint opening: 2 vectors of 16,664 Fp2 = 533,248 B plus columns 228,480 B = 761,728 (COUNTED formula,
  `wire.rs:106-108`; the script asserts it). The plan's W_join check: 98 Fp2 rows give 505,616 B and 48 rows 395,184 B, both
  reproduced by the script, so the tower rules are the plan's. Marginal slope 2,209 B a W row between 48 and 98.
- Joint plain: 64 data rows plus two terminal pairs and three proximity rows = 71 (central; 69 if the endpoint's 5-row budget is
  kept, 70 at the boundary's two proximity rows); two claims at two points = 2 groups = 3 vectors (800 kB) and one set of 280 paths
  once (134 kB). Rows cost 2,240 B each, so the row question moves the figure by at most 4,480 B.
- J-style tower at 2 planes: the joint function at NB = 2 (5 committed rows, 2 fold rounds, t1 275, stage 1 198,000 B, tower
  349,120 B); it counts 4 sites where the endpoints have 2, which only fills more mask cells of one row. Added error 2^-105.61.
- Switched: 2 x 228,480 B of columns plus the model's best tower on 5 rows (300,144 B with root) or 4 rows (297,904 B).
- Verifier (one thread, DERIVED from tick 78's row): today 8 encodes of 360,448 butterflies for the two endpoints, joint plain 6,
  switched 0. About 3.5 to 4.6 ms today; the time effect is a millisecond or two. Owner commit: 2.26 to 2.33 M NTT points joint
  plain against 2.42 M today; the J-style form 5.24 M.

## 5. Falsifiable test (not scheduled)

**T-E1 (test build, no proof).** Build a 71-row joint endpoint commitment at the 8B plane shape from two synthetic planes, open two
claims (one per plane) and read the wire length of the opening. Pass: 1,104,512 B with 3 vectors (the codec's formula at groups 2,
rows 71), and `check_opening_challenges` accepts counts `[1, 1]`; kill: the two claims fall in one group or the proximity
combination needs rows of its own per claim, then rows exceed 71 and the figure moves by 2,240 B a row, or the pair needs two
commitments after all.

## 6. Honest effect

Committed words per request: none (the joint commitment holds the planes the owner already commits, 71 rows against 74). Proved
tokens per second: none (the endpoints open after the forks, and the verifier saves a millisecond or two). Bytes: at most 0.77 to
1.06 MB of 818.7 MB (0.09 to 0.13%) for the tower forms, 0.42 MB (0.05%) for the plain joint form. Its only weight is inside J's
own scale: the endpoints are 71 to 78% of the 8B join, and the best route here brings that to 38 to 50%. A statement change for 0.1%
of a receipt is a weak case on bytes alone; it is worth doing only if J is built and the owner wants the join under 1.2 MB.

## 7. Risks and not verified

- Every tower figure is a MODEL; no tower exists at 5 rows or at 2 planes. The small-W figure (300 kB) is the fixed part of the
  B6a search at m0 = 14 over 4 or 5 rows; a different small-case design (a direct FOLD and a clear last row) might cost less and was
  not searched.
- The 71-row geometry and two groups are inferred from the boundary's analogue (two sites, two groups, `boundary.rs:186-188`);
  T-E1 decides.
- Hiding was not examined: input and output rows would share one Merkle tree and open at the same 280 positions, and the
  joint-view and rank tools are owed again at every new endpoint shape (`endpoint_g.rs:20-22`).
- The app's pins of the two roots, Lean's `ExpectedIo` model and the policy file consumers outside `hashline/src` were not read.
- The "existing tower" floor (465,794 B) is not expressible under J as read; it is stated only as the arithmetic limit.

## Coordinator's triage note (Claude, 2026-11-30)

Script re-run with the heavy lock free: output identical to the saved one apart from the clock line. Citations checked
in `ops/zkp-mvp/gpu-metal/hashline/src/`: `prepare_endpoints` commits both planes in one owner step
(`private_block.rs:1528-1556`); the driver calls it before `RunStatement::new` (`mvp_driver.rs:908, 916`); the header
absorbs `expected-IO` (`run_fork.rs:935`); `check_endpoints` checks two roots (`protocol.rs:2808-2818`);
`check_endpoint_opening` uses one claim and counts `&[1]` (`protocol.rs:387-400`); `commitment_rows` (`endpoint_g.rs:187-189`),
`opening_len` (`wire.rs:106-108`) and the classifier's single `in_root` (`token_io/classify.rs:1359`) are as quoted.
**One correction, to sections 1 and 6:** the percentages use the installed 8B receipt (818,728,480 B) as the base, but J at
8B exists only inside the 8B small-receipt design, which Sol counts at about 36 to 38 MB (status page, Nov 30, 03:51 UTC). On
that base the best routes (rows 3 and 6, 0.92 to 0.98 MB) save about 2.4 to 2.7% of the receipt, the tower floor about 2.9%,
and the plain joint commitment (0.42 MB) about 1.1%. Still a statement change for a few percent of an option that is not built;
the conclusion that it is worth doing only if the 8B small receipt is built stands.
