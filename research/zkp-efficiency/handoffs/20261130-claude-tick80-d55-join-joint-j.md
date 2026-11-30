# Research handoff: the 8B D55 join under one joint commitment J (2026-11-30, claude tick 80, queue item 121)

From the Claude background researcher. Reading and arithmetic only: no web, no build, no run, no Git. Written: this file,
`20261130-claude-tick80-d55-join-joint-j.py` (standard library; it loads the 2026-11-29 counting script by path and re-runs its
`joint` function at 31 planes) and its output `20261130-claude-tick80-d55-join-joint-j.out.txt`. Triage material, not a work order:
nothing here changes what the prover commits. A joint J changes proof bytes, the verifier and the D55 transcript, so it needs the
owner's ruling, a new D55 run profile string and re-proving in Lean (the joint note's own Lean list, section 6). Clock at writing
2026-11-30T08:15Z.

**Read** (full text unless noted): `ZK60_SIZE_JOINT_BOUNDARY_20261129.md` (all); `run_fork.rs:1-110, 994-1013, 1609-1730, 1836-1889,
2800-2982` (the tree that runs, `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`); `run_fork_wire.rs:101` (head frame, signature
only); `boundary.rs:180-215`; `protocol.rs:322-401, 2808-2819`; `private_block.rs:1370-1450` (endpoint construction); `shape.rs:1786-1792`
(endpoint plane geometry, read at the 125M shape's comment; the 8B figure is tick 78's); tick 78's handoff. Labels: COUNTED
(file:line), DERIVED (script), MODEL (the joint note's rules, themselves a model), ASSUMED.

## 1. Result

**Pass, with an ordering change and one plane class that cannot join.** (a) **31 of the 33 planes can sit in J**: the 31 internal
boundaries, one per row of 2^19 entries. The two endpoint planes cannot, because their roots are named by the statement and
committed by their owner before proving (section 3); they keep today's openings, 761,728 B each. (b) The 8B tail falls from
**33,471,808 B to 1,963,493 to 2,134,584 B** (a range 0.17 MB wide; 0.24 to 0.26% of the 818,728,480 B receipt, from 4.09%), a
saving of 31.3 to 31.5 MB [DERIVED from the model]. (c) The forks do not need the planes' contents, only J's root, and the source
already supplies every plane before the first fork starts, so the classifier's figure **does transfer**; the fail case (planes are the forks' own
outputs) does not occur.

## 2. Can the forks know the planes before they run (COUNTED)

No fork produces a boundary plane. `prove_forks_inner` asks the source for every plane first (`src.boundary_plane(k)` for k in
0..l-1, `run_fork.rs:1673-1682`; the doc comment at `:1612-1614` says so), commits each, absorbs the roots, then `pb-fork-s0`
(`:1684-1686`, `absorb_commit` at `:994-1006`) and only then starts the forks (`:1698`). The forks get the plane data as `in_data` /
`out_data` (`:1702-1704`) for the masked terminals of slots 21 and 22. What a fork produces are its slot claims; they are absorbed at
the join (`absorb_join`, `:1853`), then `S1` (`close_join`, `:1855`), and only then is each boundary opened (`:1867-1872`). The
verifier mirrors this (`:2820-2822` roots from the head before any fork; `:2895-2898` join; `:2929-2957` openings). So J's
commitment sits exactly where the 31 commitments sit now, in phase 1, and its opening where the 31 openings sit, after `S1`. The
joint note's sentence that J "is the fork-compatible form" holds in the code.

## 3. Which of the 33 planes sit in J

- **Boundaries 0 to 30 (31 planes).** Same geometry as the classifier's: a 128 x 4,096 plane is 2^19 words (tick 78), one row of J
  each (rows 0 to 30). Row 31 carries the **62 compact mask pairs** (124 cells): one pair per claim site, two sites a boundary
  (`BOUNDARY_SITES = 2`; one reserved pair of rows per site today, `boundary.rs:184-197`; site 0 the outgoing claim of block k, site 1
  the incoming claim of block k+1). Rows 0 to 31 are 32 rows, exactly 2^5, so the fold keeps **five rounds** (the classifier had 28
  rows padded to 32). Rows 32 and 33 hold U's real and imaginary parts, outside the fold domain: **34 committed rows**, N = 2^20 (inside
  `NTT_LOG_MAX = 20`). The rest row of W2 needs 561 of 16,384 cells (as at 27 planes).
- **The two endpoints stay separate.** `check_endpoints` takes two `CommittedZk` owners and refuses unless their roots equal
  `expected.input` / `expected.output` (`protocol.rs:2808-2819`); `ExpectedIo` is "fixed by the endpoint owner BEFORE proving and
  obtained by the verifier independently of any candidate receipt" (`private_block.rs:1437-1439`), with their own seed domain and a
  37-row geometry of 32 data rows + `MASK_ROWS = 5` (`protocol.rs:352, 367-372`). They are not the run's commitments to put in a row.
  A bracket with them as rows (33 planes, 6 fold rounds) is 615,560 B, only 4,432 B above J at 31, so the cost of leaving them out is the
  **1,523,456 B of their two openings**, not any change in J. Closing that part needs the endpoint owner to commit input and output
  jointly (a statement change) or a switched endpoint opening (the plan's WP7); neither is read here.

## 4. What J's root must bind before the forks start (phase 1)

J's root absorbed in place of the 31 `pb-fork-commit-root k` absorbs (`:1008-1013`), under a joint statement digest covering: the
31 boundary indices; the scales; the row-to-boundary map (row j = boundary j); the 62-site mask-cell schedule (site (k, s) at cells
2(2k+s) and 2(2k+s)+1 of row 31); the row count 34, ell 19, t 275. U (rows 32, 33) is bound by the same root, so its challenge
epsilon is drawn after it. J's pads, fill, compact pairs and U come from phase 1's single generator (`rng0`, `:1666-1683`). The
**ordering change**: phase 1 absorbs 1 root, not 31 (the head frame goes from 992 B to 32 B, `run_fork_wire.rs:101`); each fork's
`S0` is re-derived from one root; phase 3 draws, after `S1`, the 62 batching weights, epsilon, five fold rounds, then W2's root and
the stage-1 positions (the note's section 2 order), in one opening instead of 31 `into_opening` calls in boundary order
(`:1867-1872`); `TailFrame` carries one J opening in place of `boundary_opens` (`:1883`); the schedule text
(`ForkRun::schedule_lines`, `:897-911`), the fork parameter line and the D55 profile string change, so it is a new registered D55
profile. Block-side change: slots 21 and 22 read compact pairs, not the boundary mask rows (the joint note's step J4); that is shared
with every profile and is the note's own largest risk. Early rejection of a bad boundary is lost (checked at the end), but acceptance
already waits for the tail.

## 5. Bytes (DERIVED by the script on the joint note's rules)

| Item | Bytes |
|---|---:|
| today: 31 boundary openings (1,030,592 each) | 31,948,352 |
| today: 2 endpoint openings (761,728 each) | 1,523,456 |
| **today's tail** (4.09% of 818,728,480) | **33,471,808** |
| J at 31 planes, full paths: stage 1 261,800 + fold messages 176 + tower 349,120 + root 32 | 611,128 |
| J, siblings sent once | 440,037 |
| **J + 2 endpoints, full paths** | **2,134,584** |
| **J + 2 endpoints, siblings sent once** | **1,963,493** |
| fallback W16B1 at rate 1/8, t = 139: 31 x 424,568 (+ endpoints) | 13,161,608 (14,685,064) |

The classifier check passes: the same function at 27 planes returns 602,328 and 431,237, as in the joint note. J grows by only
8,800 B from 27 to 31 planes (stage 1 carries 34 entries a column instead of 30). **Error**: added 2^-104.96 (same as 27 planes: five
fold rounds, N = 2^20); removed, 31 boundaries' terms, 2^-107.44; net 2^-105.25, a change of **0.005 bit** on a 97-bit figure. The
D55 token run's own accounting of openings is not read here (the classifier's `push_block_openings` change is the joint note's).

## 6. Falsifiable test (not scheduled)

**T-J8 (counting, no proof).** From the fork prover at 8B, count claims per site (`outs[k].claims[1]` and `outs[k+1].claims[0]`
lengths, which `stats.join_claim_bytes` already records, `:1839`) and the slices each claim covers. Pass: one claim of one 19-variable
point per site, so 62 sites and J as sized here; fail: a site raises several claims or points (the slot's batched claims), then the
site count and the mask-cell schedule grow, the 34 rows may pass 32 fold rows (sixth round) and the sum above moves by the
stage-1 entries and one fold message, at most about 10 kB. Either way the join stays under 2.5 MB.

## 7. Honest effect

Committed words per request: none (J holds the planes the prover already commits; mask cells are 124 words). Proved tokens per
second: none directly. Prover side (MODEL, same rules as the note): J's commit is 34 NTTs of 2^20 points (35.65 M) against 31 x 38
NTTs of 2^15 (38.60 M), 319 MB of hashed leaves against 341 MB, so the commit work is about equal (0.92x) and moves within phase 1;
memory 495 MB resident for J (data 143 MB, encoded 285 MB, Merkle 67 MB; today's 31 commitments' resident size was not counted, so no difference is claimed); the planes held are
32.5 MB of i16. The opening work is not priced. **Verifier**: today's 31 boundary checks are 161 ms on one thread (31 x 5.2 ms,
tick 78, measured on diagonal weights at the classifier's table geometry, used here because the geometry is identical); J's check is
not measured. The reason to do it is **bytes**: 31.3 to 31.5 MB of an 818.7 MB receipt, 3.8%, which is the same order as the
classifier's 27 MB. At 8B the saving is a small part of the size target, and the 1.52 MB of endpoint openings becomes 71 to 78% of
the join.

## 8. Risks and not verified

- Every J figure is a MODEL: no tower exists at 2^20 rows; the joint note's error terms are not independently re-derived here.
- The 8B plane is 2^19 words by tick 78's reading and the 125M comment in `shape.rs`; the 8B profile's `endpoint_log_n` and `Q` were
  not re-read in `shape.rs` for the D55 8B shape.
- Sites per claim (T-J8) is not counted at 8B; section 3's 62 rests on `BOUNDARY_SITES = 2` and a pair of reserved rows per site.
- The joint-rank obligation (an interior plane held in three places, with compact masks; the joint note section 4) was not re-read
  against the fork prover, and the fork prover's A13 window (before-challenge parts during the sealing pass) was not checked for a
  dependence on boundary data (the code at `:1893-1919` says it needs none).
- The endpoint openings' alternatives (joint endpoint commitment, WP7 switch) were named, not priced.
