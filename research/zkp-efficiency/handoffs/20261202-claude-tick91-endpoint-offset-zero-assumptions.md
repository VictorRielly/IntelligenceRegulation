# Research handoff: which code assumes the endpoint plane sits at offset 0 of its commitment (2026-12-02, claude tick 91, queue item 146; for T-E2)

From the Claude background researcher. Reading only: no web, no build, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked or joint endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling, a new profile and Lean. Clock at writing 2026-12-02T09:22Z.

**Read** (full text of the cited ranges), all under `ops/zkp-mvp/gpu-metal/hashline/src/` (the tree that runs; `private_block/` unless a path says otherwise): `layout.rs:1400-1428`, `argument.rs:42-47, 745-772, 1140-1180, 1560-1575, 1655-1790, 2617-2638, 4080-4100`, `run.rs:566-580, 783-915, 990-1010, 1350-1395, 1555-1610`, `protocol.rs:222-235, 345-402, 2800-2830, 2880-2900, 3900-3925, 4672-4710`, `run_fork.rs:170-200, 2150-2170, 3278-3296, 3355-3382`, `endpoint_g.rs:170-330`, `boundary.rs:100-215`, `wire.rs:98-164, 272-278`, `run_fork_wire.rs` (grep), `token_io.rs:1315-1345`, `token_io/run.rs` (grep, 385-400, 1296), `private_block.rs:1355-1440, 1458-1550`, `run_statement_file.rs:300-330, 548-585`; Lean: `formal/ZK60Formal/BlockDefineW16.lean:497-540`, `BlockDefineSym.lean:179-191`, `StageVerifyExec.lean:186-205`. Tick 89's handoff in full. Labels: COUNTED (file:line) unless marked.

## 1. Result

**Pass, with a longer list than the builder alone.** The slot tables, the claim builder and the PCS read the plane's offset from the table's own `slices` and need no change (tick 89). The offset-0 assumption is written in two literals (the endpoint builder and the claim-schedule check) and the plane-count assumption (one plane, one claim, one commitment per endpoint) in about ten more places: geometry, ownership, wire, statement file. **The fail branch is not met:** no consumer outside the prover crate's `private_block` module pins an endpoint row count. The policy frame carries only the context, two scales and two roots (`private_block.rs:1458-1467`; rows are rebuilt from the verifier's own shape, `:1480-1487`), and a search of `apps/` and `scripts/` for the row-count names found only a column list in `scripts/zk60_block_source_adapter.py:207`. What does exist outside the Rust prover is the Lean side (section 3) and the exported run statement file (section 2, row 9).

## 2. Places a stacked plane (two planes, `rows` doubled, two sites) would change

K = constant (a literal or a pinned number); D = derivation (a formula that follows from the geometry); R = structural (a count of objects, not an offset).

| # | Where | What it assumes | Kind |
|---|---|---|---|
| 1 | `argument.rs:2634-2638` (`B::endpoint`) | `slices: vec![(0, ONE)]`: plane at 0 | K (literal 0); becomes a per-side offset from the layout |
| 2 | `protocol.rs:387-402` (`check_endpoint_opening`) | `part_rows(parts[0]) == 0..data`, pair parts at `data`, `data+1`, one claim, challenge groups `&[1]` | K (literals 0, 1, 3 parts); data part becomes half the data rows at site 1, groups two |
| 3 | `protocol.rs:348-352, 367-382` (`endpoint_geometry`) | `(rows, rows - 5, rows - 3)`: data = rows minus `ENDPOINT_MASK_ROWS` 5; toy freeze at `:377` | K (5) feeding D; a stacked commitment is `data + 2*sites + 2`, as `boundary.rs:187` |
| 4 | `layout.rs:1403-1407` (default `io_mask_row`) | both sides' pair at `endpoint_rows - 5` | D; with one stacked commitment both sides would share a pair, which `audit_claims` refuses, so it must be `[data, data+2]` |
| 5 | `run.rs:572-576` (`RunShape::data_rows`) | `endpoint_rows - MASK_ROWS`, "the same at an endpoint and at a boundary"; users: `run.rs:855` (stage line, in the schedule digest), `:899, :907` (`in_site`, `out_site`), `:995-1002` (header), test geometry `run.rs:1575-1583`, `run_fork.rs:3280-3294` | D; "data rows as one plane" stops holding |
| 6 | `run.rs:818`, `token_io/run.rs:397`, `token_io/classify.rs:1704`, `run_fork.rs:2726` | boundary declares `endpoint_rows + 1` rows | **K (a hard-coded relation +1 between two commitments)**; refused by `boundary.rs:149` (ruling M-1) as soon as the endpoint doubles. Pinned by tests `w14_tests.rs:766`, `e32_tests.rs:465`, `s25_tests.rs:1364`, `run_tests.rs:1357`, `s26_tests.rs:452`, `d63_item9_export_u1_tests.rs:403` (outside `private_block/`, a test) and by Lean source text `RunCloseBGeoCheck.lean:125, 149-152` |
| 7 | `endpoint_g.rs:259-277` (`prepare`) and `token_io/run.rs:1296-1298` | plane copied to `data[..len]`, masks from `data_rows * n`; the token path compares `ep.data[..spec.len()]` with the plane | K (offset 0); one prepare of two planes, new statement digest (rows, cols and slots are in `spec.digest()`, `endpoint_g.rs:197-205`) |
| 8 | `private_block.rs:1373-1381, 1423-1435, 1501-1548` | `validate()` derives rows from one plane; `into_committed` returns `[CommittedZk; 2]`; `Endpoints {input, output}` prepared under two role seeds | R and D |
| 9 | `protocol.rs:4337`, `argument.rs:42-47, 1176`; `run.rs:1359-1395, 1561-1600`; `run_fork.rs:2158-2166, 3365-3380` | `ProverData.data` holds a separate `In` and `Out` buffer; each is opened at its own stage (input at stage 0, output at the last); the stacked one can open only after both claims exist, so stage 0's claims wait as `pending` does for boundaries | R; a transcript-order change |
| 10 | `wire.rs:104, 139, 162, 276`; `run_fork_wire.rs:97-98, 264-265, 325-326, 374-375, 550-551, 617-618`; `hash_domain.rs:725-727, 741-744`; `shape.rs:2906` | two openings, each `opening_len(1, endpoint_rows)` and `hiding_ok(o, 1, rows)`: one group, two openings | K (1 group, 2 openings); one opening with two groups |
| 11 | `shape.rs:810, 1018, 1138, 2111` and the `Shape::build` literals (125M: `37`, `shape.rs:1814`) | declared `endpoint_rows`, checked against the derivation at `private_block.rs:1379` | K per profile, checked by D |
| 12 | `layout.rs:1367`, `run.rs:790` (`refuse(&[("endpoint", rows)])`) | the node-shaped-column guard sees the new row count | D (re-checked per profile) |
| 13 | `run_statement_file.rs:307-308, 325-326, 548, 573-574, 683` | the exported statement file carries `endpoint_rows`, external `rows` and `data_rows`, compared with the header | K (a file format field); `data_rows` changes meaning |

**No change needed** (they read offsets from `p.slices` or work on row indices): `argument.rs:745-772, 880-881, 956-957, 976-977` (table fills), `:1151` (fold-cache key), `:1672-1763` (`mask_eval_eq`, pair rows only), `:1766-1781` (`build_claim`; its `c0 = slices[0].0 % n` at `:1768` applies only when the plane is narrower than a row, which the endpoint planes are not at the registered shapes), `run_fork.rs:181-188` (`io_claim_list_len`: part sizes by `log`, not offset), and the joint lanes' bare planes (`protocol.rs:3913-3921`, length only).

## 3. Outside the prover crate

- **Lean:** `BlockDefineW16.lean:504-540` already takes the two pair rows as parameters (`ioIn ioOut`, `setRow`) and `BlockDefineSym.lean:179-185` carries offsets in `PrivS.slices`, so the block model needs only new values; but `.inp` and `.out` are two commitments with their own row log (`rl`), so one stacked commitment needs a merge of the two `Cm` cases (not read to the end). `StageVerifyExec.lean:186-205` mirrors the token path's `partRows p0 n = (0, data)` literally; `RunOpenGeoCheck.lean:97, 139` and `RunCloseBGeoCheck.lean:125, 149-152` pin source text and the `+1` relation.
- **Token I/O endpoints** (`token_io.rs:1327-1342`, `stage_in.rs:175, 209, 416, 435, 485, 511`, `stage_in_c.rs:151, 183, 450, 552`, `stage_out.rs:319, 537`) carry the same offset-0 literals, at the token endpoint's own geometry; they are separate from the block endpoint and unaffected unless token endpoints stack too.
- By grep, 44 files mention `endpoint_rows`, `external_rows` or `endpoint_geometry`, 194 lines with `endpoint_rows`, `endpoint_geometry` or `io_mask_row`; most are tests that assert today's geometry (COUNTED by grep, not classified one by one).

## 4. Falsifiable test in this project's terms

**T-E3** (extends T-E2): add the stacked geometry as a new profile string beside an existing rung profile (the existing profiles stay byte-identical) and change only rows 1-13. **Pass:** the existing run and fork tests at unstacked profiles pass unchanged; a stacked run at the small rung proves and verifies, with the input claim and output claim in two groups of one opening. **Kill:** an index panic in the table fills or `mask_eval_eq` at the stacked offset (the core indexes rows without an `Err`, tick 89 section 7), or a consumer found only by the compiler or by a failing test that this list lacks (then the list is short by that item).

## 5. Honest effect

Committed words per request: none from this reading; proved tokens per second: none. This prices the work of T-E2 in items: about thirteen change groups, three of them ownership, ordering and wire (rows 9, 10, 13), the rest geometry; the Lean cost is the `Cm` merge and the pinned source-text checks. Ticks 82 and 85 put the whole joint endpoint at 0.13% of the receipt at most.

## 6. Risks and not verified

- Row 6's `+1` is a relation in five production lines and six tests; a stacked profile that keeps `endpoint_rows` as "one plane" would avoid it, but then rows 3, 5, 11 and 13 change meaning instead.
- No test was run; whether the cited tests pass now was not checked.
- The statement file's consumers outside `run_statement_file.rs` (an independent checker, the app) were not traced; only the Rust side that writes and re-checks it.
- The `Cm` merge in the Lean block model, and `classify.rs` outside `token_io/`, were not read to the end.
