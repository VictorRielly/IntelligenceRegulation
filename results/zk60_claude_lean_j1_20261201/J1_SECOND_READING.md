# J1 second reading (independent check of J1_READING_RECORD.md)

Read at 2026-12-01 22:17 UTC (`date -u`). Read-only: nothing in the repository or any worktree was changed.
Record: `results/zk60_claude_lean_j1_20261201/J1_READING_RECORD.md` (181 lines).
Rust read from the same worktree (`the J1 worktree`, HEAD c665c7fa3; `git diff 974aab818 HEAD -- ops` is empty,
so the record's base commit and HEAD have the same Rust). Rust paths below are relative to `ops/zkp-mvp/gpu-metal/`;
`pb/` = `hashline/src/private_block/`, `ti/` = `pb/token_io/`, `rf/` = `wide/row_fold/native/`.

Verdicts: MATCH = the value or condition is what the code has and the citation leads to the checking code.
`MATCH-T` = value right; the cited lines are a test (the record labels them as a test) and the computing code is
elsewhere. `MATCH-n` = right, with a citation nit (line range off by a few lines) listed in the last column.
No row has a wrong value (MISMATCH) and no row's main citation fails to contain the claim (WRONG-CITATION).

## A. Constants and checks (record rows 1-60)

| Row | Verdict | Evidence / note |
|---|---|---|
| 1 | MATCH | `pb/run.rs:191` string identical |
| 2 | MATCH | `pb/run.rs:200-203`: J and /2 both return `W16B6B_SHIELD_T128_H24_V2` (:201-202) |
| 3 | MATCH | `ti/classify.rs:1895-1897` |
| 4 | MATCH | `pb/block_compact.rs:46` |
| 5 | MATCH | `block_compact.rs:55-62`: schedules built at :56-57, the check at :58-61 |
| 6 | MATCH | `wide/wide_claim.rs:53-57` (rows = div_ceil(message + 2*sites, width)); `block_compact.rs:187-188` (2280/111, 2516/44); 36 and 40 re-derived: ceil((2280*2^14+222)/2^20) = 36, ceil((2516*2^14+88)/2^20) = 40 |
| 7 | MATCH-T | code `block_compact.rs:78`, `native.rs:338-371`, `:48`; the cited `:307` is the /1 test |
| 8 | MATCH-T | `native.rs:349-353` (k = trailing_zeros(next_pow2(union.rows)), `wide_claim.rs:304` rows = a.rows + h.rows = 76, k = 7); `:307` is a test (/1 asserts [7,6,6]) |
| 9 | MATCH-T | `block_compact.rs:72-73`, `:77-78` code; `:291-292` tests: (2^15,120,120,20) /1 and (2^15,138,138,18) /2 |
| 10 | MATCH | `block_compact.rs:80` |
| 11 | MATCH | `block_compact.rs:81`; `rf/tower.rs:489` refuses unless `third.next.rows == 1` (record says :488, the `let third` line; the check is :489) MATCH-n |
| 12 | MATCH | `wide/row_fold/switch.rs:46-50`; `rf/tower.rs:33-40`; `native.rs:356-361`, `:289-291`. Derived rows re-computed: W2 33, W3 33, BASE 1 |
| 13 | MATCH-T | only tests cited (`block_compact.rs:294`, `:307`); values right (fold rounds are computed at `native.rs:353` and `native/tower.rs` row_variables) |
| 14 | MATCH | `block_compact.rs:84-85` |
| 15 | MATCH-n | `block_compact.rs:86`; `rf/tower.rs:502-505`; `wide/row_fold.rs:269-271`, `:619-621` all as claimed. `rf/bat.rs`: `draw_field` is :40-46, record's :39-45 is off by one |
| 16 | MATCH | `pb/protocol.rs:4476-4482`, `:4519-4524` |
| 17 | MATCH | `block_compact.rs:122-128`; `rf/source.rs:204-206`. Row is not exhaustive: see "missing refusals" (g) |
| 18 | MATCH | `block_compact.rs:182-215`, `ti/classify.rs:1418`. Recomputed in Python (f64, same formula, /2 W2 = 2^15, 138, 138, 18): per block 2^-104.0138, 26 blocks 2^-99.3134 |
| 19 | MATCH | `pb/wire/compact.rs:8` (MAX_TOWER = 1<<20), `:93-94` (len == 0 or > MAX_TOWER refused) |
| 20 | MATCH | `block_compact.rs:150-164` (data-rows :159, code-log :160, pads :161); `protocol.rs:4488`, `:4496`, `:156-160` |
| 21 | MATCH | `block_compact.rs:101-104`; `rf/source.rs:86-95` one Fp2 per site |
| 22 | MATCH | `pb/argument.rs:384-394` (record cites :370-395), `:4315` |
| 23 | MATCH | `pb/argument.rs:2276-2292` (prover-side extension-round branch, as the record says "prover; J4") |
| 24 | MATCH | `pb/joint_boundary.rs:9` |
| 25 | MATCH | `:10` |
| 26 | MATCH | `:11` |
| 27 | MATCH | `:12-13` |
| 28 | MATCH | `:14`; check `:55-56` |
| 29 | MATCH | `:15`; check `:250` |
| 30 | MATCH | `:16`; `:247` |
| 31 | MATCH | `:17` |
| 32 | MATCH | `:18`; `:250` |
| 33 | MATCH | `:25`; order [width_log, code_log, pads, checks] per `:243-246` |
| 34 | MATCH-T | tests only (`ti/classify_joint.rs:84-91`, `pb/joint_boundary.rs:341-345`); numbers right (re-derived by the switch rule: 33, 17, 1 rows; lanes 30, 68, 36, 2 from `native.rs:224-231`, role-dependent `physical_rows`) |
| 35 | MATCH | `wide_claim.rs:76-82`; test `joint_boundary.rs:359` |
| 36 | MATCH | `joint_boundary.rs:65-88`: label, context, scale i32 LE, nine u64 in the listed order, twelve u32, per-site five u64 with the pair inside the mask row, then the two absorbs. 9 + 12 + 54*5 = 291 |
| 37 | MATCH | `pb/wire/joint.rs:7-9` |
| 38 | MATCH | `pb/wire/joint.rs:26-36` |
| 39 | MATCH | `joint_boundary.rs:37-45` |
| 40 | MATCH | `:50` |
| 41 | MATCH | `pb/argument.rs:1893-1903`; `ti/stage_in_c.rs:258` and `:34` (SIC_QZC = 1); `ti/stage_out_c.rs:449` and `:55` (SOC_IO = 0); `pb/layout.rs:998-999` (21, 22); `pb/token_io.rs:1031-1036` also refuses if the capability's prover/verifier role disagrees with the side (not in the row; the verifier never trips it) |
| 42 | MATCH-n | `pb/argument.rs:2359-2366`: `cd` is computed at :2359, the record's range starts at :2361; `cm` :2363, `point` :2364, `record` :2366; `pb/token_io.rs:1142-1150` same |
| 43 | MATCH | `joint_boundary.rs:170-176` |
| 44 | MATCH | `:207-220` every listed condition present, none missing |
| 45 | MATCH | `:61` |
| 46 | MATCH | `:224-239` |
| 47 | MATCH | `wide_claim.rs:147-175`. `data_claim` (:122-142: empty parts, arity) and `mask_pair` (ordinal >= sites) refusals are inside it and not in the row |
| 48 | MATCH | `joint_boundary.rs:242-254` |
| 49 | MATCH | `rf/tower/joint.rs:48-58` (the code is at `rf/tower/joint.rs`, i.e. `wide/row_fold/native/tower/joint.rs`) |
| 50 | MATCH | `rf/tower/joint.rs:90-131`: order in code is root, count, per site (ordinal, value, part count, terms); child transcript absorbs key, state, counter, root, four shapes (:121-129) |
| 51 | MATCH | `rf/tower/joint.rs:226-239` |
| 52 | MATCH-n | `rf/tower/joint.rs:133-139` (record :131-138; :133 is `fn start`); it also absorbs target and mask-sum before the ε draw |
| 53 | MATCH | `rf/tower.rs:858-896`, clone at :888 |
| 54 | MATCH | `rf/source.rs:250-273` |
| 55 | MATCH-n | `rf/tower.rs:898-901` right; the parenthetical `rf/tower/joint.rs:3` is the import at :4 (:3 is blank), use at :221 (prover) and :236 (verifier) |
| 56 | MATCH-n | `pb/shape.rs`: edge log 12 is assigned at :705 (:706 only uses it); `Some(12)` / `Some(8)` at :711-712; refusal by name at :1096-1098 |
| 57 | MATCH | `pb/protocol.rs:40-43` (returns 21), `:62` (cap 21) |
| 58 | MATCH | `ti/classify_joint.rs:36-55`; re-computed 2^-104.75215 (matches test :92) |
| 59 | MATCH | `ti/classify_joint.rs:57-76`; `ti/classify.rs:1496-1498` |
| 60 | MATCH | `ti/classify_joint.rs:8` tail string identical |

## B. The acceptance steps (record rows B1-B24)

Code order re-read from `ti/classify_run.rs:898-945` and `ti/classify_joint_run.rs:16-108`; the record's 24 steps are
all there, in the code's order, and none is out of order.

| Row | Verdict | Evidence / note |
|---|---|---|
| B1 | MATCH | `classify_run.rs:900` |
| B2 | MATCH | `:901` |
| B3 | MATCH | `:902-904` |
| B4 | MATCH | `:905-907` |
| B5 | MATCH | `:908` |
| B6 | MATCH | `:910` |
| B7 | MATCH-n | the pass is `:926-934` with `once`/`passed` set up at :924-925; the record's :921-933 starts in the comment and stops one line short |
| B8 | MATCH | `:941-943` |
| B9 | MATCH | `:944-945` |
| B10 | MATCH | `classify_joint_run.rs:27-29` |
| B11 | MATCH | `:34` |
| B12 | MATCH | `:35-41`; `ti/compact_wire/joint.rs:70-100`: limit, header (J root after it), roots, M/A/H/input-token openings in that order (:84, :89-91), attachment, trailer, no trailing bytes. Two refusals in it are not listed: see (a), (b) |
| B13 | MATCH | `:42`; `joint_boundary.rs:317-321` (installed_tower, then bind_root: key :66, digest, root) |
| B14 | MATCH | `classify_joint_run.rs:43-55`; `stage_in_c.rs:496-512`, `:514-585`: closes == 1 :529, path depths :532-536, B root absent :538, stage 0 / emb digest :541-542, A, M, challenges, H :546-550, slots, M :562, A :567/570, H :573/576, endpoint :579/582, then pending/root empty :510 |
| B15 | MATCH | `:56` |
| B16 | MATCH | `:59-68`; `wire/joint.rs:99-111` also refuses trailing bytes (:107) and `limit` refuses index outside 1..=26, non-/2 layout, over wire ceiling (:72-84): see (c) |
| B17 | MATCH | `:70-79`; `protocol.rs:4445-4524`: /2 :4447, CS-8/CS-1/CS-4 :4458-4461, compact present :4476, legacy empty :4479-4482, M path depth :4487, A :4488, M :4489, β γ α :4490-4492, H :4496, slots :4502, M :4512, finish_claims :4519, tower decode :4521, `block_compact::verify` :4523, leftover :4449 |
| B18 | MATCH | `:80` |
| B19 | MATCH | `:85` |
| B20 | MATCH | `:86-92`; `compact_wire/joint.rs:118-123`; omits the "no trailing bytes" and the final ordinary segment decode, see (a), (b) |
| B21 | MATCH | `:99`, evaluated as an argument before the stage verifier runs |
| B22 | MATCH | `:93-105`; `stage_out_c.rs:741-757`, `:759-825`: no close, no B root, parts count :776; path depths :779-783; stage 27 / W digest :785-786; A, M, γ, α, H :787-792; slots; M :802; output claim :806; A :810/813; H :816/819; incoming claim :823 |
| B23 | MATCH | `:106`; `joint_boundary.rs:327-330` (`into_wide` already calls `eval_claims`, :237) |
| B24 | MATCH | `:107` |

## C. The record's "plan errors" (C1-C11)

Plan read: `docs/zkmatrix-poc/ZK60_LEAN_J_PORT_PLAN.md` (the worktree has no copy).

| Row | Verdict | Evidence |
|---|---|---|
| C1 | MATCH | plan line 15 cites `classify.rs:382`; it is inside `registered_classify_runs` (`#[cfg(test)]` at :362). Binding is `pb/run.rs:200-203` |
| C2 | MATCH | plan line 21 `:307-313` is the /1 test (`block_compact.rs:307-313`); /2 numbers :72-73, :77, :292; W2 pads 138 |
| C3 | MATCH | plan line 34 wording is a subset of `joint_boundary.rs:37-45`, `:170-176`, `:209-216` |
| C4 | MATCH | plan line 38 `protocol.rs:4448`; the check is :4449 |
| C5 | MATCH | `rf/tower/joint.rs:117`, `:119`, `:137` pass `true`; `wide/row_fold.rs:269-271`, `:619-621` |
| C6 | MATCH | `pb/argument.rs:2352-2356` (comment :2352-2353, refusal :2354-2355); commit 9dc6b6c23 dated 2026-10-31 and the string was introduced at or before it per `git log -S` |
| C7 | MATCH | `block_compact.rs:243-244` are asserts inside `#[test] b6b_is_additive...`; runtime: `shape.rs:1096-1098`, `protocol.rs:62` |
| C8 | MATCH | `classify.rs:1765-1775` is `stage_lines`; openings verified at `stage_in_c.rs:562-582`, `stage_out_c.rs:802-819` |
| C9 | MATCH | order at `joint_boundary.rs:212`, count at :225-227; statement digest then root at :85-86 after `installed_tower()?` at :318 |
| C10 | MATCH | plan row J2 quotes 2^-103.65 with `block_compact.rs:316-317`; that is the /1 tower. Python: /1 2^-103.6534 per block, 2^-98.9530 over 26; /2 2^-104.0138 and 2^-99.3134 |
| C11 | MATCH | `native.rs`/`classify_joint.rs:46-50`: K = width + pads, e = floor((N-K)/2); 2e + K <= N follows |

"Checked and right" list (record lines 167-171): line counts 320 / 404 / 250 / 124 / 94 are exact
(`block_compact.rs`, `joint_boundary.rs`, `classify_joint_run.rs`, `compact_wire/joint.rs`, `classify_joint.rs`).

## Missing refusals (not in B1-B24; none changes the order of the 24 steps)

(a) `ti/compact_wire/joint.rs:15-20` `joint_openings` geometry refusal (total, magic, `has_b_root`, index, close count) and
   `:34-35` prefix-size refusals; B12 cites :15-37 but does not say it, B20 does not cite it.
(b) `ti/compact_wire/joint.rs:98` calls the ordinary `StageSegGeom::decode` on the rebuilt segment (`pb/token_io.rs:1503-1558`):
   exact length, magic, binding, total, index, start tag, trailing bytes, then `validate` (:1432-1458: slot count,
   argument shapes, B-root/close parts, mask-opening and A/H/close opening shapes). Applies to B12 and B20.
(c) `wire/joint.rs:107` "trailing joint classifier block bytes" and `BlockFrame::limit` (:72-84: index 1..=26, `revision2`,
   wire ceiling) are not in B16 (it lists `validates` only).
(d) The degenerate terminal-challenge refusal inside every slot, `pb/argument.rs:2354-2355` and `pb/token_io.rs:1137-1138`,
   is not itemised in B14/B17/B22 (the record mentions it only in C6).
(e) `stage_in_c.rs:552` `b_spec.mask_row(0)?` and `stage_out_c.rs:793` `mask_row(1)?`; `protocol::check_opening` on A and H
   (`stage_in_c.rs:567`, `:573`; `stage_out_c.rs:810`, `:816`) and `check_token_endpoint_opening` (`stage_in_c.rs:579`) are
   inside "A", "H", "endpoint" of B14/B22 but not separately named.
(f) `protocol.rs:4487` mask path depth is inside "pre-checks" of B17 (the Lean `BlockSteps.pre` doc does name it).
(g) `rf/source.rs:97-` `SourceSchedule::eval_claims` (site count, canonical values, part-count shape) and
   `wide_claim.rs:122-142` `data_claim` refusals are inside "source claims" (row 17, `J.BlockSteps.sourceClaims`) but not listed.

None of (a)-(g) is a step the Lean omits as a component: each sits inside a Lean component that returns `none` exactly when the Rust errs
(`decodeIn`, `decodeOut`, `decodeFrame`, `slots`, `pre`, `sourceClaims`). They matter for J2/J5 when those components are opened.

## Lean

### `JRunAccept.lean` `J.accept` order vs the code: SAME ORDER

Entry: rulings, tier, floor, counts, NTT, tables, pre-header stage check (not for Legacy), transcript, binding, isJoint
(= `classify_run.rs:900-945`). Joint: geometry, `boundary_spec(0)`, decode in, `installed_tower`, key check, bind root
(`VerifierRun::begin`), IN-C, leftover check, trailer 0, then per block (load, statement check unless passed, layout,
frame decode, stage absorbs, `verify_core_joint`: /2, pre-checks, A absorb, M, challenges, H absorb, slots, M verify,
finish claims, tower decode, source claims, tower verify, leftover, trailer), then wire, decode out, `boundary_spec(l)`,
OUT-C, leftover, census finish, `eval_claims`, J's tower, final trailer. This is the order of
`classify_joint_run.rs:27-107` and `protocol.rs:4445-4524`.
The two modelling moves the header states (census pushes and leftover checks right after the producing component) change
only when a refusal fires inside a stage, not whether the run is accepted, because every refusal returns an error and the
pushes touch no transcript. Doc nits: `Entry.legacyStack` says `:924` (the Legacy test is :926), `RunSteps.passed`
cites `:921-933` (:924-934).

### `JGeom.lean` and `B6bTowerGeom.lean` constants vs the record: ALL EQUAL

JGeom: blocks 26, planes 27, sites 54, widthLog 19, width 2^19, logicalRows 28, physicalRows 30, sourcePads 275,
sourceCodeLog 20, foldRounds 5, destinations [(14,18,120,120), (10,14,120,120), (11,15,120,120)], segments 28, outIndex 27;
`w2` 2^14/120/120/18, 33 rows, 6 rounds; `w3` 2^10/120/120/14, 17 rows, 5 rounds; `base` 2^11/120/120/15, 1 row;
`tower.foldRounds = [5, 6, 5]`; the three tower rows re-derived by the switch rule from J (28 rows, 5 fold rounds): 33, 17, 1.
B6bTowerGeom: `firstRungV2` 2^20/275/275/21, 76 rows, 7 rounds; `w2V2` 2^15/138/138/18, 33 rows, 6; `w3V2` 1024/120/120/15, 33 rows, 6;
`baseV2` 2048/120/120/16, 1 row; `blockSourcesV2` [36, 40]; `allowZero := true` for both; `allowance` is the Rust formula
(2*(A+W2+W3) + BASE + (sum rounds*2^depth + 2^depth_BASE + 4096)/p^2).

## Summary

Record rows checked: 60 (A) + 24 (B) + 11 (C) = 95.
MATCH 95 in all: 83 plain, 5 MATCH-T (rows 7, 8, 9, 13, 34: test lines cited, values right), 7 MATCH-n (rows 11, 15, 42, 52, 55, 56, B7: line-range nits).
MISMATCH 0; WRONG-CITATION 0.
Missing refusals: (a)-(g) above, all sub-refusals inside components; no whole step is missing; order of the 24 steps is the code's.
Lean order verdict: same order. Lean constants: all equal to the record.
