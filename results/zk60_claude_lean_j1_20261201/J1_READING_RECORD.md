# J1: J's reading record (profile `w16b6j-dev-v1`)

Claude (lane J1 of `docs/zkmatrix-poc/ZK60_LEAN_J_PORT_PLAN.md`), 2026-12-01, written from about 22:05 UTC (clock
read 22:10 UTC). Base commit 974aab818 (branch `claude/lean-j1`). I read every line cited below myself; the plan's
citations were the starting point. Nothing in the Rust was changed.

Paths: Rust relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`, `ti/` = `pb/token_io/`,
`rf/` = `wide/row_fold/native/`. Lean relative to `formal/ZK60Formal/`: `B6bTowerGeom.lean` (G),
`B6bTowerIface.lean` (I), `JGeom.lean` (J), `JRunAccept.lean` (A). Lean names drop the `ZK60.` prefix: `B6b.x` is
`ZK60.B6b.x`, `J.x` is `ZK60.J.x`. "abstract" means the Lean has the step as a component with this documentation,
not as a model.

Labels: every value is COUNTED (read at the line given) unless marked DERIVED (my arithmetic on counted values).

## A. Constants and checks that J adds or changes against W16R2

### A1. The run profile and the block shape

| # | Item | Rust | Value / condition as the code has it | Lean |
|---|---|---|---|---|
| 1 | J's run profile | `pb/run.rs:191` | `"hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1"` | (not modelled; `J.Entry.isJoint`) |
| 2 | Run profile → block shape | `pb/run.rs:200-203` | J and /2 both name `W16B6B_SHIELD_T128_H24_V2` | — |
| 3 | `is_joint` | `ti/classify.rs:1895-1897` | `profile() == RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV` | `J.Entry.isJoint` |
| 4 | /2 test | `pb/block_compact.rs:46` | `sh.profile == W16B6B_SHIELD_T128_H24_V2` | `J.BlockSteps.revision2` |

### A2. The block tower (plan item 1; replaces `check_opening` + `verify_zk_tagged` on A and H)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 5 | Fixed layout check | `pb/block_compact.rs:56-62` | `SourceSchedule::new(log_cols, data_rows, site_rows/2, 20)` for A, H; refused unless `(a_mask_base, h_mask_base, m_rows) = (2280, 2516, 50)` and A, H have `(36, 40)` rows | `B6b.blockSourcesV2`, `B6b.blockSourcesV2_eq`; the check in `J.BlockSteps.sourceClaims` |
| 6 | A/H rows from the layout | `wide/wide_claim.rs:48-58`; `pb/block_compact.rs:187-188` | `rows = ⌈(message_words + 2·sites)/2^width_log⌉`; A: `2280·2^14` words, 111 sites; H: `2516·2^14`, 44 | `B6b.layoutRows`; DERIVED 36, 40 (`blockSourcesV2_eq`) |
| 7 | First rung (source) | `pb/block_compact.rs:78`; `wide/row_fold/native.rs:338-370` | `Geometry::from_layouts(union, policy(275), 21, 1<<15, policy(w2_checks), w2_code_log)`; width `2^20`; `policy(q)` sets pads = checks = q (`:48`) | `B6b.firstRungV2` (MARKED D89) |
| 8 | First fold rounds | `wide/row_fold/native.rs:349-353`; test `pb/block_compact.rs:307` | `k = trailing_zeros(next_pow2(76))` = 7 | `B6b.rowVars`, `firstRungV2.foldRounds` |
| 9 | W2, /2 | `pb/block_compact.rs:72-73`, `:77-78`; test `:291-292` | width `2^15`, pads = checks = 138, code log 18 (/1: 120, 120, 20) | `B6b.w2V2` |
| 10 | W3 | `pb/block_compact.rs:80` | width 1024, `policy(120)`, code log 15 | `B6b.w3V2` |
| 11 | BASE | `pb/block_compact.rs:81`; `rf/tower.rs:488` | width 2048, `policy(120)`, code log 16; exactly 1 row | `B6b.baseV2` |
| 12 | Next rung's rows | `wide/row_fold/switch.rs:46-50`; `rf/tower.rs:33-40`; `native.rs:356-361` | `⌈(src_width + src_pads + aux)/next_width⌉`, `aux = fold_mask_words + src_pads`, `fold_mask_words = 1 + 2·row_variables` | `B6b.switchRows`, `B6b.foldMaskWords`, `B6b.Rung.nextRows`; DERIVED W2 33, W3 33, BASE 1 (`blockTowerV2_consistent`) |
| 13 | Fold rounds, /1 = /2 | test `pb/block_compact.rs:294`, `:307` | `[7, 6, 6]` | `B6b.blockTowerV2_foldRounds` |
| 14 | A and H same code | `pb/block_compact.rs:84-85` | `(width, pads, checks, depth)` of A equals H's, else refused | one `first` rung in `B6b.TowerGeom` |
| 15 | Zero draws, /2 | `pb/block_compact.rs:86`; `rf/tower.rs:502-505`; `rf/bat.rs:39-45`; `wide/row_fold.rs:269-271`, `:619-621` | `tower.allow_zero_draws()` iff /2; `draw_field` refuses a zero draw only when `!allow_zero`; same for a zero claim weight and a zero ε | `B6b.TowerGeom.allowZero` (= true in both instances) |
| 16 | The tower replaces the legacy A/H openings | `pb/protocol.rs:4476-4482`, `:4519-4524` | a compact opening exactly at a B6b profile; the legacy A/H openings must then be empty (no group vectors, proximity or columns); after `M`, `wire(lay)?.decode(...)` then `block_compact::verify`, then return | `J.BlockSteps.pre`, `.towerDecode`, `B6b.towerVerify` in `J.blockStep` |
| 17 | Source claims | `pb/block_compact.rs:122-128`; `rf/source.rs:197-230` | `hc.split_last()` gives the trailing LogUp identity; refused unless its value is 0 and every part has an empty point | `J.BlockSteps.sourceClaims` |
| 18 | Per-block allowance | `pb/block_compact.rs:182-215`; `ti/classify.rs:1418` | `classifier_tower_error`: /2 uses `tower_error_of(tower_at(..., true))`: `2·(miss_A + miss_W2 + miss_W3) + miss_BASE + (Σ rounds·2^depth + 2^depth_BASE + 4096)/p²`, `miss = (1 − (e+1)/N)^t`, `e = ⌊(N − width − pads)/2⌋` | `B6b.TowerGeom.allowance`; DERIVED /2 per block 2^-104.014 (see C10) |
| 19 | Wire bound | `pb/wire/compact.rs:8`, `:93-94` | the tower bytes are 1 to `2^20` | in `J.RunSteps.decodeFrame` |

### A3. Source roots (plan item 2)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 20 | `absorb_source` at /2 | `pb/block_compact.rs:150-164`, called `pb/protocol.rs:4488` (A), `:4496` (H) | `absorb_root(label, root, physical_lanes, log2(width))` (= `absorb(label, root)`, `"rows"`, `"log-cols"`, `pb/protocol.rs:156-160`), then `b6b-source-data-rows` = logical rows, `b6b-source-code-log` = depth, `b6b-source-pads` = pads | `J.BlockSteps.absorbA`, `.absorbH` |

### A4. Compact slot masks (plan item 3)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 21 | Mask rows dropped in /2 | `pb/block_compact.rs:101-104` | `data.truncate(mask_base·n)`; `prepare_data_and_site_masks` returns one Fp2 per site | — (prover; J4) |
| 22 | Consume once | `pb/argument.rs:370-395` | `consume(row)`: `row − first_row` even, pair `(row − first_row)/2` exists, not used before; `finish`: every pair used (`:4315`) | — (prover; J4) |
| 23 | Use at the tail | `pb/argument.rs:2276-2292` | joint: an IO table takes `io.take(lane)` (J's pair); A/H tables consume their compact scalar; others evaluate their mask row | — (prover; J4) |

The verifier never reads these masks: its A/H terminal claims are `build_claim` as before (`pb/argument.rs:2367-2369`).

### A5. J's commitment (plan item 4)

| # | Item | Rust | Value | Lean |
|---|---|---|---|---|
| 24 | `BLOCKS` | `pb/joint_boundary.rs:9` | 26 | `J.blocks` |
| 25 | `PLANES` | `:10` | `BLOCKS + 1` = 27 | `J.planes`, `J.planes_eq` |
| 26 | `SITES` | `:11` | `2·PLANES` = 54 | `J.sites`, `J.sites_eq` |
| 27 | `WIDTH_LOG`, `WIDTH` | `:12-13` | 19, `2^19` | `J.widthLog`, `J.width` |
| 28 | `LOGICAL_ROWS` | `:14` | `PLANES + 1` = 28; checked against `Layout::new(19, 27·2^19, 54).rows()` at `:55-56` | `J.logicalRows`, `J.layoutRows_eq` |
| 29 | `PHYSICAL_ROWS` | `:15` | `LOGICAL_ROWS + 2` = 30; checked at `:250` | `J.physicalRows` |
| 30 | `SOURCE_PADS` | `:16` | 275 (pads and checks, `:247`) | `J.sourcePads`, `J.sourceRung` (MARKED D89) |
| 31 | `SOURCE_CODE_LOG` | `:17` | 20 | `J.sourceCodeLog` |
| 32 | `FOLD_ROUNDS` | `:18` | 5; installed fold rounds checked `== [5, 6, 5]` at `:250` | `J.foldRounds`, `J.tower_foldRounds` |
| 33 | `DESTINATIONS` | `:25` | `[[14,18,120,120],[10,14,120,120],[11,15,120,120]]` = `[width_log, code_log, pads, checks]` of W2, W3, BASE (`:243-246`) | `J.destinations`, `J.w2`, `J.w3`, `J.base`, `J.tower_destinations` |
| 34 | J's rows per rung | test `ti/classify_joint.rs:84-91`; test `pb/joint_boundary.rs:341-345` | J 28 rows / 30 lanes; W2 33 / 68; W3 17 / 36; W4 1 / 2; depths `[20, 18, 14, 15]`; checks `[275, 120, 120, 120]` | `J.tower`, `J.tower_consistent` (rows DERIVED by the switch rule; lanes not modelled) |
| 35 | Mask pair | `wide/wide_claim.rs:76-82`; test `pb/joint_boundary.rs:359` | site `s` → words `PLANES·WIDTH + 2s`, `+ 1` (row 27) | `J.maskPair`, `J.maskPair_row` |
| 36 | Statement digest | `pb/joint_boundary.rs:65-88` | refused if the transcript has no profile key (`:66`); BLAKE3 of `"zk60-joint-classifier-boundary-layout-draft/1"`, context (the run's binding digest), `scale` (`i32` LE), the nine constants as `u64` in the order `BLOCKS, PLANES, SITES, WIDTH_LOG, LOGICAL_ROWS, PHYSICAL_ROWS, SOURCE_PADS, SOURCE_CODE_LOG, FOLD_ROUNDS`, the twelve destination numbers as `u32`, per site `[ord, row, ord mod 2, 2·ord, 2·ord+1]` as `u64` (the pair WITHIN the mask row); then `absorb("joint-boundary-statement", digest)`, `absorb("joint-boundary-root", root)` | `J.layoutConstants`, `J.layoutDestinations`, `J.layoutSiteWords`, `J.layoutWords_length` (291 numbers); hash and absorbs: `J.RunSteps.keyed`, `.bindRoot` |
| 37 | Run segments | `pb/wire/joint.rs:7-9` | `MAGIC = "HLB6JR01"`, `TOTAL = BLOCKS + 2` = 28, `OUT_INDEX = TOTAL − 1` = 27 | `J.segments`, `J.outIndex` |
| 38 | Frame header | `pb/wire/joint.rs:26-36` | index `< TOTAL`; `MAGIC ‖ binding ‖ TOTAL (u64) ‖ index (u64) ‖ start tag` must match | in `J.RunSteps.decodeIn`, `.decodeFrame`, `.decodeOut` |

### A6. The census (plan item 5)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 39 | Site schedule | `pb/joint_boundary.rs:37-45` | `(InC, Out) → 0`; `(Block k, In) → 2k+1` and `(Block k, Out) → 2(k+1)` if `k < BLOCKS`; `(OutC, In) → SITES − 1`; all else refused | `J.Stage.site`, `J.siteSchedule`, `J.siteSchedule_sites` |
| 40 | Site row | `:50` | `ord / 2` | `J.siteRow` |
| 41 | Which slot records | `pb/argument.rs:1893-1903`; `ti/stage_in_c.rs:258`; `ti/stage_out_c.rs:449`; `pb/token_io.rs:1031-1036` | block: slot `SC_IO_IN` = 21 → In, `SC_IO_OUT` = 22 → Out (`pb/layout.rs:998-999`); IN-C: `SIC_QZC` = 1 → Out (`ti/stage_in_c.rs:34`); OUT-C: `SOC_IO` = 0 → In (`ti/stage_out_c.rs:55`); refused unless exactly one private table of the lane and none of the other lane | inside `J.BlockSteps.slots`, `J.StageSteps.inC`, `.outC` (they return the records) |
| 42 | What is recorded | `pb/argument.rs:2361-2366`; `pb/token_io.rs:1146-1150` | `cd = Π(1 − e)`, `cm = e[ext_round]·Π_{later}(1 − e)`, `point`, value = the terminal | `J.TermClaim` |
| 43 | `record` | `pb/joint_boundary.rs:170-176` | refused unless exactly ONE slice; `log` must fit `u32`; `coef = coefficient·cd` | `J.record` |
| 44 | `push` | `:207-220` | refused unless the stage/lane is on the schedule, `1 << log_size` exists and `≤ WIDTH`, site = `next`, `column % span = 0`, `column ≤ WIDTH − span`, `point.len() = log_size`, `cm` canonical and nonzero, coefficient, value and every point coordinate canonical | `J.SiteClaimOk`, `J.censusPush`, `J.pushAll`, `J.CensusOk` |
| 45 | `canonical` | `:61` | `c0 < P ∧ c1 < P` on the raw limbs | `J.canonical`, `J.Word2` |
| 46 | `into_wide` | `:224-239` | refused unless `next == SITES` and every record present; part offset `row(site)·WIDTH + column`; mask coefficient `cm` | `J.censusFinish`, `J.wideOffset`; the rest `J.RunSteps.evalClaims` |
| 47 | `eval_claims` | `wide/wide_claim.rs:147-175` | exactly `eval_sites` sites, each ordinal once, `cm` canonical and nonzero; adds the terms `(mask_re, cm)` and `(mask_im, cm·U)` | `J.RunSteps.evalClaims` (abstract) |

### A7. The final opening, the nested transcript, the zero draws (plan items 6-8)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 48 | J's tower | `pb/joint_boundary.rs:242-254` | `JointTower::new(layout, PadPolicy{275, 275}, 20, W2, W3, W4)`; refused unless 30 source lanes and fold rounds `[5, 6, 5]` | `J.tower`, `J.RunSteps.towerOk` |
| 49 | `JointTower::new` | `rf/tower/joint.rs:48-58` | refused unless `eval_sites ≠ 0`, source rows ≥ 2, `fold_mask_words ≤ width`, and the last rung has 1 row | `B6b.TowerGeom.consistent` (rows, BASE) |
| 50 | J's bind | `rf/tower/joint.rs:90-129` | profile key required; `sites.len() == eval_sites`; each claim's layout and `kind == Site(ordinal)`; values canonical; absorbs root, count, each site's ordinal, value, terms; one weight per site with zero ALLOWED (`:117`, `:119`); child transcript `new_tagged("hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1")` absorbs the profile key, the clone's state and counter, the root and the four shapes (`:120-128`) | `B6b.TowerIface.bind` |
| 51 | J's `verify_attached` | `rf/tower/joint.rs:226-239` | clone the outer transcript (`CallerState`), bind, replay the first rung, W2→W3, W3→W4, BASE, absorb the terminal into the clone, replace the outer transcript | `B6b.TowerIface.verify`, `B6b.jointVerify` |
| 52 | J's first-fold ε | `rf/tower/joint.rs:131-138` | mask sum canonical; ε drawn with zero allowed | in `B6b.TowerIface.rungs` (abstract) |
| 53 | Block tower `verify_attached` | `rf/tower.rs:858-896` | clone (`:888`), `bind_with_zero_policy`, `verify_inner_with`, absorb the terminal, replace | `B6b.TowerIface.verify`, `B6b.towerVerify` |
| 54 | Block bind | `rf/source.rs:250-271` | profile key; absorbs A root, H root, A values, H values; weights; child `new_tagged("b6b-source-bat-outer-anchor")` absorbs the key, the state and the counter | `B6b.TowerIface.bind` |
| 55 | Terminal absorb | `rf/tower.rs:898-901` | `absorb("b6b-checked-tower-terminal", state)`, `absorb_u64("b6b-checked-tower-draws", counter)` (J reuses it, `rf/tower/joint.rs:3`, `:236`) | `B6b.TowerIface.absorbTerminal` |

### A8. Endpoint geometry and accounting (plan items 9-10)

| # | Item | Rust | Value / condition | Lean |
|---|---|---|---|---|
| 56 | Endpoint edge | `pb/shape.rs:706`, `:711-712`; `:1096-1098` | B6b: edge log 12, endpoint rate 1/8; a W16R2 profile at any other `(e_log_n, e_rate)` is refused by name | (not modelled) |
| 57 | NTT | `pb/protocol.rs:40-43`, `:62` | B6b: table `2^21`; ceiling 21 | `J.Entry.fitsNtt` |
| 58 | J's allowance | `ti/classify_joint.rs:36-55` | the same formula as #18 on J's shapes, weights `[2, 2, 2, 1]`, rounds `[5, 6, 5, 1]`; test: 2^-104.752 (`:92`) | `B6b.TowerGeom.allowance` on `J.tower` |
| 59 | J's accounting | `ti/classify_joint.rs:57-76`; called `ti/classify.rs:1496-1498` | refused unless `blocks == 26`, `openings == 7 + 26 + 27`, `block_regime_openings == 27`; adds J's allowance to omitted and total; refused unless floor == 97 and `openings − 27 == 33` | `J.Entry.floorBits` (the number only) |
| 60 | Accounting words | `ti/classify_joint.rs:8` | `…with-27-boundary-openings-at-the-unique-decoding-radius-d59-charged-though-replaced-plus-one-joint-boundary-tower-delta-half-bound-padded-dimension-33-openings-on-wire` | — |

## B. The acceptance steps, in order (`ti/classify_run.rs:898-945`, then `ti/classify_joint_run.rs:16-108`)

| # | Step | Rust | Lean (in `J.accept` / `J.blockStep`) |
|---|---|---|---|
| B1 | rulings built | `ti/classify_run.rs:900` | `guard E.rulingsBuilt` |
| B2 | tier | `:901` | `guard E.tierOk` |
| B3 | whole-run floor ≥ policy minimum | `:902-904` | `guard (E.minBits ≤ E.floorBits)` |
| B4 | `blocks.count() == l`, `segments.len() == l + 2` | `:905-907` | `guard (E.blockCount = l ∧ …)` |
| B5 | NTT ceiling | `:908` | `guard E.fitsNtt` |
| B6 | tables bound | `:910` | `guard E.tablesOk` |
| B7 | pre-header pass: every block loaded and `stage_block_is_the_statements` (unless the Legacy stack); `passed[k]` set when A26 verify-once and the source is resident | `:921-933` | `if !E.legacyStack then for k …` ; `R.passed` |
| B8 | NTT tables, `st.transcript()?`, binding = `tr.state()` | `:941-943` | `let tr ← E.transcript`; `R.state tr` |
| B9 | dispatch | `:944-945` | `guard E.isJoint` |
| B10 | J's geometry | `ti/classify_joint_run.rs:27-29` | `guard (segs.length = segments ∧ l = blocks)` |
| B11 | `boundary_spec(0)?` | `:34` | `guard R.boundary0` |
| B12 | `decode_joint_in`: limit, header, J root (32 bytes) after the header, A/H/M roots, the M, A, H and input-token openings, trailer, no trailing bytes | `:35-41`; `ti/compact_wire/joint.rs:15-37`, `:70-111` | `R.decodeIn` |
| B13 | `VerifierRun::begin`: `installed_tower()?`, then `bind_root` (key check, statement digest, root) | `:42`; `pb/joint_boundary.rs:317-321` | `guard R.towerOk`; `guard (R.keyed tr)`; `R.bindRoot` |
| B14 | `stage_in_c::verify_joint`: one close; path depths; refused if a B root is present; `pb-run-stage` 0, `pb-run-block` emb digest; A root, M, challenges, H root; slots (QZC → census site 0); M; A; H; the input token endpoint; then `oc` and the root must be empty/absent | `:43-55`; `ti/stage_in_c.rs:496-512`, `:514-585` | `I.inC`; `pushAll [] .inC`; `guard (pending.isEmpty && bRoot.isNone)` |
| B15 | trailer 0 | `:56` | `guard (R.pos tr = end0)` |
| B16 | per block `k` (26): load; statement check unless `passed[k]`; `block_layout(k)?`; `BlockFrame::decode` (limit, header, A/H/M roots, slots, M opening, tower bytes, end tag, `validates`); `pb-run-stage` `k+1`, `pb-run-block` digest | `:59-68`; `pb/wire/joint.rs:61-111` | `J.blockStep`: `R.load`, `R.stageOk`, `R.layoutOk`, `R.decodeFrame`, `R.absorbStage` |
| B17 | `verify_core_joint`: /2; pre-checks; A source; M; β, γ, α; H source; slots (21 → site 2k+1, 22 → site 2k+2); M; `finish_claims`; tower decode; source claims; tower; then refused if any sequential IO claim remains | `:70-79`; `pb/protocol.rs:4445-4524` | `B.revision2` … `towerVerify BT …`; `guard (ic.isEmpty && oc.isEmpty)` |
| B18 | trailer `k+1` | `:80` | `guard (R.pos tr = fin)` |
| B19 | `JointWire::new(&installed_tower()?)` | `:85` | `guard R.towerOk`; `guard R.wireOk` |
| B20 | `decode_joint_out`: limit with J's wire length, header, roots, the M, A, H openings, J's proof (`wire.encoded_len()` bytes), trailer | `:86-92`; `ti/compact_wire/joint.rs:70-100`, `:118-123` | `R.decodeOut` |
| B21 | `boundary_spec(l)?` | `:99` | `guard R.boundaryL` |
| B22 | `stage_out_c::verify_joint`: refused unless no close and no B root; path depths; `pb-run-stage` 27, `pb-run-block` W digest; A, M, γ, α, H; slots (IO → site 53); M; refused if an output-endpoint claim; A; H; refused if any incoming-endpoint claim | `:93-105`; `ti/stage_out_c.rs:741-757`, `:759-825` | `I.outC`; `pushAll c .outC`; `guard ic.isEmpty` |
| B23 | `run.finish`: `into_wide` (54 sites in), `eval_claims`, `verify_attached` | `:106`; `pb/joint_boundary.rs:327-330` | `censusFinish`, `R.evalClaims`, `jointVerify JT …` |
| B24 | final trailer | `:107` | `guard (R.pos tr = endO)` |

Modelling steps (stated in `JRunAccept.lean`'s header): the census pushes and two leftover checks are made right after
the component that produces them rather than inside it; a push returns no data, so the verdict is the same.

## C. Where the plan is wrong or imprecise

| # | Plan text | Finding |
|---|---|---|
| C1 | §1: "over the block shape W16B6B /2 (`token_io/classify.rs:382`)" | `classify.rs:382` is inside `registered_classify_runs`, a `#[cfg(test)]` registry list. The binding the verifier uses is `pb/run.rs:200-203` (`w16r2_dev_classify_block`). |
| C2 | Item 1: "W3 (1024, 120, 2^15) and BASE (2048, 120, 2^16) (`:75-87`, `:307-313`)" | `:307-313` is the /1 test (W2 120 checks, code `2^20`). The /2 W2 numbers are at `:72-73`, `:77`, test `:292`. W2's pads are 138 too, not only its checks. |
| C3 | Item 5: "The census refuses an out-of-order site, an unaligned span, a non-canonical word or `cm = 0`" | Incomplete. It also refuses an off-schedule stage/lane (`:37-45`), a span over `WIDTH`, a span crossing the plane's end (`column > WIDTH − span`), a point whose length is not `log_size`; `record` refuses more than one slice and a log over `u32` (`:170-176`). |
| C4 | Item 6: "The verifier refuses any leftover sequential claim (`pb/protocol.rs:4448`" | The check is `:4449`. |
| C5 | Item 8: "/2 allows zero BAT weights" | Also J's tower ALWAYS allows zero draws (`rf/tower/joint.rs:117`, `:119`, `:137`), independent of the block flag; and in /2 the fold's zero-ε and zero-weight refusals (`wide/row_fold.rs:269-271`, `:619-621`) are off as well. |
| C6 | §2, honest-prover row: "New refusal sites: degenerate challenge" | At J (/2 towers) the towers' degenerate-draw refusals are OFF (C5). The one degenerate refusal on J's path, the terminal-challenge one (`pb/argument.rs:2353-2356`), dates from 2026-10-31 (commit 9dc6b6c23), before J. |
| C7 | Item 9: "asserted at `pb/block_compact.rs:243-244`" | Those are assertions in a `#[test]`. The runtime refusal is `pb/shape.rs:1096-1098` (and the NTT ceiling `pb/protocol.rs:62`). |
| C8 | Item 11: "IN-C and OUT-C keep their legacy M/A/H openings (`classify.rs:1769-1830`)" | Those lines build the statement's description strings (`stage_lines`). The openings are verified at `ti/stage_in_c.rs:562-582` and `ti/stage_out_c.rs:802-819`. The conclusion is right. |
| C9 | §3: "`run.finish`: the census is complete (54 sites, in order)" | Order is enforced at each push (`:212`), not at the finish; the finish checks the count (`:225-227`). §3 also omits B10 (geometry), B15 (IN-C's trailer), the per-block statement check (B16), the wire construction (B19) and `boundary_spec(l)?` (B21). `VerifierRun::begin` absorbs the statement digest BEFORE the root, after `installed_tower()?`. |
| C10 | §4, J2's acceptance: "the per-block sum is ≤ the accounting's 2^-103.65 (`pb/block_compact.rs:316-317`)" | 2^-103.6534 is the /1 tower (`tower_error()`, W2 120 checks, code `2^20`). J's blocks are /2, whose accounting uses `classifier_tower_error` = `tower_error_of(/2)` (`pb/block_compact.rs:184-189`, `ti/classify.rs:1418`). DERIVED by replicating `tower_error_of` with the /2 W2: 2^-104.0138 per block, 2^-99.3134 over 26. J2's target should be the /2 figure; the /1 bound remains a valid but looser target. |
| C11 | §3, Statement 1: the extractor decodes "each tower's source matrix (close case at δ/2)" | A wording note for J2: the Rust's `K = width + pads` is the code's DIMENSION, while `rs_proximity_half` takes a DEGREE bound; J2 instantiates it at `K − 1`, so `2e + K ≤ N` holds for every rung by the floor in `e`. |

Checked and right: items 2, 4, 7 and 10, the line counts of §1's five Rust files (320, 404, 250, 124, 94), the
profile string at `run.rs:191`, `joint_boundary.rs:9-25`, `:65-88`, `:207-220`, `rf/tower/joint.rs:226-239`,
`rf/tower.rs:878-901`, `rf/source.rs:251-271` (the function starts at `:250`), `rf/bat.rs:40-42` (inside `:39-45`),
`pb/argument.rs:370-394`, `:1891-1902`, `:2276-2284`, `:2365-2366`, `ti/stage_in_c.rs:258`, `:510`,
`ti/stage_out_c.rs:449`, `:823`, `ti/classify_joint.rs:8`, `ti/classify.rs:1496-1498`, `classify_joint_run.rs:27`.

## D. Limits of this reading

- Not read: the rungs' internals (`replay_first`, `Transition::replay`, `verify_base`, `prove_prebound`/
  `replay_prebound`), the wire decoders `TowerWire`/`JointWire` (`multiproof/src/wide/`), `Layout::eval_claims`'s
  `data_claim`, the stages' slot definitions. They are abstract components here; J2, J4 and J5 read them.
- `J.CensusOk` (a predicate on the whole push sequence) and `J.censusPush`/`J.censusFinish` (the executable form used in
  `J.accept`) are both defined; the lemma that they agree is not proved here (J4).
- Physical lanes (`Shape::physical_lanes`) are recorded in the table, not modelled.
- Not checked by a second reader yet (the plan's acceptance for J1).
