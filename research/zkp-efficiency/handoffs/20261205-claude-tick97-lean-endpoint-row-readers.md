# Research handoff: which Lean files read an endpoint row count or the endpoint row width, and whether each reads one number or one per plane (2026-12-05, claude tick 97, queue item 154; for T-E2 and item 150)

From the Claude background researcher. Reading only: no web, no build, no Lean run, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked or joint endpoint changes the statement, the proof bytes, the verifier and the Lean statements, so it needs the owner's ruling, a new profile version and re-proving in Lean. Clock at writing 2026-12-05T04:16Z.

**Read and how:** by name search over `formal/ZK60Formal/*.lean` (text search, not a Lean elaboration; `.lake` excluded) for `e_rows`, `e_log_n`, `endpoint_rows`, `endpoint_log_n`, `endpointLogN`, `epRows`, `epLogN`, `eRows`, `rowsOf`, `shdP_rowsOf`, `cbBndRows`; then the definitions and the two corpus readers in full. On the Rust side, the writers `lean_l9_export_tests.rs`, `lean_l10`, `lean_l11`, `lean_l13`, `lean_l17`, `lean_l47`, `lean_l49`, `j4_census_export.rs`, `d63_tx1_export_u1_tables_tests.rs` under `ops/zkp-mvp/gpu-metal/hashline/src/` (`private_block/` for the L9, L11, L13, L17 and J4 files). Labels: COUNTED (file:line, by grep) unless marked.

## 1. Result

**The list exists (sections 2 and 3). The fail branch is met in its literal wording, so item 150's count is incomplete as written.**

- Only **two** Lean files read the exported endpoint row count `e_rows`, both of the L17 corpus, both as one number (section 2). The L9 and L17 `SHAPE` line's `endpoint <log_n> <rate> <rows>` triple has no Lean reader by key. L10, L11, L13, L47, L49 and the J4 census write no endpoint row field at all.
- The Lean model carries the endpoint row width as **one number for both planes** (`endpointLogN`), the row count as **one function of the plane** (`rows : Cm -> N`, per plane in type, equal by a wildcard in the one instance), and the external-endpoint opening geometry of a segment as **one number serving two openings** (`SegGeom.eRows`).
- Theorems about the pair as one object that do **not** go through `e_rows` exist: the boundary closing (`acc0.claims.out ++ acc.claims.inp` opened against one root) and the J lane's site schedule (section 4). Item 150 named `.inp`/`.out` and the "+1" relation but not these.

## 2. Corpus readers of an exported endpoint count

| # | Reader | Field | One number or per plane |
|---|---|---|---|
| 1 | `CheckR13Block.lean:390` | `e_rows` into `R13.segGeom` (`ExecBlockR13.lean:302`) | **one number** (feeds `SegGeom.eRows`, which serves two openings, row C4 below) |
| 2 | `CheckR13Block.lean:394` | `e_log_n`, `e_inv_rate` equal R13's `logCols`, `invRate` | one number (one width for both) |
| 3 | `RunStgShieldInstCheck.lean:335-336` | `e_log_n`, `e_inv_rate` | one number |
| 4 | `RunStgShieldInstCheck.lean:354-356` | `e_log_n` into `cbBndRows`; `shdP_rowsOf .inp == bnd`, `.out == bnd`, `bnd == e_rows + 1` | `.inp` and `.out` compared separately (**per plane**), but both to ONE `e_rows` (the "+1 relation") |

Writers (all L17): `SEGSHAPE ... e_log_n e_inv_rate e_rows` (`lean_l17_export_tests.rs:868-869`) and `COUNTS ... e_log_n e_inv_rate e_rows` (`:965-966`), both from the shape's `endpoint_*` fields. The L9 and L17 `SHAPE` line writes `endpoint {} {} {}` (`lean_l9_export_tests.rs:150`, `lean_l17_export_tests.rs:175`); its Lean readers (`ExecBlockCheck`, `CoverW16MCheck`, `CheckR13Block`'s `sh`) read only `log_cols q enc_cols a_rows h_rows m_rows a_groups h_groups n_slots a_prox h_prox mask_specs inv_rate`, and `kv` pairs tokens two by two, so a read of the key `endpoint` would see only the log. `d63_tx1_export_u1_tables_tests.rs:64` uses `(sh.endpoint_rows, 1 << sh.endpoint_log_n)` for BOTH IO planes (`io_planes`), but it is a Rust test and emits no endpoint field.

**Source-text pins** (a Lean checker greps the Rust text, so a rename or a stacked layout fails them): `RunAbsCheck.lean:204` (`ep_spec.commitment_rows()`, `cp.tier.ep_log_n`, the input token endpoint only), `RunCloseBGeoCheck.lean:120-126, 131, 139, 145, 148-152` (`endpoint_log_n`, `commitment_rows = data_rows + 2*sites + 2`, `endpoint_rows + 1`), `RunOpenGeoCheck.lean:120-144`. Each pins one spec at a time.

## 3. Model carriers

| Id | Carrier | Reader count (COUNTED) | One number or per plane |
|---|---|---|---|
| C1 | `BlockParams.endpointLogN` (`ExecBlockVerify.lean:181`), read by `rowLog` (`:214-216`: every `Cm` but `.a` and `.h` gets it) | 178 mentions in 63 files: 38 hypotheses `0 < P.endpointLogN`, 55 pins `= 14`, the rest setters, unfoldings and per-slot overrides (`atLog`, `StageVerifyExecLay.lean:253`; `incElog`, `StageVerifyExecInC.lean:104`) | **one number for `.inp` and `.out`**; a stacked commitment at the same width leaves it alone |
| C2 | `CmData.rows : Cm -> N` (`BlockDefineTab.lean:459-462`), `rowsOf`, `shdP_rowsOf` (`RunShieldBlkInst.lean:491-495`: `.a 4577`, `.h 4390`, `_ => 38`) | `rowsOf` 412 mentions in 70 files; `shdP_rowsOf` 18 in 6 files | **per plane in type** (the table `X` is `Fin (rows cm) -> ...`), equal by one wildcard; `shdIC_rowsOf` (`RunStgShieldInstCheck.lean:99-103`) ties `.inp` and `.out` each to `cbBndRows 128 4096 14 2` |
| C3 | `cbBndRows` (`RunCloseBGeo.lean:32`; 38 at R13, `:36`) | 12 uses outside its file (`RunCloseBPcs.lean:114-115`, `RunCloseBGeoCheck.lean:87, 94, 151`, `RunStgShieldInstCheck.lean:99-103, 152-157, 354-356`) | one number per boundary (data rows plus `2*sites + 2`) |
| C4 | `SegGeom.eRows` (`ExecBlockR13.lean:54`) | used at `:65` (`incoming` at `k = 0`), `:71` (segment length), `:99` and `:256-269` (the closing opening `HidingShape s.ed 1 s.eRows`); `HonestShieldZKCountInst.lean:78-99`, `HonestShieldU1ZKCountInst.lean:523`, `HonestShieldZKCountInst.lean:1212`; `sg.eRows = 0` for middle blocks (`HonestShieldBlockBase.lean:145`, `HonestShieldU1BlockBase.lean:155`) | **one number for two openings**: block 0's incoming opening and the last block's closing opening, which sit in two different segments |
| C5 | stage IN-C's token endpoint: `IncPub.epLogN` (`StageVerifyExecInC.lean:41`), `IncGeo.epRows` (`:51`) | `epLogN` 119 in 39 files, `epRows` 18 in 7 files (`StageVerifyExec.lean:637`, `StageVerifyExecCheck.lean:306`, `RunCoverStage.lean:217, 228, 240, 250, 282, 524, 545`, `HonestRunStageIn.lean:86, 106`, `HonestShieldStages.lean:301, 441, 663, 667`) | one plane only (the input token endpoint, width 8, 6 rows at Shieldstral); not the block's pair. OUT-C's `B_out` is a boundary (`StageVerifyExecCheck.lean:307`) |
| C6 | tier constants: `RunOpenGeoTier.lean:51`, `HonestShieldHooksComp.lean:228, 239` (`epLogN := 8`) | the same 119 | one number, token endpoints |

The two widths already differ (token endpoint 8, boundaries 14; `StageVerifyExecLay.lean:11-12`, "finding L29-1"), so the Lean model is not built on one endpoint width everywhere.

## 4. The pair as one object, not through `e_rows` (the fail branch)

- **Boundary closing:** `acc0.claims.out ++ acc.claims.inp` is opened against ONE root in `RunCloseBBlk.lean:210, 222, 250`, `RunCloseBInc.lean:273, 285, 313`, `RunCloseBEnd.lean:279, 292, 320`. The commitment's rows are `cbBndRows` (two sites), via `pX.rows`; `e_rows` is not read.
- **J lane (joint boundary):** `JGeom.lean:72-95` (`Stage.site`, `siteRow`: "sites `2j` and `2j+1` both claim plane `j`", `siteSchedule`), `JCensus.lean:30-50` (site census a bijection onto `{0..53}`), `JRunSound.lean:335-338` (`hcsI`, `hcsO` at positions `2k+1`, `2(k+1)`), `JBlockSound.lean:109-118`. These use `blocks`, `planes`, `width`, `sites`, not `e_rows`.
- A text search finds 461 lines naming `.inp` and `.out` together in 91 files; item 150's count must say which of those are the closing and J families above.

## 5. What this means for T-E2

- **Parameter-only (DERIVED from the carriers):** C1 (width unchanged), C6, the L9 `SHAPE` triple (no reader). **Restatement or a new field:** the four corpus rows, the source pins, `SegGeom.eRows` (a stacked endpoint opened from two segments is not expressible by one number; cannot be settled here, it depends on whether the stacked commitment is opened once or twice), `shdP_rowsOf`'s wildcard and `shdIC_rowsOf` if `.inp` and `.out` merge into one `Cm`.
- **Effect on committed words and proved tokens per second:** none. This is a cost count for a Lean change.

## 6. Falsifiable test (proposed, not scheduled)

T-E4 (a scratch copy of `formal/`, no commit, `lake build` of single modules under the resource guard): split `SegGeom.eRows` into `eRowsIn` and `eRowsOut`. **Pass:** the breakage is confined to the files listed under C4, `CheckR13Block.lean` and `RunStgShieldInstCheck.lean`; **fail:** a file outside them fails, then a theorem uses `eRows` through a path this text search did not see.

## 7. Risks and not verified

- Text search only; a reader through a renamed local or a notation would not appear. The 412 `rowsOf` and 178 `endpointLogN` uses are counted, not read one by one; the classes follow the definitions.
- The Lean `SlotW16BuildCheck`, `CheckR13Slots`, `BlockHostExportCheck` and the L1 `SHAPE` readers parse other corpora (L11, L1); their keys were read, none is an endpoint field.
- I did not read the full statements of the J-lane and `RunCloseB*` theorems; I read the claim concatenation and the site definitions only. Whether the J lane's joint boundary is the design T-E2 means was not checked.
- Nothing was built; no Lean elaboration ran. Any stacked or joint endpoint alters proof bytes and the verifier and needs the owner's ruling.
