# Research handoff: what one stacked endpoint commitment costs the Lean block model, counted by declaration (2026-12-05, claude tick 98, queue item 150; for T-E2)

From the Claude background researcher. Reading only: no web, no build, no Lean elaboration, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked endpoint changes the statement, the proof bytes, the verifier and the Lean statements, so it needs the owner's ruling, a new profile version and re-proving in Lean. Clock at writing 2026-12-05T08:17Z.

**Read and how:** `ExecBlockVerify.lean:59-64, 121-132` (`Cm`, `Claims4`), `BlockDefineSym.lean:179-185`, `BlockDefineW16.lean:504-540` (`setRow`, `numTabs`, `progW16 c ioIn ioOut`), `StageVerifyExec.lean:186-206`, `RunCloseBGeo.lean:25-36`, `RunCloseBGeoCheck.lean:84-158`, `RunStgShieldInstCheck.lean:349-356`, `RunStgShieldDg.lean:158-197`, `JRunSound.lean:320-352`, and the closing lines listed in section 3, in full. The count itself is a scripted text pass over all 1,095 `.lean` files of `formal/ZK60Formal` (`.lake` excluded; comments stripped; a declaration is the text from a column-0 `theorem`/`lemma`/`def`/`abbrev`/`instance`/`structure` to the next; its statement is the text before the first `:=`, or the whole text for a `def`). A hit is a bare or `Cm.`-qualified `.inp`/`.out` constructor (`Cm` is the only inductive with those constructors: `ExecBlockVerify.lean:62-63`) or `claims.inp`/`claims.out`. Labels: COUNTED (script or grep) unless marked. Method correction: my first pass also counted record fields called `out` (`(FM W).out`), 808 declarations; excluding a leading `)` gives the figures below.

## 1. Result

**Pass for the block-level merge, with a restatement set of 32 to 82 declarations; the fail branch is met only at stage level.**

- **733 declarations in 233 files** name `.inp` or `.out` (as `Cm` constructors or as `claims.inp`/`claims.out`) in their text. By what their statement says (section 2): 181 only enumerate the constructor (`param`), 207 carry the two claim lists (`carry`), 30 pin a literal private table (`restate`), 2 state the boundary concatenation (`restate`), 313 name them only inside a proof (`reproof`).
- **No theorem treats the block's two endpoints as two independent commitments with a hiding or soundness statement.** `HidingShape` is a byte-length shape of an encoded opening (`ExecBlockR13.lean:219`), not a hiding theorem; the cryptographic ZK files (`ZKW16Hyb.lean`, `Lib/SegmentRun/JPrivacy*`) never name `Cm` (their `.out` is the simulator's output field). The soundness statement over the pair is `IOTrue` (`JBlockSound.lean:109`, `LinkW16Glue.lean:48`: each list true against `cs .inp` and `cs .out`), and `cs : Cm -> ZClaim -> K` is already a parameter.
- **Fail branch at stage level only:** stage IN-C uses `.inp` for the token endpoint (width `clog2 I.inEpWords`) and `.out` for the incoming boundary (width `I.bInLog`), and OUT-C uses `.inp` for the outgoing boundary (`RunStgShieldDg.lean:164-197`). There the pair is two commitments of different geometry (tick 97: widths 8 and 14), so a merge is not defined there; T-E2's merge is the W16 block's pair, whose two planes have the same geometry (38 rows each at R13 Shieldstral, `RunStgShieldInstCheck.lean:355`).

## 2. The count (733 declarations)

| Class (one word) | Count | What it means for one stacked commitment | Where |
|---|---|---|---|
| param | 181 (117 theorems, 64 defs) | Cm-parametric or a four-case list (`cmStr`, `Claims4.push`, `rowsOf`, `numTabs`): unchanged if `Cm` keeps its four constructors and only values change (rows, mask row, slice offset) | 45 in block define/verify (`BlockDefineFinal` 7, `BlockDefineAlg` 4, `BlockHostFinal` 3, ...), 39 stage, 36 `RunBlk*` pins, 33 J, 22 honest/ZK, 6 closing |
| carry | 207 (115 theorems, 74 defs, 18 structures) | pass `claims.inp`/`claims.out` along as two lists; unchanged if the two lists stay two and are joined only at the opening | 86 honest/ZK/refusal, 50 closing family, 34 J, 27 stage, 10 other |
| restate | 30 | a pinned literal `⟨.inp, [(0, ...)], log, coords, maskRow, 0⟩` or `⟨.out, ...⟩`: the slice offset 0 and the mask row are written into the statement | `RunBlkAliveR13.lean:414, 473, 499, 514, 529, 588, 596`; `RunBlkU1Spec.lean:236, 245`; `HonestShieldBlockTables.lean:2679, 2690`, `HonestShieldU1BlockTables.lean:2502, 2513`; `HonestShieldRunRefusal.lean:238, 1109`, `HonestShieldU1RunRefusal.lean:146`; `HonestShieldRunProg.lean:1947`, `HonestShieldU1RunProg.lean:405`; stage pins `RunStgShieldDg.lean:164, 174, 188`, `RunStgShieldOutIO.lean:75`, `RunStgShieldU1OutAlg.lean:57`, `Lib/SegmentRun/JRunSoundClosure/Stages/InC.lean:180`, `OutC.lean:181`, others |
| restate | 2 | `acc0.claims.out ++ acc.claims.inp` in the statement | `RunCloseBInc.lean:134`, `RunW16ExtractClose.lean:1331` |
| reproof | 313 | names the pair only in a proof body: re-proof at most; 31 of them contain a pin literal and 232 touch `claims.inp/out` | mostly honest/ZK/refusal (162) and stage (83) |

By family (rows sum to 733): honest/ZK/refusal 280, stage IN/OUT 157, closing/boundary/endpoint-open 97, J lane 84, `RunBlk*` pins 57, block define/verify 47, other 11.

**Restatement bound (DERIVED):** lower 32 (the pins and the two concatenation statements); upper about 82 if the 50 `carry` declarations of the closing family (`RunEpBOpen`, `RunW16ExtractClose`, `RunCoverStage`, `RunKindsData`, `RunOpenGeoStageX`, ...) must restate because the opening takes one list. The rest are parameter or proof edits.

## 3. The boundary relation and the two precedents

- **The "+1" relation** (COUNTED, 4 places, none a theorem about `e_rows`): `RunStgShieldInstCheck.lean:355-356` (`bnd == e_rows + 1`, with both `shdP_rowsOf .inp` and `.out` equal to it), `RunCloseBGeoCheck.lean:125, 127-128` (source pins `sh.endpoint_rows + 1` and `declared_rows != derived`), `:149, :151-152` (the arithmetic), and the definition `RunCloseBGeo.lean:32` (`tPad*dPad/2^lc + 2*sites + 2`; 24 mentions of `cbBndRows` in 4 files). A stacked plane with two sites at doubled data rows changes the formula's inputs, not its shape: parameter.
- **Precedent 1, a pair already opened on one root:** a boundary is already opened by the concatenation of block k's `out` list and block k+1's `inp` list (`RunCloseBBlk.lean:210, 222, 250`; `RunCloseBInc.lean:273, 285, 313`; `RunCloseBEnd.lean:279, 292, 320`; `RunCloseBMid.lean:80`; `RunCloseBEnds.lean:95`; `RunW16ExtractClose.lean:1063-1103, 1152, 1283-1324, 1467-1507, 1555`: 29 lines in 6 files). The Lean proof shape for "two claim lists, one root" exists.
- **Precedent 2, the J lane:** `JBlockVerify.lean:261, 460` and `Lib/SegmentRun/JHonest/OwnedBlock.lean:85` require a block's endpoint claim lists to be empty (the endpoints are J's census records at sites `2k+1` and `2(k+1)`, `JRunSound.lean:333-338`). The J lane already has no per-block endpoint commitment, so its 84 declarations need no restatement except the 3 pin-class ones (`JHonest/StageSlot.lean:84`, `InC.lean:180`, `OutC.lean:181`), which are stage-level pins.
- **The mask-row numbers are already parameters:** `progW16 c ioIn ioOut` takes both pairs' first rows (`BlockDefineW16.lean:506-511, 538-539`), so a stacked pair at `[data, data+2]` changes two arguments there.

## 4. Falsifiable test (proposed, not scheduled)

**T-E5** (a scratch copy of `formal/` outside the repository, no commit, single-module `lake build` under the resource guard): keep `Cm` as is; give `rowsOf .inp` and `.out` the stacked row count, change the slice offset of `.out` in `rawSlot21`/`rawSlot22` of `BlockDefineW16Shield` and the two `ioIn`/`ioOut` arguments. **Pass:** the modules that fail to build are inside the 30 pin declarations' files, the two concatenation files and the four `+1` sites; **fail:** a J-lane or an honest/ZK module outside them fails, then a `carry` or `reproof` declaration depends on the values and the restatement set is larger than 82.

## 5. Expected effect

None on committed words per request or on proved tokens per second: this is a cost count for a Lean change. The saving, if any, belongs to T-E2 and tick 85. Net for the ruling: the block-level merge is a parameter change for about a quarter of the pair-naming declarations, a restatement of 32 to 82, and a re-proof check of the rest; the stage level should keep two commitments.

## 6. Risks and not verified

- Text pass, not elaboration. A declaration is classified by its statement text, so a `carry` declaration whose statement is generic can still break on a changed value; the test T-E5 is the check. Declaration limits are approximate (column-0 keywords; `private`/`@[...]` prefixes handled, `mutual` and `section` blocks not).
- `.inp`/`.out` reached through a notation, a `match` on a renamed `Cm` variable or `Fin` index would not appear. Items 155 (the 461-line family sort) and 156 (is block 0's incoming opening the same opening as the last block's closing) remain open and refine this table.
- I did not read the 733 statements one by one; classes follow the regexes (`pin` = a `⟨.inp,`/`⟨.out,` literal; `restate` for the closing = a `claims.out ++ claims.inp` in the statement).
- The script is not kept in the repository (rule: write only the files named in the brief); the counts regenerate from the definitions above.
- Any stacked endpoint alters proof bytes and the verifier and needs the owner's ruling and a new profile.
