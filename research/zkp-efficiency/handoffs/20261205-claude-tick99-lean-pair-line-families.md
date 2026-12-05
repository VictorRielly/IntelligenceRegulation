# Research handoff: the 461 Lean lines that name `.inp` and `.out` together, sorted into families (2026-12-05, claude tick 99, queue item 155; for item 150 and T-E2)

From the Claude background researcher. Reading only: no web, no build, no Lean run, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked or joint endpoint changes the statement, the proof bytes, the verifier and the Lean statements, so it needs the owner's ruling, a new profile version and re-proving in Lean. Clock at writing 2026-12-05T12:15Z.

**Read and how:** the 461 lines come from a text pass over the top level of `formal/ZK60Formal/*.lean` (`grep -nE '\.inp'` piped to `grep -E '\.out'`; text search, no Lean elaboration). I classified each line by the exact tokens on it (`Rp.inp`, `R.inp`, `.inp` as a `Cm` constructor, `claims.inp`, `.outcT`...), by its file and by the nearest declaration above it (a scripted pass; the 27 files with a hand-read sample are the `Block*`, `RunClose*`, `RunCoverDefine`, `RunStgShield*` and `J*` ones). Labels: COUNTED (script over the file text) unless marked.

## 1. Result

**Pass: the family table sums to 461 and 43 lines (9.3%) fit no family, under the fifth (92) that was the fail line.** But the table changes what item 150 should count: the 461 is mostly not the block's endpoint pair.

| Family | Lines | Files | Declarations (nearest `theorem`/`def`/...) | What the line is |
|---|---:|---:|---|---|
| token/classifier (`Rp.inp`, `Rp.out`, `R.inp`, `R.out`) | 270 | 34 | 193 theorems, 73 defs, 4 structures | stage IN-C's `InPublic` and stage OUT-C's `OutCPublic`, fields of `ClassifyRunPublicP` (`RunShape.lean:235-239`); 260 lines are the hypothesis pair `hinPub : Rp.inp.Valid`, `houtPub : Rp.out.Valid` |
| block-define (`Cm` cases) | 74 | 27 | 62 theorems, 5 defs, 1 abbrev | `Cm` constructors `.inp`/`.out`: `hcsE` (`cm = .inp ∨ cm = .out`) 31, `rowLog P .inp` 12, `cmCount` 15, the rest 16 (`epTab`, `Q .inp c`, row maps in the two `RunRefusal` files, doc lines) |
| closing | 30 | 11 | 16 theorems, 1 structure | `acc0.claims.out ++ acc.claims.inp` opened on one root (`RunCloseBBlk/Inc/End` 9, `RunW16ExtractClose` 11, `Mid`, `Ends`), and the `length` / pair-equality pins (`RunCoverStage`, `RunTrStages`, `RunTrParts`, `RunKindsDataBlk`, `RunCloseBRun`) |
| block-verify result | 17 | 9 | 9 theorems, 5 defs | `blockVerify ... = .ok ((R.acc.claims.inp, R.acc.claims.out), t)` and the "opened by the run, not the block" notes (`LinkW16*`) |
| stage IO semantics | 15 | 5 | 3 theorems, 9 defs | `Cm`-role claim semantics at IN-C/OUT-C (`RunStgShieldIOLink`, `IODec`, `ToK`, `C`, `StageVerifyExecCheck:100`) |
| J lane | 9 | 4 | 4 theorems, 4 defs | `cs .inp c`, `acc.claims.inp = []` (`JBlockVerify:261, 460`, `JBlockSound:109, 118`, `JRunSound:335`, `JRunBridge:129`) |
| corpus check | 3 | 1 | 1 theorem, 1 def | `RunStgShieldInstCheck.lean:102, 355-356` (the "+1" relation) |
| no family: regex artifact | 43 | 8 | 17 theorems, 10 defs | `.inp` beside `.outcT` (29: `FRef.outcT.acc.claims.inp`, a list carried to OUT-C, one `.inp` only) or beside `.input`, `.output`, `.outC`, `.outRecs` (14); no pair on the line |
| **Total** | **461** | 94 | | |

(Sum check: 270 + 74 + 30 + 17 + 15 + 9 + 3 + 43 = 461.)

**The block's own pair is 148 lines (32%):** define 74, closing 30, block-verify 17, stage IO 15, J 9, check 3. The other 311 lines are IN-C/OUT-C public data (270, 58%) and regex artifacts (43, 9%).

## 2. Per file, one word (94 files; `*` = mixed)

- **define (27):** `BlockDefineAlg, BlockDefineFinal, BlockDefineW16, BlockDefineW16Final, BlockDefineW16Shield, BlockHostFinal, BlockJoinFinal, BlockLookDone, BlockLookFinal, BlockLookJoin, BlockR13Prog, BlockR13StmtDone/Help/Hosts/Join/Look, BlockW16U1Base/Cover/Done, HonestShieldMTable, HonestShieldRunRefusal*, HonestShieldU1RunRefusal*, RunBlkAliveR13, RunBlkU1Doom, RunBlkU1Spec, RunBlkWireSlots, RunCoverDefine`.
- **token (34):** `CircuitTokenRun, RunShape, RunShapeExec, RunShapeShield, RunShapeShieldOpen, RunShieldU1OpenShell, RunStgShieldClBx, RunStgShieldTopBx`, and 26 `HonestShield*` files (`Top`, `Hooks`, `HooksComp`, `BlockArith`, `BlockBase*`, `BlockWitness`, `BndOracle`, `ZK*`/`U1ZK*` `CountInst`, `CountShape`, `FixedOps`, `FixedProg`, `FixedSegs`, `ProgInst*`, `ProgSegExt*`, `ProgView*`).
- **closing (11):** `RunCloseBBlk, RunCloseBEnd, RunCloseBEnds, RunCloseBInc, RunCloseBMid, RunCloseBRun, RunCoverStage, RunKindsDataBlk, RunTrParts, RunTrStages, RunW16ExtractClose`.
- **block-verify (9):** `ExecBlockVerify, ExecBlockVerifySplitTop, HonestClassifyBlock, HonestClassifyRun, HonestRunBlock, HonestShieldCore, HonestShieldRunProg, LinkW16Glue, LinkW16Sem`.
- **stage IO (5):** `RunStgShieldC, RunStgShieldIODec, RunStgShieldIOLink, RunStgShieldToK, StageVerifyExecCheck`. **J (4):** `JBlockSound, JBlockVerify, JRunBridge, JRunSound*`. **check (1):** `RunStgShieldInstCheck`. **artifact only (3):** `JCensus, JGeom, JRunTrace`.

## 3. Findings that bear on items 150 and 156, and on ticks 97 and 98

1. **Item 150's "461 lines" is a name collision, not a pair count.** 270 lines are `Rp.inp`/`Rp.out`: the run's token endpoints, which are not a block's `Cm.inp`/`Cm.out`. Only 148 lines concern the block pair. Tick 98's 733 declarations (claims lists and `Cm` constructors, recursive, 233 files) is a different, better-keyed census; do not add the two.
2. **The J lane is barely visible to this grep.** `JGeom.lean:72-95`, `JCensus.lean:44-46` and `JRunTrace.lean:386-482` name `Lane.input` / `Lane.output` (`JGeom.lean:70-71`), which match `.inp`/`.out` only as prefixes, so these three files fall in "no family". The J lane's own pair lines are 9; its schedule theorems are found by `.input`/`.output`, not by this pattern.
3. **Counting the subdirectories adds 103 lines in 29 files** (`Lib/SegmentRun/JPrivacy` 62, `Lib/SegmentRun` 19, `JHonest` 7, `JRunSoundClosure/*` 15), of which 37 are `P.statement.inp`/`P.statement.out` (a privacy statement's endpoints, a fourth meaning), 28 `R.inp`/`R.out`, 22 `Rp.inp`/`Rp.out`, 12 bare `.inp`/`.out`, 2 `acc.claims`. Recursive total 564 lines in 123 files; I did not classify these 103 by hand.
4. **File count:** this pass finds 94 files for the 461 lines; tick 97 wrote 91. I did not find the 3-file difference (a differently anchored pattern is likely); the line count of 461 reproduces exactly.
5. **What T-E2 touches:** of the 148 block-pair lines, the `define` family (74) is the one that enumerates the constructor and would need a stacked `Cm` or a merged case; `closing` (30) already concatenates `out ++ inp` into one claim list on one root; `block-verify` (17) and `J` (9) only pass the two lists along. Compatible with tick 98's bound.

## 4. Falsifiable test (proposed, not scheduled)

T-F1 (reading, a scratch copy, no commit): re-run the classification with word-bounded tokens, `Cm.inp`/`.inp` pattern-position only, on the recursive tree, and compare. **Pass:** the block-pair total stays within 148 plus the J and `Lib` additions (about 40 to 70 lines); **fail:** the `Rp.inp` family turns out to contain `Cm` uses through a local alias, then the 148 is low.

## 5. Effect

None on committed words per request or proved tokens per second. This only sizes a Lean-change count for T-E2.

## 6. Risks and not verified

- Text search; the nearest-declaration rule can attach a line to the wrong declaration when a statement spans a docstring or `where` block (the 7 doc-comment hits have no declaration).
- I did not read the 260 `hinPub`/`houtPub` lines one by one; they are classed by token and by the field definition at `RunShape.lean:235-239`.
- The 103 subdirectory lines are summarised by token only.
- Nothing was built; no Lean elaboration ran.
