# J7b lane (the J7 bundle at S): record

Branch `claude/seal-j7b` (from `claude/seal-j7` at `1e45ab57a`), worktree `wt-seal-tow`. Gate prefix `sj7b`. Owned:
new files `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SB*.lean` and this record. Ruling: `Rm := fun _ => false`
everywhere in the J bundle.

## Commits

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `3d64d5724` | merge of `claude/seal-red` (`28270a047`: `RunGBSJ`, `BundleSJ`, `FinASJ`, `FinalSJ`, gate sred-g35) | no conflict | |
| `392abade2` | `JRunSoundClosure/SBInst.lean`, `SBGate.lean` | sj7b-g1 PASSED (718 witnesses, axioms over 1453 modules) | `0546c3be544026f2994e771f770b5cf23873747bfb756408323f8c258db0db1a` |
| `69fc7c1f7` | root imports of `SBInst`, `SBGate` | root builds (sj7b-b2) | |

## Session 1 (2026-12-07)

Merged: the main line and `claude/seal-j7` had nothing new past `1e45ab57a`; `claude/seal-red` merged after its
sred-g35 note (coordinator): the final theorem `FinalSJ.jDeployedSU_knowledgeSound` consumes
`BundleSJ.J7DataTQ` (the generic bundle with a prover of any output type `β`, free `segs`, `vOC : β → OC`,
`hV : bV + nV + 1 ≤ 2^63`, `InSat := InSatA`, `OutSat := OutSatA`, `ix := jcIxJ`) at `FinASJ.aF`'s families of
`aProj s0 A`, `β = ClsStmt Hdr × JFrames`. The S constructor (item 7) targets `J7DataTQ` directly with
`Rm := fun _ => false`; `J7DataTQ.ofTT` covers only `β = frames`.

### Item 1 (done): `b4` at S (`SBInst`)

* `jPkR_cov`, **`jPkR_logCols`** (at any leaf rule, `jPkR lr …` is a covered W16R2 set with `logCols = 14`);
  `jpS cfg s := (cfg.pubAt s).blocksAt`, **`jpS_hlc`**.
* **`b4FS`**: `jcBi4R` at `jp k`, public data `AsmJ.jcPbJ hR k`, tables `shdP_w16Pub (jcLyJ k) (jcPbJ hR k)`, the
  layer's `cnA`/`cnM`, `Xc4 := xc4J xJ`, `W2Good := fun _ => True` (as v1's `hbi`); placeholder prover.
* **`b4S`** `:= JrelLogBJ.b4Prv b4FS V fOut Adv` (the ruled per-prover split; generic in the prover's output type
  `σ`, so `β = ClsStmt Hdr × JFrames` fits). **`b4S_hPb`** (`rfl`), `b4S_hjp`, `b4S_hdrLen`, `b4S_jpos`, `b4S_hcs`,
  `b4S_Bp` (`rfl`), `b4S_run`, `b4S_log`; `fOutT o0 k` (block `k`'s `JOut` of the recording pass output).
* Still parameters of `b4FS` (instance data, as at v1): `RD`, `rE QE XE4`, `Rm` (mask rows), `msX`, `ev`, `xJ`,
  `hdrLen`, `jpos`. `hdrLen`/`jpos` get pinned with S's run schedule.

### Item 2 (part): FINDING 22's check (A) in Lean (`SBGate`)

* **`gateR_of_ops`** (generic, no trace, no tower): `RungGJ.GateR` at `lo k = c0 + jBlksLen bl k + 2`,
  `hi k = c0 + jBlksLen bl (k+1) + 2`, any `nB ≥ bl`, any rekey predicate `false` everywhere, from the pass output
  being `(P j ++ st j, frame j)` / `P (j+1)` for `j ≤ k` and the counts; `gateR_tight_ops` (at `lo + 1` it fails).
* At a v1-tower trace (`JRunHdr.JTrace`): `PassRep` (the bridge's conclusion per block), `blkLen_trace`,
  `framePre_le`, `preOps_succ_length`, **`passRep_lo_eq`**/**`passRep_hi_eq`** (EXACT equalities with `WdOkJ.loJ`/
  `hiJ`: the honest check), **`gateR_of_trace`**, **`gateR_tight`**; `rungHdG_eq` (under the gate the gated heads are
  `rungHd`).
* Not done: an accepted-run fixture with nonempty rung heads (a concrete accepted J run is not constructible at
  reasonable cost; the NV uses a replay-shaped output, gate met at `lo = hi = 2`, failed at `lo = 3`).

### FINDING J7b-1 (logged this session): the trace layer is fixed to the v1 tower; S's traces run `jBlockTowerR lrV2`

`JRunHdr` (`JTrace`, `jTowerTerm`, `jBlkOps`, `blockRun_ops(_length)`, `jst_ops`, `jpre_length`, `jpre_fit`,
`Replays`, `jhdrOK_of_replays`), `BlkRep.jcBlkOps_split` and `BridgeH.Br.jBr_of_hdrH` are stated at
`jBlockTower H tags cfg first`, whose `rungs` call v1's `laterChain`. S's block tower `FamLJ.iBTL lrV2 V G =
wireBlockTowerR lrV2 … = jBlockTowerR lrV2 …` calls `laterChainR lrV2`, and S's block parameters `jPkR lrV2` have
`maskVerify := maskFieldR`, so `hPm : maskVerify = maskField` fails at S. No v1 trace lemma applies to a `RunTrace`
at S's families: the bridge `hBr` (its `HdrOK` from `Replays`), `PassRep` at S, `hcsIO`'s `hopsA` and the gate's counts
all need a leaf-generic twin of that layer. No premise carries a conclusion; constant untouched. Options:
- (a) RECOMMENDED: a generic tower `jBlockTowerG H tags cfg first lc` (later chain `lc` a parameter) with
  `jBlockTower = jBlockTowerG … laterChain` and `jBlockTowerR lr = jBlockTowerG … (laterChainR lr …)` by `rfl`; twins of
  the listed lemmas over it (counts unchanged: `jTowerOps` reads only the terminal's state and counter), the mask
  step through `RtIncLJ.maskFieldR_transcript`. `SBGate.gateR_of_ops` applies unchanged. Estimate 600–900 lines;
  then the S pass's replay (`vOCJsTG` at `lrV2`'s authenticator, decoders and an `lrV2` first rung `FirstOCT`) and
  `PassRep` at S, 800–1500 lines.
- (b) Twins at `lrV2` only (no generic tower): about the same size, no reuse for v1.

### Field status after session 1

Done: `b4` at S (`b4S`, `hPb` by `rfl`); the gate from counts (`gateR_of_ops`) and at v1 traces. Open: the S trace
layer (FINDING J7b-1), then `hBr`/`PassRep` at S, `hcsIO` (`FinJ4.jcCsIO4_run` with `hopsA` from `PassRep`'s first
clause, `hjpos`/`hcs` from `b4S_jpos`/`b4S_hcs`), the IN-C covers with `InSat := FinalSJ.InSatA`, census data,
`hSide`, the tower listing's `hrep`/`hposN`, the constructor into `BundleSJ.J7DataTQ` (`hcFirst` from J7's interface).

## Plan for the next session

1. FINDING J7b-1's ruling; under (a): `jBlockTowerG` and the trace-layer twins (SB files).
2. The S recording pass's replay at `lrV2` and `PassRep` at S; `hBr`; `hcsIO` at `b4S`.
3. IN-C covers at `epxOpsS` with `InSatA`; census data and `hSide`; `hrep`/`hposN`; the `J7DataTQ` constructor.

## Session 2 (2026-12-07)

Merged `claude/seal-red` (`e478b6ec3`) and the main line (`3a06909a6`) as `a0372c222` (seal-red first; it had
already merged the main line, so no root-import conflict). `claude/seal-j7` had nothing gated past `1e45ab57a` at the
start (its `a19861aea`, Bat parts 1-3, gate sj7-g43, appeared during the session; not merged yet).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `a0372c222` | merge of `claude/seal-red` (`e478b6ec3`) | no conflict | |
| `6396783cd` | `JRunSoundClosure/SBVer.lean`, `SBBr.lean` | sj7b-g2 PASSED (1456 modules, AXIOMS OK, NONVACUITY OK) | `c005770e91343f7ab7c133f96bb12c6cb019b4f3802f7e5928c1788925b0721d` |
| `cdda849e4` | `JRunSoundClosure/SBTrace.lean` | sj7b-g3 PASSED (1457 modules, 722 witnesses) | `7e4c3dd6cede3ad861b8547fd28b8bd262321bc4dcb9b6e57a925bb11954a2c0` |
| `f230ef4af` | `JRunSoundClosure/SBGateS.lean`, `SBFix.lean` | sj7b-g4 PASSED (1459 modules, 724 witnesses) | `db34df80f0e64e8d30cedf54920168788ab267df244b025556df80f3d9eab123` |
| `ded74a0a4` | root imports of `SBVer`, `SBBr`, `SBTrace`, `SBGateS`, `SBFix` | root builds (sj7b-b8) | |

### Parallel split (posted 15:39Z)

Items 4-6 are independent of the S trace layer; J7 may take them (file prefix `SW*`): IN-C covers with `InSatA`,
census data / `Xw` / `hSide`, `hR_hd`/`hT_hd` with `hrep`/`hposN`. This lane keeps `SB*` and the `J7DataTQ` constructor.

### FINDING J7b-2 (logged 15:43Z; ruled (a) 15:44Z): the per-block side was fixed to v1's block verifier

`BundleSJ.J7DataTQ.hBr : JcBrH` → `BAcc` → `JBlockAcc` → `jBlockVerify` → `towerStep` → `B6bTowerExec.towerVerify`
(v1 `laterChain`, hard-coded). S checks blocks with `jBlockTowerR lrV2`, so `hBr` was false at S's honest runs; every
`ev*` carried the same v1 conjunct through `JAccW`. Ruling (a): a tower-generic block verifier; this lane defines the
base objects, the reduction lane restates its chain, J7 restates the cover producers.

### Done: the base objects (`SBVer`, `SBBr`, gate sj7b-g2)

* `LaterCh`; `towerVerifyG`, `jTowerTermG`, `jTowerVerifyG_ops`, `jBlockTowerG`, `jBlockTowerG_verify`, `towerStepG`,
  `jBlockVerifyG`, `jBlockVerifyG_ok`; v1 instances by `rfl` (`towerVerify_eqG`, `jTowerTerm_eqG`, `jBlockTower_eqG`,
  `towerStep_eqG`, `jBlockVerify_eqG`), rule-`lr` by `rfl` (`towerVerifyR_eqG`, `jBlockTowerR_eqG`).
* At `LC : (HIn → Dig) → LaterCh`: `JBlockAccG`, `JAccWG`, `jAccWG_of`, `BAccG`, `evFirstG` … `evIOG` (v1 `rfl`:
  `jBlockAcc_eqG`, `jAccW_eqG`, `bAcc_eqG`, `ev*_eqG`); **`jblock_coverG`**, **`jblock_cover_ioG`** for every `LC`
  (the ruling's "no tower semantics" condition: the proofs carry the tower acceptance only).
* `SBBr`: `blockRun_jBlockVerifyG`, `JcBrHG` (`jcBrH_eqG`, `rfl`), `jcEvBG` (`jcEvB_eqG`), **`jBr_of_hdrG`**;
  `firstS`, `wireBlockTowerR_eqG`, **`iBTL_eqG`** (S's tower family is `jBlockTowerG` at `laterChainR lr`, `rfl`).

### Done: item 1, the generic trace layer (`SBTrace`)

`MaskOps` with `maskOps_of_maskField` (v1) and `maskOps_of_maskFieldR` (rule `lr`); `jBlkOpsG` (`jBlkOps_eqG`),
`blockRun_slotsG`, `blockRun_scG` (any tower), `jc_tMG`, `blockRun_opsG`, `jcBlkOps_splitG`, `blockRun_ops_lengthG`
(v1's `jBlkLen`); `JTraceG` (`jTrace_eqG`), `preOpsG` (`preOps_eqG`), `preOpsG_succ`, `jst_opsG`, `jpre_lengthG`,
`jpre_fitG`, `ReplaysG`, `jhdrOK_of_replaysG`. Item 2 (part): `SBGateS` (`PassRepG`, `passRep_lo_eqG`/`hi_eqG`,
`gateR_of_traceG`, `gateR_tightG`).
`SBGateS` also has **`jBr_of_replaysG`**: `JcBrHG` from `ReplaysG` of every block prover at the fixed header lengths.

### Done: the ruling's S non-vacuity condition (`SBFix`, gate sj7b-g4)

`fx_accepts`: `jBlockVerifyG toyH (laterChainR lrV2 toyH) (fxJ true) 0 fxCore (some fxBytes) fxTr` is `some` (every
check runs: header, empty slot loop, `M`, wire decode, bind, toy first rung, the two `replayR lrV2` steps, BASE, the
terminal absorb); controls `fx_refuses` (`towerOk := false`) and `fx_tail_refuses` (one trailing byte). Limit: the
later geometry is degenerate (one row, no opened column), so no Merkle column is authenticated.

### Field status after session 2

Done: `b4S` (`hPb` by `rfl`); the gate (`gateR_of_traceG` at the generic trace); the tower-generic verifier and events;
the trace layer at S's tower (`iBTL_eqG`, `maskOps_of_maskFieldR`); `hBr` at S reduced to `ReplaysG` of S's block
provers (`jBr_of_replaysG`). Open: (i) the S recording pass's replay: `ReplaysG` for `b4S`'s block provers (the pass
`vOCJsTG` at `lrV2` reading the statement; its per-block `JOut` is `preOpsG ++ jStageOps`, needing `PassRepG` from the
pass's run on a `JTraceG`), plus S's instance facts `hJt` (`V.blocksAt k` carry `V.tags`, `jCfgV2 …`), `hdecS`,
`hdefA`/`hdefH`, `hfitB`, `hhl`, `MaskOps` via `maskOps_of_maskFieldR` (S's mask is `maskFieldR lrV2 tag 23`), `JRt` at
S; (ii) `hcsIO` (`FinJ4.jcCsIO4_run`, `hopsA` from `PassRepG`'s first clause); (iii) items 4-6 (offered to J7, prefix
`SW*`); (iv) the constructor into the reduction lane's lc-generic `J7DataTQ` once restated (after its FINDING 24 work).

## Plan for the next session

1. Merge `claude/seal-red` (lc restatement when posted) and `claude/seal-j7` (`a19861aea` Bat parts, later gates).
2. The S recording pass's replay: `PassRepG` on every `JTraceG` from the pass's run, then `ReplaysG` for `b4S`'s
   provers and `hBr` at S via `jBr_of_replaysG`; S's instance facts listed above.
3. `hcsIO` at `b4S`; then the constructor (with J7's `SW*` and `hcFirst` pieces).

## Session 3 (2026-12-07)

Merged `claude/seal-j7` (`f530d388b`, Bat parts 1-4, gate sj7-g44) and `claude/seal-red` twice (the second at
`a086f71b9`/`7aadc4939`, the lc-generic bundle `BundleLG.J7DataTQG`, gate sred-g38; root-import conflict resolved by
keeping both sides, merge `4b9ba368b`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `d87495131` | `JRunSoundClosure/SBRep.lean`, `SBAuS.lean` | sj7b-g5 PASSED (1470 modules, AXIOMS OK, 737 witnesses) | `0ad00eb0d87c9a87488c3a23e07d70a7e4bc8a626f570136326015676728931b` |
| `4a41454b2` | root imports of `SBRep`, `SBAuS` | root builds (sj7b-b9) | |
| `57c21f054` | merge of `claude/seal-red` (sred-g39, `FinalCSJ`) | root-import conflict kept both sides | |

### Done: item 2, the recording pass's replay (`SBRep`, `SBAuS`)

* `SBRep` (generic in the later chains `LC`, the authenticator `au`, the decoders and the recording first rung `F`):
  `JcBlkRepG`/`JcLenRepG`/`JcSrcRepG`/`JcTermRepG` at `jBlockTowerG (liftH G) (LC (liftH G))`; `jcSrcRep_any` (the
  source part at ANY block tower), `jcSrcRepsG`; `prj_jcTermTowerOCHT_gen`, `jcTermTowerOCHT_runG`, `jcTermRepG` (from
  `hLC`, the later chain's run equation); `jcBlkRep_ofG`, **`jcBlkRepG_T`** (the pass's block computation
  `prj ∘ blkOCJT au …` meets `JcBlkRepG` from `MaskOps`, `hRs`, `hd`, the cap); trace twins `jcBlksOpsG`,
  `jcLoop_tracePG`, `jcRep_runPG`, `jcRepOC_runHG`; **`pass_replaysG`** (block `k`'s `JOut` of `vOCJsTG` IS the run's
  replay on every `JTraceG`), **`replaysG_of_pass`** (`ReplaysG` for a prover whose value is that `JOut`).
* `SBAuS` (any `LeafOC lr L`; at S `lrV2OC`): `auLeaf_authOC` (`rfl`), the column loops, `prj_replayA`,
  `prj_verifyBaseA`, `prj_laterChainA`, **`laterChainA_run`** (`hLC` at `LC := laterChainR lr`), `prj_firstReplayA`;
  **`firstOCTA lo V`** (the recording first rung at `V`, `fH H = firstS lr H V`, `repT = jcFirstReplayOCT (auLeaf lo.oc)`);
  **`decFrameOCA lo V`** with `decFrameOCA_run` (`= (runStepsR lr (liftH G) V).decodeFrame`) and `decFrameOCA_bounded`.

### Design note (not a finding): the run header varies with the prover's statement

`J7DataTQG`'s families are `aF (s*S cfg) (aProj s0 A)`, read at the prover's statement `s(G)`. A `JRt` fixes `hdr :
List Op`, but S's header `clsHdrOf hw s` reads `s.inRoot` and `s.verdict`, so no single `JRt` exists over the `aF`
families. Everything downstream is pointwise in `G` (`jhdrOK_of_replaysG`, `SBBr.jBr_of_hdrG`'s `hHdr`), and the header
LENGTH is constant (`clsHdrOps_length = 8`), so the plan is a statement-indexed bridge `jBr_of_replaysGS` (`Rt s :=
FarDepSJ.jRtIVL lrV2 … s …` per statement, applied at `s(G)`; `hhl` from the constant length). `J = (cfg.pubAt s).blocksAt`
does not read `verdict`/`tokenRoot` (`blockVerifierR lr C.H …`), so `J` is constant (expected `rfl`).

## Plan for the next session

1. `jBr_of_replaysGS` (statement-indexed `Rt`, pointwise in `G`), then `hBr` at S: `replaysG_of_pass` at
   `au := auLeaf lrV2OC.oc`, `F := firstOCTA lrV2OC (cfg.pubAt s)`, `decF := decFrameOCA lrV2OC (cfg.pubAt s)`,
   `decIn := FarDepSJ.decOS`, `Rt s := jRtIVL …`; `hpos`/`hst`/`hdi` from `FarDepSJ.iRL_pos`/`iRL_state`/`iRL_decodeIn`,
   `hdf` from `decFrameOCA_run`; `jcBlkRepG_T` with `laterChainA_run`.
2. S's parameter facts at `jPkR lrV2` (twins of `JRunInst.jPk_hPm`/`hgeom`/`hgt`/`hdefA`/`hdefH` via `SBInst.jPkR_cov`):
   `MaskOps` by `maskOps_of_maskFieldR`, `hd`/`hgeom`, `hdefA`/`hdefH`, `hdecS` (from `decFrameOCA_run` and
   `jDecode_spec`), the cap `JcLenRepG` (from `blockRun_ops_lengthG`), `hfitB`, `hhl`.
3. `hcsIO` at `b4S`; then the constructor into `BundleLG.J7DataTQG (laterChainR lrV2) …` (vOC := the pass at
   `cfg.pubAt s`, with J7's `SW*`/`hcFirst` pieces).
4. Constructor target (coordinator, sred-g39, log 16:17:32Z): `FinalCSJ.jDeployedSU_knowledgeSoundF`'s `vd : ∀ q A,
   A.Bounded q → q < 2^100 → BundleLG.J7DataTQG (laterChainR lrV2) …` with `Sg := SigJ PB (viDS cfg) (pDS cfg)`, `hs`/`hL`
   from `hdom`, `ev := jcsEv`, the six `aF` families as posted; `Xf A` EXACTLY `xJS U (cd q A …).tg … ((aProj s0
   A).bind (cd q A …).PreOC)` (pin `hXf`), `tg`/`PreOC` from J7c's census data `cd`. Merge `claude/seal-red` (sred-g39)
   first.
