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

## Session 4 (2026-12-07)

Merged `claude/seal-j7` (`7811c6082`, Bat*G, gate sj7-g47) and `claude/seal-j7c` (`4c5d6d0fc`/`7c0f50b11`, SWSide,
SWInC, gate sj7c-g1) as `acd7c3a3e`/`78674dc69` (no conflict). Main line and `claude/seal-red` had nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `acd7c3a3e`, `78674dc69` | merges of `claude/seal-j7` (sj7-g47) and `claude/seal-j7c` (sj7c-g1) | no conflict | |
| `1a7de9d4f` | `JRunSoundClosure/SBBrS.lean`, `SBPar.lean`, `SBIO.lean`, `SBHBr.lean`, `SBVd.lean` | sj7b-g6 PASSED (AXIOMS OK 1487 modules / 52,764 decls, 754 witnesses) | `a0e158732d40a980894159f7eb90e322e8a85a37873192cd3e0cd2acace33137` |
| `58c5ce670` | root imports of the five | root builds (sj7b-b13) | |

### Done: item 1, the statement-indexed bridge (`SBBrS`) and `hBr` at S (`SBHBr`)

* `SBBrS.jBr_of_replaysGS`: `JcBrHG` at the families `fun G => Es (σ G) G` from a run schedule `Rt s` per statement and
  the replays at `Rt (σ G)` (header length per oracle).
* `SBHBr`: `rtSJ` (S's schedule per statement, `jRtIVL` at `lrV2`, `icsDS`, `rcCx0`), `rtSJ_hdrLen` (statement-free
  `hdrLenS`), `nBS`, `fHS` (the bundle's first rung `firstS lrV2 · (cfg.pubAt sJ)`), **`vOCS`** (S's recording pass at
  the prover's output `(s, frames)`; OUT-C decoder `decOut` a parameter), `blkRepS` (`jcBlkRepG_T` at S), `replaysS`,
  **`hBrS`** (the field `hBr` at S's families, given `hjp`, `hhl`, `hrun`).

### Done: item 2, S's parameter facts (`SBPar`)

`jPkR_cov2`, one-sided `covParamsW16R_geom`/`_define`, `jPkR_geomV1`, `jPkR_defineV1`, `jPkR_hPm`, `jPkR_hgt`,
`_noLegacy`, `_hgeom`, `_hdefA`, `_hdefH`, `_maskVec`, `_geomL`, `_slots`; `jBlkOpsG_fit` (any later chain);
`decodeFrameR_ref`; at S: `jpS_P`, `jpS_hM` (MaskOps), `jpS_hJt`, `jpS_hgeom`, `jpS_hdefA/H`, `sRS_hdecS`, `sRS_core`,
`sRS_hd`, `sRS_hnB` (cap at `jBlkLen`), `sRS_hfitB`. Lesson: a two-sided `rfl` between `covParamsW16R lr` and
`covParamsW16R lrV1` hit kernel deep recursion at 21 GiB; one-sided `rfl` lemmas against `covParamsW16` fixed it.

### Done: item 3, `hcsIO` (`SBIO`, `SBHBr.hcsIOS`)

`SBIO.opAbs_preOpsG`, `hopsA_of_replays` (hopsA FROM THE SAME REPLAYS as the bridge), `cbHcsIOWGS` (generic tower,
statement-indexed), `jcCsIO4_ofAcc` (move to any matrix equal on accepted runs); `SBHBr.hcsIOS` at S's families with
the matrix `jcXW xJ (absOfC …) W …` read from the run prover's log.

### Done: item 4, the constructor (`SBVd`)

`J7RestG` (the bundle's fields without `fH`, `hBr`, `hcsIO`), `J7RestG.toG`, **`vdS`** (any block instances with the
value equations), **`b4SS`** (`SBInst.b4S` at `jpS cfg sJ`, `hdrLenS`, `jpos := 9`, `vOCS`, `fOutT o0`), `b4SS_hPb`,
**`vdSS`** (`vdS` at `b4SS`, every value equation discharged). Named inputs of `vdSS`: `D : J7RestG …` and `hX`.

### Named inputs of `SBVd.vdSS` and what remains

Parameters (instance data / public facts, no conclusion): `sJ` (any statement; `jpS`, `fHS` do not depend on it,
`rfl`), `hhf` (from the header pin, `FarDepSJ.hhf_of_pinS hp`), `decOut` (S's OUT-C decoder by queries: OPEN, a
rule-`lrV2` twin of `DecIO.decOutOC`; the block replays never read it), `d0`, `o0`, `b4SS`'s instance data (`RD`, `rE`,
`QE`, `XE4`, `Rm`, `ioIn`, `ioOut`, `msX`, `xJ`), `ixU`.

Named inputs:
* `D : SBVd.J7RestG (laterChainR lrV2) … (vOCS …) (fHS cfg sJ)`: every field other than `fH`, `hBr`, `hcsIO`. Owners:
  `hcFirst` (J7, field form at `fH := fHS cfg sJ`, open); `hcInLk`, `hcInSd` (J7c: `SWInC.hcInSd_A` gated, the S covers
  open), `Xw`/`hSide` (J7c: `SWSide.xwJ`, `hSide_xwJ_J` gated; FINDING J7c-1 pending), `hR_hd`/`hT_hd`/`hrep`/`hposN`
  (J7c, open, at `vOC := vOCS …`); the window and run fields (reduction lane); `hcOutLk`/`hcOutSd` (J8, open);
  `hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk`, `hcIO` at `ev*G (laterChainR lrV2)` (open).
* `hX : ∀ G, RunAcc … G → X G = jcXW xJ (absOfC (chainEncB …)) (P.bind (vOCS …)) (aF (sES cfg) P) (aF (sRS …) P)
  (aSg P) G`: the bundle's matrix agrees on accepted runs with J's matrix read from the run prover's log at J's root
  (the matrix the block instances' IO claims read). Against the final theorem's pin `hXf : Xf A = xJS U cd.tg …
  ((aProj s0 A).bind cd.PreOC)` this asks the census prefix `cd.PreOC` and the reading `xJ` to give the same table on
  accepted runs. Posted after this gate (sred-g40, `FinalCSJ2`): `X := XfS … PreOC A = xJS U (tgS cfg) (fit64S hL20)
  (fitRS hL20) ((aProj s0 A).bind PreOC)` with ONE free replay `PreOC` (to be built, open group (1) of sred-g40); so `hX`
  asks `xJS … (P.bind PreOC) G = jcXW xJ … (P.bind (vOCS …)) … G` on accepted runs: a design constraint on `PreOC`
  (natural choice: `PreOC` a prefix of `vOCS`, so the two logs share the cut prefix) and on `xJ`.

## Plan for the next session

1. Merge `claude/seal-red` (sred-g40, `FinalCSJ2`); with the reduction lane fix `PreOC` against `vOCS` and `xJ` so
   that `hX` holds at `XfS … PreOC` (common-prefix argument of `FourCut.Pfx`/`CBIO`), or report a mismatch as a finding;
   retarget the assembly at `jDeployedSU_knowledgeSoundF2`.
2. Assemble `vd` for `FinalCSJ.jDeployedSU_knowledgeSoundF` from `vdSS` at `P := aProj s0 A`, `b4f A := b4SS …`,
   `hPb := b4SS_hPb`, `vOC := vOCS …` once `D`'s fields are posted (J7 `hcFirst`, J7c items 4-6, J8 OUT covers).
3. A rule-`lrV2` OUT-C decoder by queries for `decOut` if no other lane owns it.

## Session 5 (2026-12-07)

Merged `claude/seal-j7` (`0376e7f7a`, sj7-g48/g49: BatFldG/BatFldS, RepSPos/RepSInv), `claude/seal-j7c` (`988c6b701`,
sj7c-g2/g3: SWExt, SWOpen) and `claude/seal-red` (`86c767620`, sred-g41: RunSGE, RunSG, BundleSG, FinalCSJ3), no
conflict. The main line had nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `483e3151d`, `26723dda6`, fast-forward to `86c767620` | merges of `claude/seal-j7`, `claude/seal-j7c`, `claude/seal-red` | no conflict | |
| `9bdd5403c` | `JRunSoundClosure/SBVdS.lean`, `SBX.lean` | sj7b-g7 PASSED (AXIOMS OK 1501 modules / 53,214 decls, NONVACUITY OK 768) | `b8e548716854fda56156d72e8e06037c42ca2110eaf87a11371d43225d1e9e9a` |
| `8645da53d` | root imports of `SBVdS`, `SBX` | root builds (sj7b-b20) | |

### Done: the retarget at the restated bundle (`SBVdS`)

Coordinator note (sred-g41): the target is `BundleSG.J7DataTQS … εS` (the eleven covers guarded by `hcovL`'s guess and
no-collision premises; `hSide ≤ sideN·u + εS`) and `FinalCSJ3.jDeployedSU_knowledgeSoundF3`. `SBVdS`: `J7RestS`
(`J7DataTQS` minus `fH`, `hBr`, `hcsIO`), `J7RestS.toS`, `vdS3`, **`vdSS3`** (at `SBVd.b4SS`). `SBVd` stays as gated.

### Done: item 2, `hX` (`SBX`)

* The replay `PreOC` is fixed in SHAPE: **`PreOCS kc`** = `inPreD` at `vOCS`'s own prefix arguments (fresh keyed
  transcript, header `clsHdrOf`, `posOC`, IN-C decoder `decOS`, `bind_root`, IN-C's operations), then the continuation
  `kc b t0 d x : OC (Tr × List SiteJ × LaterP)` (reduction lane's: the census replay), returning `some (tr, ROOT, wc,
  fr)` with ROOT the decoded root `d.2.1` by construction.
* The block instances' reading: **`xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)`** (the census table at the any-label
  cut of the given log at the root bytes); pass it as `xJ` to `SBVd.b4SS`.
* **`hX_XfS`**: on every accepted run, `XfS … (PreOCS kc) s0 A G = jcXW (xJB …) (absOfC …) ((aProj s0 A).bind vOCS) …
  G`: exactly `vdSS3`'s `hX` at `X := XfS … (PreOCS kc) A`, for EVERY `kc`. Proof: `inPreD_split` (every `inPreD`
  with the same prefix arguments has log `C ++ continuation`, `C` asks the root absorb), `cutAt_cutAt` with
  `absAny_of_absOfC` (the chain reader's cut then the any-label cut is the any-label cut), `cutAt_append`.

### FINDING J7b-3 (block covers M/Sc/Rel/Lk/IO at S; no constant change)

The five v1 window cores the block covers go through (`WinCv.mCover`, `WinCvS.scCover`, `WinCvH.relHCover`,
`WinCvH.lkLCover`, `WinCvR.ioCover`, hence `CBKindJ.cbM_cover` … `cbIO_cover`) all take `hPm : maskVerify = maskField
pr.tag pr.S` and read the mask table through v1's two-query leaf (`Link.colsC`, `hms`). At S `maskVerify =
maskFieldR lrV2 tag 23` (`SBPar.jPkR_hPm`), so `hPm` is false and no v1 cover applies (the block analogue of FINDING
J7c-2). Options: (a) RECOMMENDED: twins of the five cores generic in the column extractor (`SWExt.ColEx`, `cxS` at
S; D109 leaf-generic), then the CBKindJ covers at `ev*G` with `hdec`/`hsq` at `JBlockAccG`; large (the cores and their
`jm_cover`/`Link` layer: several sessions). (b) at `lrV2` only: same size, no v1 reuse. `hcLater`: a twin of
`FinJ4F.hcLater_jB` at `LC := laterChainR lrV2` on the reduction lane's salted later window (`CenLatXSJ.ljCoverXS`),
side event `XwLS`; medium.

## Plan for the next session

1. Ruling on FINDING J7b-3; then `hcLater` at S (twin of `hcLater_jB` on `ljCoverXS`), then the cores per the ruling.
2. Window-system owner (flagged on the log): fix `Wf`/`off`/`Wd`/`chs` and the cover facts.
3. Keep `vdSS3` current; post `xJB`/`PreOCS` to the reduction lane (its `kc` carries `hPreM`/`hPreW`/`hPre_no_trace`/`qPre`).

## Session 6 (2026-12-07)

Merged `claude/seal-j7c` (`ce7ebab88`, sj7c-g4/g5: SWLam, SWBaseA/B, SWSatA/B) and `claude/seal-j7` (`b3b44f69e`, sj7-g50:
RepSRun, RepSRoot, BatFldSG) as `6273552ac`/`c9d29262f`, no conflict. Main line and `claude/seal-red` had nothing new.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `6273552ac`, `c9d29262f` | merges of `claude/seal-j7c` (sj7c-g5) and `claude/seal-j7` (sj7-g50) | no conflict | |
| `1b0632d00` | `JRunSoundClosure/SBLat.lean`, `SBMk.lean`, `SBMj.lean`, `SBMc.lean` | sj7b-g8 PASSED (AXIOMS OK 1513 modules / 53,376 decls, NONVACUITY OK 780) | `08df68cdbe6632e9269f8e08e537e3d75928c89fd09f7dddfdc3c2d51cb8402e` |
| `fea2ad675` | `JRunSoundClosure/SBMs.lean`, `SBMv.lean` | sj7b-g9 PASSED (AXIOMS OK 1515 modules / 53,401 decls, NONVACUITY OK 782) | `14d3929faab1a5730b99e17029c73e494382a7112a4465ad5e3acf327f6c4936` |
| `689e5e698` | root imports of the six | root builds (sj7b-b30) | |

### Done: item 1, `hcLater` at S (`SBLat`)

S's block instances fix `W2Good := fun _ => True` (`SBInst.b4FS`, exactly as v1's `AsmJ.jrun_knowledge_J` `hbi`), so
`SBVer.evLaterG LC … (jcAtH (jb4At … b4SS G k) fH G) G` is EMPTY at every later chain: `not_evLaterG_of_good`,
`hcLater_of_good` (field shape, every guard, every conclusion), `b4SS_W2Good`, **`hcLater_b4SS`**. The joint tower's
later rungs are charged in the census (`CenLaterAS.hLaterJ_AS` on `CenLatXSJ.ljCoverXS`), as at v1. So the planned twin
of `LaterEvW.hcLater_jB` on `ljCoverXS` is not needed for the bundle (it would need `W2Good ↔ W2GoodAS`, false at
`b4SS`); not built.

### Done: item 2 (part), the `M` core generic in leaf rule, later chain and extractor

* `SBMk`: `maskOkL_mFinal`, `maskL_subSt_of_ok`, `maskL_subSt_of_ok'` (twins of L22's `maskOk_mFinal`,
  `mask_subSt_of_ok`: the path check is never read), `maskOkL_of_field`.
* `SBMj`: `colsMG cx` (`colsMG_v1 : = Link.colsM` at `cxV1`, `rfl`), `colsMG_root`, `colsMG_cuts` (= `SWExt.colsG cx`
  at the statement's cut), `DmJG`, `GMJG`, `EvMJG` (`dmJG_v1`, `gMJG_v1`, `evMJG_v1`), `slotsAccJ_of_jAccWG`,
  `RunAccJL`, `run_accJG` (at `JAccWG LC`, `hPm : maskVerify = maskFieldR lr tag S`).
* `SBMc`: the extraction link `MExtL lr cx tag S … A Xm` (a deterministic fact proved per instance), `mExtL_v1` (v1:
  `lrV1`, `cxV1`, `Xm := EvXJ`), `jm_altG`, `jm_semG` (`msX` reading `SWExt.colsG cx`), **`jm_coverG`**.
* `SBMs`: S's instance: `blockVJS` (salted depth-12 checks of the first 256 columns, `256·(12+2)` queries), `EvXJS`,
  **`extract_fail_jmS`** (EXACTLY v1's `extract_fail_jm` RHS; constant unchanged), **`mExtL_S`**.
* `SBMv`: `EvMJFG` (`evMJFG_v1 : = WinBF.EvMJF` at `cxV1`), **`mCoverG`** (twin of `WinCv.mCover`).

Observation (not a finding): the Sc/Rel/Lk/IO cores (`WinCvS.scCover`, `WinCvH.relHCover`/`lkLCover`, `WinCvR.ioCover`)
use `hPm` ONLY through `WinCvR.goodOJ_acc` (the chain parse, via `run_accJ`); they never read the mask table. Their
twins need `goodOJ_accG` (a few lines from `SBMj.run_accJG`) and the restatement of their events at `JAccWG LC`
(`AccTJ`, `defCover`, `relCover`, `hlpCover`, `scCover`, `ioCover`), no extractor work.

### Named inputs of `D : SBVdS.J7RestS …` (for `vdSS3`) and status

* J7b: `hcLater` DONE (`SBLat.hcLater_b4SS`); `hcM` core DONE at S (`SBMv.mCoverG` + `SBMs.mExtL_S`, side event
  `SBMs.EvXJS`), the window plug open; `hcSc`, `hcRel`, `hcLk`, `hcIO` open; `fams`, `hFm`, `hW`, `h24`, `hlp`, the
  rung-gate data `iP iA f lbl lo hi hrg` (`SBGate.gateR_of_ops`) open.
* J7: `hcFirst` (gated: `BatFldSG.hcFirst_fldSG`, `Xw (.inr (k,.first)) := X0`; to plug); the window system (`Rm`,
  `Ks`, `off`, `Wf`, …, `Wd`, `chs`, `hround`, `hstab`, `hcovL`, …) open.
* J7c: `hcInLk`, `hcInSd`, `Xw`, `hSide`, `lkIn`, `lkOut`; J8: `hcOutLk`, `hcOutSd`, the replay listings `hR_hd`,
  `hT_hd`, `hA_hd`, `hP_hd`, `hpfx`, `hℓr`, `hposN`, `hrep` (J7's `RepSRoot` partial); reduction: `hU`, `bV`, `hv`, `nV`,
  `hnV`, `hA`, `hV`; `hX` done (`SBX.hX_XfS`).
* Instance data for `b4SS`: `msX := fun _ cu rt ts => Link.msOfTab U 23 (SWExt.colsG (cxS tag L h64) 23 cu.2.1 rt.2.1) ts`
  (so `hms` holds by `rfl`), `JMProf` at `S = 23`.

## Plan for the next session

1. The `M` plug at `DmJG`: twins of `WinM.mCs`/`mSk`/`mW_end`/`mW_event`, `WinBF.mFPlug_ev`, `CBKind.cbMJF_mv`/`cbM_ev`,
   `CBKindJ.cbM_cover` (extractor-generic; the window owner J7 fixes the window at S over them), then `hcM` at `b4SS`.
2. `goodOJ_accG`, then the Sc/Rel/Lk/IO cores at `JAccWG LC` (no extractor work) and `hcSc`/`hcRel`/`hcLk`/`hcIO`.
3. `hrg` and the gate data from `SBGate.gateR_of_ops`; `fams`/`hFm`/`hW`/`h24` at `jcLyJ`; keep `vdSS3` current.

## Session 7 (2026-12-07)

Merged `claude/seal-j7` (`a4c97e206`: sj7-g52 WinSWf/WinSEf, with `claude/seal-j7c` sj7c-g6..g8, `claude/seal-j8`
sj8-g54..g56 and `claude/seal-red` sred-g42) as `92e792f4a`, no conflict; `claude/seal-j7c`, `claude/seal-red`,
`claude/seal-j8` and the main line had nothing further. No existing file this lane depends on changed.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `92e792f4a` | merge of `claude/seal-j7` (sj7-g52) | no conflict | |
| none | no gate this session: disk at 39 GiB free (< 40), the guard queued every job; coordinator disk pause | | |

Status: NOTHING below is gated or committed. `SBMw` was checked (sj7b-c1, exit 0) and `SBMp` built (sj7b-b31, with
`SBMw`); both stay UNTRACKED in `formal/` (they compile; a gate will include them). `SBRc`, `SBRk`, `SBRg` were never
checked (sj7b-b32 queued on disk) and were moved out of `formal/` to the lane scratch directory `sj7b/drafts/` (with
copies of `SBMw`, `SBMp`). SHA-256: SBMw `acfc6b36…1faa`, SBMp `4398cf8f…3457`, SBRc `05f4dcca…57ed`, SBRk
`a4fac861…016e`, SBRg `c65e3d8c…3e13`.

### Drafted: item 1, the `M` window plug at `DmJG` (`SBMw`, `SBMp`)

* `SBMw` (twins of `WinM` / `WinBF`'s `M` lemmas at any extractor `cx`): `colsMG_stable` (the table is frozen once the
  first `hdrLen + 8` chain entries are logged: `cutO_stable`, extractor-free), `mCsG`, `mSkG` (`mCsG_v1`, `mSkG_v1`:
  `= WinM.mCs`, `mSk` at `cxV1`, by `dmJG_v1`), `mCsG_mem`, `mW_winG`, `mW_roundG` (charge `maskEps`, as v1),
  `mW_e_leG`, `mW_stabG`, `mW_startG`, `mW_endG`, `mW_eventG`, `evMJG_good`, `mFactsG`, `mStab0G`.
* `SBMp`: `cbMJFG_mv`, `cbM_evG` (twin of `CBKind.cbM_ev`), **`cbM_coverG`** (`hcM` AT A BLOCK: `SBVer.evMG LC` at
  `jcAtH bi fH G` gives the `M` window's `evWin` on the run prover or `Xm`; at S `Xm := SBMs.EvXJS` with
  `hext := SBMs.mExtL_S`, `hms` by `rfl` at `msX := fun _ cu rt ts => Link.msOfTab U 23 (colsG (cxS tag L h64) 23 cu.2.1
  rt.2.1) ts`), and the window for the window-system owner: **`wMG`**, `wMG_is`, **`wMG_ok`** (`WinOK` at cap
  `maskEps nFunctionals S`, twin of `WdRunJ.wM_ok`; so `ConstJ.capB .m` (`WdRunJ.capM_J`) still bounds it).

### Drafted (UNCHECKED): item 2, `hcSc` / `hcRel` / `hcLk` / `hcIO` at `JAccWG LC` (`SBRc`, `SBRk`)

* `SBRc`: `goodOJ_accG` (from `SBMj.run_accJG`), `AccTJG` (`accTJ_eqG`: v1's at `laterChain`, `rfl`), `EvHlpJG`
  (`evHlpJ_eqG`, `rfl`), `defCoverG`, `relCoverG`, `ioCoverG`, `hlpCoverG`, `relHCoverG`, `lkLCoverG`, `scCoverG`. The
  conclusions are v1's window events (`EvDefF`, `EvLkF`, `EvScF`), which read neither the acceptance nor the mask
  table, so v1's moves and plug-ins (`CBKind.cbDefF_mv` … `cbDef_ev`, `cbLk_ev`, `cbSc_ev`) apply unchanged.
* `SBRk`: **`cbRel_coverG`**, **`cbLk_coverG`**, **`cbIO_coverG`**, **`cbSc_cover4G`** (twins of `CBKindJ`'s at
  `evRelG` / `evLkG` / `evIOG` / `evScG LC`, `hPm` at `maskFieldR lr`, `hdec` / `hsq` at `JBlockAccG LC`).

### Drafted (UNCHECKED): item 3 (part), shape fields and spans at S (`SBRg`)

`famsS := famsLogUpW16U1`, `hFmS`, `hWS` (at `jcLyJ_mem`), `h24S` (`rfl`); `loSJ`, `hiSJ`, `hrgSJ` (`WdOkJ.loJ` /
`hiJ` / `hrgJ` at `rtSJ`, `nBS`), `loSJ_eq` / `hiSJ_eq` (`= hdrLenS k`, `hdrLenS (k+1)`), `loSJ_ops` / `hiSJ_ops`
(`gateR_of_ops`'s `lo`/`hi` at `c0 := 8 + 2 + |IN-C|`, `bl := nBS`); `hlpS` (the bundle's `hlp` := `EvHlpJG LC` at
the oracle-indexed block instance, helper start claims `HGd k` a parameter). `iP`, `iA`, `f`, `lbl` are the first-rung
count window's parameters: they must be the SAME values J7 passes to `BatFldSG.hcFirst_fldSG` (its `csT` window) and to
`hcovL`'s `ctInWR`; owner J7 (window system).

### Coordinator note answered: where the final theorem charges the later rungs

`FinalCSJ3` takes `hCen : prH (RunAcc ∧ ¬ CensusOK …) ≤ εCenJ qa + qa·uJ` and adds it in the chain closed by
`RunG.runCen_le_εJB`; `RunG.εCenJ q = q·fjQ·u + fjC·u + (q·capLJ·u + (bLJ + 18)·u)`, the last group being the later
rungs' census term (`CenLaterAS.hLaterJ_AS` on `CenLatXSJ.ljCoverXS`; at S `CenCenSJ.jcs_census_bound_J7_tightS` with
`CenLatJSJ.hLaterJ_instS`). So `hcLater_b4SS`'s empty block event is paid there. IN-C/OUT-C covers: owner J7c.

### Named inputs of `D : SBVdS.J7RestS …` after session 7 (owners)

* J7b: `hcLater` DONE (gated); `hcM` via `SBMp.cbM_coverG` (built, ungated) with `Xm := SBMs.EvXJS`; `hcSc`/`hcRel`/
  `hcLk`/`hcIO` via `SBRk` (unchecked); `fams`/`hFm`/`hW`/`h24`/`lo`/`hi`/`hrg`/`hlp` via `SBRg` (unchecked); instance
  facts still open at `b4SS`: `hdec`/`hsq` at `JBlockAccG (laterChainR lrV2)` (from `SBPar.sRS_core`/`sRS_hdecS`
  plus canonicity), `hlab`, J6's per-outcome facts (`hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`, `hvIO`, `hA`, `hB`,
  `hXs`, `hpolyC`, `hEvalN`, `hdeg`), and the helper start claims `HGd`.
* J7 (window system): `Wd` with its `M`/`Sc`/`Rel`/`Lk`/`IO` windows (`wMG` for `M`), `hw`/`hoff`/`hWr`/`hok`/`hrun`/
  `hlog` per window, `iP`/`iA`/`f`/`lbl` (the same values as in `BatFldSG.hcFirst_fldSG`), `Rm`, `Ks`, `off`, `Wf`,
  `chs`, `hround`, `hstab`, `hcovL`, …; `hcFirst` (`BatFldSG.hcFirst_fldSG`, needs the J7-24 twin for `k ≥ 1`).
* J7c: `hcInLk`, `hcInSd`, `Xw`, `hSide`, `lkIn`, `lkOut`. J8: `hcOutLk`, `hcOutSd`, replay listings (`hR_hd`, `hT_hd`,
  `hA_hd`, `hP_hd`, `hpfx`, `hℓr`, `hposN`, `hrep`). Reduction: `hU`, `bV`, `hv`, `nV`, `hnV`, `hA`, `hV`. `hX` done.

## Plan for the next session

1. When the guard admits jobs: build `SBMw`, `SBMp` (in `formal/`); copy `SBRc` into `formal/` and build it, then
   `SBRk` (imports `SBRc`, `CBKindJ`) and `SBRg` (imports `SBHBr`, `SBRc`, `WdOkJ`, `AsmJ`, `RunShapeShieldU1`), from
   `sj7b/drafts/` (if the scratch was cleared, rewrite them from this record: they are mechanical twins). Gate sj7b-g10
   on all five, commit, root imports, post `cbM_coverG`/`wMG_ok`/`cbRel_coverG`/`cbLk_coverG`/`cbIO_coverG`/
   `cbSc_cover4G`/`hlpS`/`loSJ`/`hiSJ`/`hrgSJ` to J7.
2. The instance facts at `b4SS` above (`hdec`, `hsq`, `hlab` first), then field-form `hcM`/`hcSc`/`hcRel`/`hcLk`/`hcIO`
   at `b4SS` with the window data as named inputs; keep `vdSS3` current.

## Session 8 (2026-12-08)

The lane was handed back to this lane after the privacy-lane hand-off made no commits. Switched the worktree from
`agy/j7b` to `claude/seal-j7b` (same commit `3c29e9213`); merged `claude/seal-red` @ `601a3007f` (gated sred-g59, with
`claude/seal-j8`'s gated work) as `4b8e95d58`, no conflict, no existing Lean file changed. The main line had nothing new;
`claude/seal-j7c` had announced no gated work.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4b8e95d58` | merge of `claude/seal-red` (sred-g59) | no conflict | |
| `c85c9d098` | `JRunSoundClosure/SBMw.lean`, `SBMp.lean`, `SBRc.lean`, `SBRk.lean`, `SBRg.lean`, `SBLw.lean`, `SBLs.lean`, `SBVw.lean` | sj7b-g10r PASSED (AXIOMS OK 1702 modules / 57,293 decls, NONVACUITY OK 969 owned; first attempt sj7b-g10 refused on disk, not content) | `5a713896f541bff044b3d928f48b405418849aa58a329d395a229019d42d960a` |
| `55880ffba` | root imports of the eight | root builds (sj7b-b38) | |

### Audit check of the session-7 drafts (S's actual objects)

`SBMw`, `SBMp`, `SBRc`, `SBRk`, `SBRg` are generic in the leaf rule `lr`, the later chains `LC` and the extractor `cx`;
their S instances are at `maskFieldR lrV2 tag 23` (`SBPar.jPkR_hPm`), `LC := laterChainR lrV2`, `cxS`, `SBMs.EvXJS` /
`mExtL_S`, `fHS = firstBlockR lrV2`, `SBHBr.rtSJ` / `nBS`. The only v1 objects named are the `rfl` twin checks
(`accTJ_eqG`, `evHlpJ_eqG`, `mCsG_v1`, `mSkG_v1`), none "at S". All five built unchanged (sj7b-b33).

### Done: the W2Good ruling and `hcLater` (`SBLw`, `SBLs`, `SBVw`)

* `SBLw`: **`W2GoodAS`** (`W2GoodB` at `CenSrcSJ.Vw2AS`), `towerStepG_w2L` (hand-off AND an accepting later chain, every
  `lc`), `evLaterG_unpack`, `not_evLaterG_of_w2`, **`hcLater_jBS`** (twin of `LaterEvW.hcLater_jB` at `laterChainR
  lrV2`, `lj_decR`, `CenLatJSJ.LaterFactsES`, `CenLatXSJ.ljCoverXS`: the window `(.inr (k, .later))` fires or `Xo ∨
  XwLS`), `fitsB_2p20` (the salted fits of `laterV2`'s four shapes at `2^20`).
* `SBLs`: `b4W`, **`w2S`** (block `k`'s `W2GoodAS` at its own `jp` with first rung `fHS`, its own prover, `laterV2.w2`
  at `(cfg.pubAt sJ).tags`, radius `e2`), **`b4SSw`** (`SBVd.b4SS` with `W2Good := w2S`), `b4SSw_hW2` (`Iff.rfl`),
  `b4SSw_hLat`/`hTgs`/`hNtt`/`hbiA`/`jp`/`jpos` (`rfl`), `b4SSw_run`, `b4SSw_log`; `laterV2`'s shape facts (`hn2V` …
  `hBrV`, `hgeo2V`/`hgeo3V` at NTT `≥ 18`).
* `SBVw`: **`vdSS3w`** (`SBVdS.vdS3` at `b4SSw`; every value equation discharged).
* `SBLat.hcLater_b4SS` (at `W2Good := True`) is superseded; `vdSS3w` replaces `vdSS3` as the `vd` input.

`hcLater` at `b4SSw` is `SBLw.hcLater_jBS` with `bi := b4SSw … k`, `Ar := P.bind (vOCS …)`, `fk := fOutT o0 k`,
`(s2, s3, sB) := laterV2`'s, the instance premises above, and named inputs: the window `hwin` at the salted extractors
and `hsh` (window system, owner J7), the first rung's `J` values `hp`/`heF`/`hm2`/`ht0` (J7, as for `hcFirst`), BASE's
labels `hM0`/`hl0`/`hmP0`/`hlP`, `18 ≤ nttLog`, and the facts provider `hF` at `LaterFactsES` (as v1's `hcLater_jB`
and the reduction lane's `hLaterJ_instS`). `Xo := Xw (.inr (k, .later))` with `XwLS … ⊆ Xw (.inr (k, .later))` (Xw:
owner J7c).

### Constant (posted): windows unchanged; per-block side events a NEW term (FOR VICTOR)

The per-block later windows are already charged: `ConstJ.capB .later = 2^18 + 1` in the per-query max and
`budNC (.inr (k, .later)) = budB .later` per block in `ConstJB.totCB` (`hbT_NC`; the bundle's `hTwL`). The per-block
side events `XwLS` (four salted extraction failures per block, `CenSrcSJ.xwLS_bound`) are NOT in `ConstJ.sideN` (IN-C,
OUT-C openings and the joint tower only); v1 never charged them because its `W2Good` was `True`. Bound: `26 ·
4 · (collBound T Dig + (2T² + 2T)/2^256)`, about `260` units of `2^-128` at `T ≤ 2^64` (`≈ 2^-120`); room under
`2^33` units after `FixNXS.fixNX_le`: `1,134,790,546`. So `≤ 2^-95` still holds, but it is a new term: FOR VICTOR
before it is used (charge it in `εS` / `sF`, or in `sideN`).

## Plan for the next session

1. On Victor's ruling: the per-block `XwLS` term in `hSide` (with the Xw owner J7c).
2. Field-form `hcM`/`hcSc`/`hcRel`/`hcLk`/`hcIO` at `b4SSw` from `SBMp.cbM_coverG`, `SBRk` (window data named inputs,
   owner J7); the instance facts `hdec`, `hsq`, `hlab` at `JBlockAccG (laterChainR lrV2)`; keep `vdSS3w` current.

## Session 9 (2026-12-08)

Merged `claude/seal-red` @ `113c906a0` (`668540a56`), `claude/seal-j7c` @ `f640c88ce` (sj7c-g9, SWTru, SWInCP;
`7f491c34d`) and `claude/seal-j7` @ `8e3dcd783` (sj7-g53, BatRA/BatZ*; fast-forward). No existing Lean file changed
(`git diff --diff-filter=M` on `formal/`: the root file only).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `c832ef824` | `JRunSoundClosure/SBBg.lean` | sj7b-g11 PASSED (AXIOMS OK 1728 modules / 57,527 decls; NONVACUITY OK 995 owned) | `479fd7edc35a693630a2cdd5a168cd1e28cc4a349a3657f307bbdcf4d6a548f7` |
| `41bd61488` | root import of `SBBg` | root builds (sj7b-b42) | |
| `54c8f5d70` | `JRunSoundClosure/SBDc.lean` | sj7b-g12 PASSED (AXIOMS OK 1729 modules / 57,545 decls; NONVACUITY OK 996 owned) | `d0ed331149e1864686aa2712b02b77a7947122616cf93553c4c559d9c4d26b5c` |
| `85dc7f64c` | root import of `SBDc` | root builds (sj7b-b44) | |
| `29fae98d4` | `JRunSoundClosure/SBHs.lean` | sj7b-g13 PASSED (AXIOMS OK 1730 modules / 57,557 decls; NONVACUITY OK 997 owned) | `6ead22119f6958062e4034a9b13bdbbff10ee27c9aed1ba98314420daee4fe46` |
| `04af52f3e` | root import of `SBHs` | root builds (sj7b-b46) | |

### Done: item 1, `BatchGood` from `W2GoodAS` for J7 (`SBBg`)

* **`jAccWG_w2R`**: the twin of `BatW2G.jAccWG_w2` at every leaf rule `lr` and table reader `Vw2` (same positional
  arguments; `hPm` at `maskFieldR lr`, `hf` at `firstBlockR lr`, `hr` at `firstBlockReplayR lr`; proof v1's with
  `BatRA.t5_vSJR`).
* **`jAccWG_w2AS`**: at `SBLw.W2GoodAS` / `CenSrcSJ.Vw2AS`.
* **`batchGood_b4SSw`**: at S's actual objects (block `k` of `b4SSw`, its own `W2Good`, `laterChainR lrV2`, `fHS`,
  `firstBlockReplayR lrV2` at `cfg.pubAt sJ`'s tags / `blockFirstGeometry` / block key / NTT size / `allowZero = true`,
  `jPkR_hPm`, W2's shape `laterV2.w2`, radius `e2`). Remaining premises: the acceptance, `pr.tag = stageTag`,
  `pr.S = 23`, the core's slot count at most the geometry's, the executable's decode / bind / replay values.
* NV: at the salted table on the empty log (zero table) the zero batch is `BatchGood`; failure control: the
  zero-weight batch with target `fp2U` is not.

### Done (gate sj7b-g12): item 3 (part), `hdec` at S (`SBDc`)

* `RecQ` (every recorded output is `o0` or its core satisfies `Q`); **`spLoopF_q`**, **`vSingOCF_q`**,
  **`vOCJsTG_q`** (the recording pass, generic in authenticator and decoders: via `VSingT.vSingOCT_proj`);
* **`decS_cs`**: S's frame decoder (`SBAuS.decFrameOCA lrV2OC` at any statement) returns canonical cores of `jpS`'s
  block shape (`decFrameOCA_run`, `SBPar.decodeFrameR_ref`, `ReplayDec.jcDecFrame_canon_shape`);
* **`vOCS_rec`**, **`hdecS`**, **`hdecS_bi`** (`hdec` in `cbM_coverG`'s form at any block instance whose prover,
  header length and parameters are S's block `k`'s). Named premise: `o0.1.1 = []` (a choice of the bundle's default
  output, as in `RunHdJ`; then the acceptance's header length `hdrLenS k > 0` excludes `o0`).

### `hlab` at S

J7's window system fixes `Rm := fun _ => false` (`WinSWf.hfit_S`), so every cover's `hlab` is `fun _ _ _ => rfl`.

### D-field owners for `vdSS3w` (posted on the log)

See the log entry of this session ("D-FIELD OWNERS"). J7b's remaining fields: the five field forms at `b4SSw` and
`hsq`; `hlp`'s helper start claims `HGd`.

### Done (gate sj7b-g13): `hsq`, part 1, the pass-level count (`SBHs`)

* `RecJ`, `HdQ` (a header of `c0 + m·cL + 2` operations and `s0 + m·cS` squeezes for some `m ≤ i`);
* **`spLoopF_cnt`** (the loop grows by whole decoded blocks; every recorded header satisfies `HdQ`), **`vSingOCF_hd`**
  (the pass, with IN-C's counts `hin` on decoded segments; the default branches record `o0` only),
  **`vSingOCF_hsq`**: a recorded header of the run's length `|hdr| + 2 + inLen + k·cL + 2` has exactly
  `sqN hdr + inSq + k·cS` squeezes (`0 < cL`, `o0.1.1 = []`). Twin of `HdrRep.jcRep_hsq` on `VSingF.vSingOCF`.

## Plan for the next session

1. **`hsq` at S, part 2** (`SBHs2`): (a) the projection: block `k`'s output of `vOCS` is `vSingOCF`'s record at
   `blkOC := fun j fr t => prj (blkOCJT (auLeaf lrV2OC.oc) …)` (`VSingT.vSingOCT_proj`, as in `SBDc.vOCJsTG_q`);
   (b) `hc` at S: `TwTerm.prj_jcBlkOCT` (termOC := `prj ∘ jcTermOCHT`, `hT := rfl`) turns the block computation into
   `jcBlkOC J (fun _ => 23) … (jcSrcOCs …)`, then `RunBrM4H.jcBlkOCS_count` (check `jcSrcOCs` vs `jcSrcOC`) with
   `jpS_hdefA`/`jpS_hdefH`, `hd0` (a choice of `d0`) and the frame shape from `SBPar.sRS_hdecS`-style decode facts
   (`SBDc.decS_cs` route); (c) `hin` at S: twin of `InCnt.jcInC_count` at `RtIncL lrV2` (fields `hgt`, `hgeomL`,
   `hpre`, `hpsq` exist; `icsDS hL20 cfg s`); (d) `hdrLenS k = |hdr| + 2 + (jIncPart (pDS cfg)).len + k·cL + 2`
   (`jBlksLen_const`-style, with `nBS` constant `cL`) and `pr.hdrSq := sqN hdr + (jIncPart (pDS cfg)).sq + k·cS`;
   then `hsq` in `cbM_coverG`'s form.
2. Field forms of `hcM`/`hcSc`/`hcRel`/`hcLk`/`hcIO` at `b4SSw` (window data named inputs, owner J7; `hdec` by
   `SBDc.hdecS_bi`, `hlab` by `rfl` at `Rm := fun _ => false`, `hsq` by item 1, `hms` from the choice `msX := fun _ cu
   rt ts => Link.msOfTab U 23 (colsG (cxS tag L h64) 23 cu.2.1 rt.2.1) ts`, `Xm := SBMs.EvXJS`, `hext :=
   SBMs.mExtL_S`).
3. Keep `vdSS3w` current; "J7b VD READY" when every D field has a constructed value whose premises are shown
   satisfiable at S.

## Session 10 (2026-12-08)

Merged `claude/seal-j7` @ `0398f9b4a` (sj7-g55..g58: BatRE, BatRX, BatRJ, BatRD, BatRS; with `claude/seal-j8` sj8-g81..g84
and `claude/seal-j7c` sj7c-g10) and `claude/seal-red` @ `223bbed79` (sred-g61..g63: FixNXS3, OpnXS, OpnAlS); both
merges clean, no existing Lean file changed (`git diff --diff-filter=M` on `formal/`: the root file only).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `09b2b2e5e`, `b0451340e` | merges of `claude/seal-j7`, `claude/seal-red` | no conflict | |
| `bc84ec90f` | `JRunSoundClosure/SBHs2.lean` | sj7b-g14 PASSED (AXIOMS OK, 1760-module scope; NONVACUITY OK 1024 owned) | `6b6074dd927b68c41a103b323fdb46d720269a33b600cc505bf6cfe3ca261b06` |
| `c1d7e9d80` | `JRunSoundClosure/SBFm.lean` | sj7b-g15 PASSED (AXIOMS OK; NONVACUITY OK 1025 owned) | `5dc822f93463ec9819559f0d9e82cac918494d78ff602deedfb2fd6c1859f996` |

### Done (gate sj7b-g14): item 1, `hsq` at S (`SBHs2`)

* Counts at S (the leaf rule changes none of v1's): `jPkR_draws`, `jpS_slots_len`, `jpS_shape` (1258 / 819),
  `jpS_defOff`, **`nBS_c`** (`nBS k = 1551`), **`jpS_blk`** (`jcBlkSq = 1091`, `jcBlkLenD = 1553`), **`hdrLenS_eq`**
  (`8 + 2 + inLen + k·1553 + 2`), `pDS_len` (`602`).
* **`vOCJsTG_hsq`** (`SBHs.vSingOCF_hsq` on `vOCJsTG`, generic), **`blkS_count`** (`prj (blkOCJT …)` at `jpS`/`nBS` on
  every frame S's decoder returns at ANY statement: `TwTerm.prj_jcBlkOCT`, `SrcSkip.jcBlkOC_run_src` +
  `jcSrcOCs_run_eq`, `RunBrM4H.jcBlkOCS_count`, frame shape by `decodeFrameR_ref` / `jDecFrame_shape`; premise `hd0`),
  **`hinS`** (IN-C: J7's gated twin `RepSInv.jcInC_countL` at `icsDS` already is the planned twin, so no new twin was
  written), **`vOCS_hsq`**, **`hsqS_bi`** (`hsq` in `cbM_coverG`'s form).
* **`prMS`** (`M`'s `JMProf` at S's block `k < 26`: tag `cfg.P₀.stageTag`, `S = 23`, `hdrLenS k`, `inSq + k·1091`;
  `hlen`/`hsq` proved from `pDS_len`, `OutPadS.part_sq_le`), `prS_hdrLen`, `prS_hdrSq` (`rfl`), **`prS_hPm`**. (The
  three lemma names keep the `prS_` prefix; the profile is `prMS`.)
* `d0F` / `d0F_hd0`: a default source value meeting `hd0` (choice for the bundle).

### Done (gate sj7b-g15): item 2 (part `M`), `hcM`'s field form (`SBFm`)

* **`cbM_coverS`**: `SBMp.cbM_coverG` at any S block instance with `hpr`, `hPm`, `hgt`, `hgeomL`, `hms`, `hext :=
  SBMs.mExtL_S`, `hdec := SBDc.hdecS_bi`, `hsq := SBHs2.hsqS_bi`, `hlab` (from `hRw : ∀ l, Rw l = false`) DISCHARGED.
* `msXS` / `msXS_hms` (the instance's `msX` choice, `rfl`); **`hcM_SS`**: the field `J7RestS.hcM` at `b4SSw` (three
  run guards unused, any `Ap`); named inputs by owner as posted on the log; **`ownSat`**: this lane's own premises
  (`hL20`, `hL64`, `h64`, `hr`, `hd0`, `h0`, `hmsX`, `hRw`) hold at `Lq = 2^20`, `d0F`, `SBDc.fxO`, `msXS`,
  `Rw := fun _ => false`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `2eb9c26d2` | `JRunSoundClosure/SBHg.lean` | sj7b-g16 PASSED (AXIOMS OK, 1761-module scope; NONVACUITY OK 1026 owned) | `a092425d9f555c738f94152581e0495b787a2cdb1adbb34b0af75b6fabab3135` |
| `bc3d2b75f` | root imports of `SBHs2`, `SBFm` | root built in gate sj7b-g16 | |
| `9e0f1ffe3` | `JRunSoundClosure/SBIs.lean` | sj7b-g17 PASSED (AXIOMS OK, 1762-module scope; NONVACUITY OK 1027 owned) | `bd85c1d51a8185fad08493c36ba68b7365bfcb37eeeded426a7b34291271f6c0` |
| `e11fb3a7c` | root imports of `SBHg`, `SBIs` | root builds (sj7b-b51) | |

### Done (gate sj7b-g16): item 3, `hlp`'s helper start claims (`SBHg`)

* **`HGdS4`**: the start claims at a four-cut block instance, literally `FourCut.D4R.jcBlk4NH_R`'s `HGd` field
  (`HGdU1` over `dtU1 … (xcU1 … D4 …) (pwcU1 … D4 …)`, `D4 := fun cu rt => jcDof4R P hlc RD rE QE XE4 cu [] none rt`),
  so the per-outcome facts `hgdH` / `hhr` written for that family speak about the same predicate;
* `b4SSw_hdr` (S's draws are W16R2's), **`HGdSS`** (at `b4SSw`'s block `k`, the bundle's `RD`, `rE`, `QE`, `XE4`;
  J7's interface `RD := BatRS.jcRJS ..`), **`hlpSS`** (the bundle's `hlp` = `SBRg.hlpS` at `laterChainR lrV2`, `b4SSw`,
  `fHS`, `HGdSS`), `hlpSS_eq` (`rfl`).

### Done (gate sj7b-g17): item 2 (common part), the covers' instance premises at S (`SBIs`)

`hprS`, `hPmS`, `hgtS`, `hgeomLS`, **`hgeomS`** (degrees `≤ 64 < gP`), **`hdecS1`**, **`hsqS1`** (one-oracle forms of
`hdecS_bi` / `hsqS_bi` at `prMS`), `hlabS`, **`hjposS`** (`9 < hdrLenS k`), `hL81S`: every instance premise of
`SBRk.cbRel_coverG` / `cbLk_coverG` / `cbIO_coverG` / `cbSc_cover4G` (and `SBMp.cbM_coverG`) at any S block instance
(`cbSc_cover4G` takes a `BlkInst4`: apply them to `b4.base`, same `A`, `hdrLen`, `jp`).

### Item 5: the census data `co` (scope estimate only; posted, not built)

`FinalCSJ3`'s `co` is, for every `q`, `A` with `A.Bounded q`, `q < 2^100`, a `CenOpAS.J7CenOpS … (tgS cfg) (kJS cfg) 21
PreOC (aProj s0 A) q`: about 80 fields in three groups. (a) The replay `PreOC` (`qPre`, `hPre`, `hqPre`,
`hPre_no_trace`, `hPreM`, `hPreW`): at `PreOC := SBX.PreOCS kc` with the reduction lane's continuation `kc`;
`QCntS.qPreS` / `qPreS_le` give `qPre`, `hqPre`; `hPreM`/`hPreW`/`hPre_no_trace` are replay-equality and log facts of
`kc`. (b) The joint first rung `Jc : JFirst …` and its table data (`a₃F`, `labF`, `mw`, `tsOf`, `dVr`, `dur`, `dVn`,
`dun`, `dDn`, `dMn`, `kk`, `aB`, `aP`, `hasMsgB`, `labB`, `relB`, `hmP`, `labP`, …). (c) The census window system
(`Rcen`, `KsCen`, `offCen`, `stCen`, `WfCen`, `WdCen`, `chsCen`, `hwinCen : IsLWinK2 …`, `hchsCen`, `ℓCen`, `nVCen`,
`BCen`, `hBCen`, `hBle`, `qaLater`, `hArCen`, `Vx`, `rW`, `r3f`, `rBf`, `rMf`, `TV`, `hCmV`, `hTV`, `hnV63`) and the
facts provider `hFCen` (a `CenLatJSJ.LaterFactsES` on every accepting run outside `W2GoodJS`). No instance of
`J7CenOpS`, `J7CensusAS` or v1's `J7CensusA` exists anywhere in the tree, so this is a from-scratch construction
(the joint tower's first rung data, a fourth window system, the later facts provider): estimate 2,500-4,000 lines,
several sessions, after the reduction lane fixes `kc` and with the census window owner's choices. It does not fit
this session; not started.

### `vdSS3w` (item 4) status

Not assembled: of this lane's fields `lo`/`hi`/`hrg`/`fams`/`hFm`/`hW`/`h24` (`SBRg`), `hlp` (`SBHg.hlpSS`),
`hcLater` (`SBLw.hcLater_jBS`) and `hcM` (`SBFm.hcM_SS`) are in field form; `hcSc`, `hcRel`, `hcLk`, `hcIO` have every
instance premise discharged (`SBIs`) but no field form yet at `b4SSw`. Their remaining inputs are the window system's
(J7) and the per-outcome facts of the block algebra (`hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`, `hvIO`, `hA`, `hB`,
`hXs`, `hpolyC`, `hEvalN`, `hdeg`, `DR`, `DH`, `Alk`, `T`, `mlk`, IO data): these have NO owner today (v1's were in
`FourCut.D4R.jcBlk4NH_R` / `BlkAsm4`; at S the twins at `RD := jcRJS`, `lrV2` are unwritten). Flagged to the
coordinator.

## Plan for the next session

1. Field forms `hcSc_SS`, `hcRel_SS`, `hcLk_SS`, `hcIO_SS` at `b4SSw` (pattern of `SBFm.hcM_SS`; instance premises from
   `SBIs`; `cbSc_cover4G` at `b4SSw k` itself (a `BlkInst4`) with `hdec`/`hsq` via `SBIs` at `(b4SSw k).base`).
2. Then `vdSS3w`'s constructor from this lane's fields (other lanes' fields named inputs, by owner); show own
   premises satisfiable at S (`SBFm.ownSat` pattern); post "J7b VD READY (own fields)".
3. On the coordinator's ruling: the owner of the per-outcome facts at S (twins of `D4R.jcBlk4NH_R`'s discharges at
   `RD := jcRJS`); `co` per the estimate above.

## Session 11 (2026-12-08)

Merged `claude/seal-j7` @ `ab794a5f1` (sj7-g59: BatSP … BatST; contains `claude/seal-j8` @ `f96b0826e` sj8-g85 and
`claude/seal-j7c` @ `f412fe533` sj7c-g10..g12) and `claude/seal-red` @ `c65e594d2` (sred-g64..g66); both clean, no
existing Lean file changed (`git diff --diff-filter=M` on `formal/`: the root file only).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `406275ca1`, `4afe4f172` | merges of `claude/seal-j7`, `claude/seal-red` | no conflict | |
| `d404c7511` | `JRunSoundClosure/SBPo.lean` | sj7b-g18 PASSED (AXIOMS OK, 1778-module scope; NONVACUITY OK) | `554f02a809cca3542da6914214592f9c54289dd718ffe04ec50f279219ece166` |
| `5bd60d938` | `JRunSoundClosure/SBPo2.lean`, `SBPo3.lean` | sj7b-g19 PASSED | `4653f71dcf80094804a45d0eff3e2eb44169bac3a4ab042b3d4a1f88c14b6790` |
| `af825e8aa` | `JRunSoundClosure/SBFr.lean` | sj7b-g20 PASSED | `9d2dae34bb67d130daeae2656160cc7533da7f0282ce30d38a8f7572987e1277` |
| `7c135890c` | root imports of `SBPo`, `SBPo2`, `SBPo3`, `SBFr` | root built in sj7b-g20 | |

### Done: item 1, the per-outcome fact twins at S (`SBPo`, `SBPo2`, `SBPo3`)

* `SBPo` (any later chain `LC`): `AccTJ4G` (v1's `AccTJ4` at `SBRc.AccTJG LC`; `accTJ4G_v1` `rfl`), `jcSlotsDef_ofG`,
  `jcAccTJ_unmaskG`, `jcSchedVan_of_formG`, `jcAlg_hvRG`, `jcAlg_hvHG`, `jcAccTJ4_maskedG`, and the diagonal fields
  `jcHvR4HG`, `jcHvH4HG`, `jcHbr4HG`, `jcHgdR4HG`, `jcHgdH4HG`, `jcBga_canonG`, `jcHhr4HG` (`hdec` at
  `JBlockAccG LC`). v1's facts read the acceptance only through the slot loop (`JAccW`'s 7th component), the block
  acceptance and `OpenTrue`; `JAccWG LC` has the same components, so each twin is v1's proof.
* `SBPo2`: `D4R.jcBlk4NH_R`'s assembly at `SBPo`: `hvR_R`, `hgdR_R`, `hvH_R`, `hgdH_R`, `hbr_R`, `hhr_R` over the
  per-role family `jcDof4R` (any `RD` with `hρA`, `hVA`; instance equations `hxtE`, `hF4`, `hcs`).
* `SBPo3`: S's installed parameter facts at `jPkR lr …` (`jPkR_kindS`, `jPkR_defS` for `k < 26` via
  `SBPar.jPkR_defineV1` and v1's `jcPkAt_define` / `jcPbJ_hPk` at `cfg.hStmt₀`, `jPkR_lscS`, `jPkR_hNs`), S's mask
  rows `RmS` with `hlinS` (at `SBFm.msXS`, width 512), `bS` (`b4SSw` at `ioIn/ioOut := cfg.P₀.ioIn/ioOut`, an instance
  choice), `bS_hsl`, `bS_hdef`, `bS_hNs`, `bS_hdec`; `ownSatPo`: `hρA`, `hVA` at `BatRS.jcRJS` (`kr = 7`), `hlin` at
  `RmS`/`msXS`, `h0` at `SBDc.fxO`.

### Done: item 2 (part), `hcLk` per block at S (`SBFr.cbLk_coverS`)

`SBRk.cbLk_coverG` at `(b4SSw … k).atG … G` with `Alk := AlkS`, `T := TU1`, `mlk := mlkS`, `HGd := SBHg.HGdS4` (the
bundle's `hlp`), `hbr`, `hhr` and every instance premise discharged. Remaining named inputs: J7's window data.

### FINDING (J7b-hdr1), posted on the log

`SBRk.cbRel_coverG`'s `hdr1` (every schedule slot has a draw) is FALSE at S's (and v1's) `Rel` union schedule: slot
`20` (0 draws, `shieldDrawList`) is in relation layer 0 and the helper layer (`SBFr.shieldDraws_20`, `relKs0_20`).
Resolution (a), mine, no constant change: restrict each layer to the slots with draws (`SBFz.drawF`); a zero-draw
slot's start claim follows from its zero-check on every accepting outcome (`SBFz.drawF_gd`, `gd_of_drawF`,
`rs_some_of_acc`); `SBFrR.cbRel_coverS` is the cover at the restricted union `DSF`. J7's `Rel` window must be built
at `DSF` (not at `DSb`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `311f0f869` | `JRunSoundClosure/SBFz.lean`, `SBFrR.lean` | sj7b-g21 PASSED (AXIOMS OK, 1783-module scope; NONVACUITY OK 1048 owned) | `30cd221b06b88a5d76fc9e1bd5b19fa11db04238693008f849f196f58c16ddae` |
| `2c703c945` | root imports of `SBFz`, `SBFrR` | root built in sj7b-g21 | |
| `917d1cd92`, `41ad3f9e9` | `JRunSoundClosure/SBFl.lean`; root import of `SBFl` | sj7b-g22 PASSED (1784-module scope; NONVACUITY OK 1049 owned) | `18b29bb81e059ec4947a4069b1782288d27edb5bbcb123face85ba805ea89b06` |

### Done: item 2 (part), the fields `hcRel_SS`, `hcLk_SS` (`SBFl`)

`SBVdS.J7RestS.hcRel` / `hcLk` at `b4SSw` (at `ioIn/ioOut := cfg.P₀.ioIn/ioOut`, `fHS`, `laterChainR lrV2`, `hlp :=
SBHg.hlpSS`) without the three unused run guards, at any run prover computation `Ap`; `Or.inl` (no `Xw`). Named inputs:
J7's window data per block (`Rel`'s `hw` AT `SBFrR.DSF`), this lane's satisfiable choices.

### Open (status)

* `hcSc` at S: per-block cover inputs all available EXCEPT `hEvalN`, which needs the IO agreement `hIO : JcIOAgree U P ev
  k (xc4J xJ ..) (jcDof4R ..)` (v1: open under ruling (i), never discharged); `hpolyC` (`defineS_polyC` at
  `bS_hdef`), `hdeg` (`EvJ4.jcHdeg4_polyS` with `progW16_shieldU1_okP`; needs `0 < endpointLogN` at `jPkR`) are
  routine. Asked the coordinator for the IO owner.
* `hcIO` at S: `hvIO`, `hA`, `hB`, `hXs` reduce to the choice of the endpoint matrices `XE4` against `xJ`, `ev` (same
  ruling (i) question); `hvIO` needs a twin of `RunBlkU1Spec.formAt_ioDefSchedB_u1_of_sameAH` for slots 21/22 over
  `jcDof4R` (plane of `XE4`'s `.inp`/`.out` in place of `bndPl`).
* `vdSS3w` assembly, "J7b VD READY (own fields)": after Sc and IO.
* census data `co`: waits for `kc` (reduction lane) and the IO ruling.

## Plan for the next session

1. On the coordinator's IO ruling: `hcSc` per block and field (`hpolyC`, `hdeg`, `hEvalN` with `hIO` named or
   discharged), then `hcIO` (FormAt twin for slots 21/22 over `jcDof4R`, `hA` via `piB`, `hB`/`hXs` at the `XE4`
   choice).
2. `vdSS3w` constructor from this lane's fields (`SBRg`, `SBHg.hlpSS`, `SBLw.hcLater_jBS`, `SBFm.hcM_SS`,
   `SBFl.hcRel_SS`, `SBFl.hcLk_SS`, Sc, IO), other lanes' fields named by owner; satisfiability at S; post "J7b VD
   READY (own fields)".
3. Census data `co` once `kc` is posted (plan the file split on the log first).

## Session 12 (2026-12-08)

Merged `claude/seal-red` @ `c6e280fb7` (sred-g69: KcS, KcSB), `claude/seal-j7c` @ `1bb56c363`, `claude/seal-j7` @
`73e05e92a`, `claude/seal-j8` @ `829a95635`; all clean, no existing Lean file changed.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `18ff127ce` | `JRunSoundClosure/SBIa.lean`, `SBIb.lean`, `SBIc.lean` | sj7b-g23 PASSED (AXIOMS OK, 1813 modules; NONVACUITY OK 1080 owned) | `53fdc700a94091a2d650635c3f6f9fdc8a3e203d99b88dd324e0f7bee674899d` |
| `b9ad1818b` | root imports of `SBIa`, `SBIb`, `SBIc` | root built in sj7b-g24 | |
| `01cdbebae` | `JRunSoundClosure/SBId.lean`, `SBIe.lean`, `SBIf.lean` | sj7b-g24 PASSED (AXIOMS OK, 1816 modules; NONVACUITY OK 1083 owned) | `b691ee2cb44d00c08294db5916adc2e2a76ac9e955ef496c7335f01144783ba3` |
| `f1eb92f19` | root imports of `SBId`, `SBIe`, `SBIf` | root built in sj7b-g25 | |
| `d268d9913` | `JRunSoundClosure/SBVa.lean` | sj7b-g25 PASSED (AXIOMS OK, 1817 modules; NONVACUITY OK 1084 owned) | `9ecd713728e202880b2fbce1ac54aa174b13a99d29e2a578b84ae820c0d38d3d` |
| `2cf81ad38` | root import of `SBVa` | root builds in the next gate | |

### Done: the IO agreement (ruling: this lane's), `hcSc` at S (`SBIa`, `SBIb`, `SBIc`)

* The endpoint matrices are laid out FROM J's matrix (`SBIa.ioMat`: plane `siteRow s` in rows `0..31`, the site's mask
  pair in rows `mr`, `mr + 1`); **`SBIa.claimSem_ioMat`**: `claimSem` of the endpoint table's `build_claim` on that layout
  is `ioSem U jcsEv X s` (canonical point of length 19, any coefficients).
* `SBIb`: canonical-challenge twins `JcClaimsAgreeC`, `jcSlotEvalN_congrC`, `jcHEval4_polySC`, `JcIOAgreeC`,
  `jcAgree_withIO4C` (v1's `JcIOAgree` quantified over every `rho`, `es`; `SlotEvalN` reads only canonical points);
  the program's endpoint tables (`progU1_inpTab`, `progU1_outTab`); **`hIOC_U1`**; the instance choices `XE4S`, `rES`,
  `QES`.
* `SBIc`: `XE4Sk`, `bSS` (S's block instance at `ev := jcsEv`, `XE4Sk`), **`hEvalNS`**, `cbSc_coverS`, **`hcSc_SS`**,
  `ioSatS`. NEW public-configuration premise `hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut` (the mask rows must clear
  the 32 data rows); satisfiable at the deployed configuration (130/128, `ioSatS`); posted for the reduction lane.

### Done: `hcIO` at S (`SBId`, `SBIe`, `SBIf`)

* `SBId.formAt_ioJ` (slots 21/22 have `ioDefSchedJ`'s polynomial at ANY committed data), `hvIOS`, `hAS` (`π := piB K`,
  `rfl`), `hBS` (`ix := jcIxJ`, via `SBIa.planeZ_row0` on the layout), `planeZ_layG`.
* `SBIe.xJ_cut4GS` / `xJ_cut4S`: on accepted runs, J's matrix at block `k`'s fourth cut is the read matrix `jcXW`
  (the matrix step of `SBIO.cbHcsIOWGS`); with `vdSS3`'s `hX` this is `hXs`.
* `SBIf.cbIO_coverS`, **`hcIO_SS`** (RunAcc guard kept; named inputs: J7's window data, `hX`, `hhf`, own choices).

### `vdSS3w` assembly (`SBVa`)

* `J7WinS` (= `J7RestS` minus this lane's 14 fields; `lo`, `hi` parameters), `J7WinS.toRest`, `J7WinSS` (at S's final
  choices: `ev := jcsEv`, `XE4Sk`, `π := piB K`, `ix := jcIxJ`, `lo/hi := SBRg.loSJ/hiSJ`), `DSS` (static fields filled:
  `hrgSJ`, `famsS`, `hFmS`, `hWS`, `h24S`, `hlpSS`), **`vdSS3wS`** (`SBVw.vdSS3w` at `DSS W …` and `hX`; the six window
  fields are its last arguments, supplied by `hcLater_jBS`, `hcM_SS`, `hcSc_SS`, `hcRel_SS`, `hcLk_SS`, `hcIO_SS` from
  J7's per-block window data), **`ownSatS`** (own premises satisfiable at S).

### Census data `co` (item 3): not started; file split planned and posted (see the log)

## Plan for the next session

1. Census data `co` at `J7CenOpS` against `KcS.kcS_hPreMS` (plan posted): SBC0 replay group, SBC1-3 joint first rung
   and table data (reuse `CenFirstAS`), SBC4-6 census window system (reuse J7's `BatWS` objects), SBC7 `hFCen` and the
   later values, SBC8 assembly `coS`.
2. When J7 posts the block windows (`gBJS`), check that their window data meet the six field theorems' `hw` forms
   (`Rel` at `SBFrR.DSF`, `IO` at `SBIf.ioSchS`, `Sc` at `blockSchedXR4 … 9 … F4`).

## Session 13 (2026-12-08)

Merged `claude/seal-red` @ `6957ae35d`, `claude/seal-j7c` @ `275fb748f`, `claude/seal-j7` @ `abb6888be` (root-import
conflict: both sides kept, no duplicate line) and `claude/seal-j8` @ `7c7f32b2c`; no existing Lean file changed (only
the root file).

### Census data `co`, part 0 (`SBC0`): the replay group at `PreOC := SBX.PreOCS (kcS .. Xs RpS BpS)`

* `qPreC cs := 14,695 + (kcTailB cs + 0)`; **`hPreC`** (`hPre`, from `QCntS.PreOCS_bounded`, `KcSB.kcS_bounded` and
  the component budgets `hb`, IN-C shape `hIn`); **`hqPreC`** (from the fit `14,695 + kcTailB cs ≤ 2^25`; the reduction
  lane's verifier costs give `kcTailB ≤ 1,217,439`); **`hPreMC`** (`hPreM` at `(advF A).run G`, `KcS.kcS_hPreMS`,
  `hs`/`hL` from `hdom`; named fact `hX`).
* **`NoTraceC`**, **`PreWC`**: the exact field statements of `hPre_no_trace` / `hPreW` (owner: the reduction lane).

### FINDING J7b-cen1 (posted 12:20Z; ruling option (a), about 12:21Z)

The later-rung window's root was tied to the run's domain: `J7CenOpS.hwinCen` / `CenLaterAS.hLaterJ_AS.hwin` (and
v1's `hLaterJ_inst`) at `(kB, startMsg cfg.domain)`, `SBLw.hcLater_jBS.hwin` at the bundle's domain. The joint tower
starts at `Tr.newTagged (ascii jointOpening) kJ`, a block tower at `Tr.newTagged (ascii firstOpeningProfile) kO`;
`LaterFactsES.chain.hτC` equates the window chain with the tower transcript's states, impossible from another root
without a collision, and `hFCen` has no collision guard: `co` was unsatisfiable. Fix (a): twins with a separate
window domain used only in `IsLWinK2`:

* `SBLwW.hcLater_jBSW` (`dW`, `hLW`; at S `dW := ForestJT.towerDom`, `kB := some kO`), `rootW_tower`, `rootW_run_ne`;
* `SBCw.hLaterJ_ASW` (`dW`, `hLW`);
* `SBCo.J7CenOpW` (no `kB` field; window at `(some kJ, startMsg (ascii jointOpening))` with the fit `hLJ`) and
  `J7CenOpW.bound` (`J7CenOpS.bound`'s bound). The reduction lane switches FinalCSJ3's `co` to `J7CenOpW`.
* `SBCa` (census prover part): `ArCen := advF A`, `fkCen := id` (`hAdvA_S`), `hArCen_S` (`qaLater := qa`, `hqL :=
  le_rfl`), one chain per output `chsS` with `hchsS`, `hℓS`, `hnVS` (`ℓCen := nH`, `nVCen := nH + 1` from a heads bound).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | `claude/seal-red`, `-j7c`, `-j7`, `-j8` | root conflict resolved (both sides) | |
| `8e66c08c7` | `JRunSoundClosure/SBC0.lean` | sj7b-g26 PASSED (waited about 35 min at the 40 GiB disk floor) | `62a2d92eb7dcc93060bec8f6f451d3cddeaf49de472a84084bdab37e834a1515` |
| `963245171` | root import of `SBC0` | root built in sj7b-g28 | |
| `fb76f3f2e` | `JRunSoundClosure/SBLwW.lean`, `SBCw.lean`, `SBCo.lean`, `SBCa.lean` | sj7b-g28 PASSED (AXIOMS OK 1857 modules / 59,428 decls; NONVACUITY OK 1124 owned); g27 failed on two NV numerals only | `965d8fd06dc2fa05ce739b9d753603a4b8b593d690fe2566b3838df7efa3ed71` |
| `288695fb2` | root imports of the four | root builds in the next gate | |

Checks sj7b-c2..c4 were REFUSED for disk (39.9 GiB); the gate ran after space was freed.

### Satisfiability notes for `co` at `J7CenOpW`

* replay group: `SBC0` (named `hX`, `hb`, `hIn`, fit: the reduction lane's `XsS`; `hPre_no_trace`, `hPreW`: the
  reduction lane's, statements `NoTraceC`, `PreWC`);
* `hAdvA`, `hArCen`, `hqL`, `hchsCen`, `hℓCen`, `hnVCen`: `SBCa` (with `hd` the cut heads `SBCa.hdT`);
* `hwinCen`: `IsLWinK2` is data equations only; a one-window `Wins Unit` built from its fields meets it, given a root
  `c` with `stCen c = (some kJ, startMsg (ascii jointOpening))` (to build in SBC4-6);
* open, the real work: `Jc` (a `JFirst` for the JOINT first rung: `firstJointR` draws `eps` by `drawField .. true` =
  `challengeFp2`, `rowVars` fold rounds, the W2 root label `joint-classifier-w2-root-before-source-columns`, positions
  `challengeIndices s.checks s.domain`, BAT label `joint-classifier-w2-bat-weights`), the fixed offsets `a2 .. aP`
  (must equal the lengths `LaterChainFacts` computes on EVERY accepting run: check the joint geometry pins them),
  `hFCen` (`LaterFactsES` from the joint replay), `BCen`/`hBle`.

## Plan for the next session

1. `co` at `SBCo.J7CenOpW`: SBC1-3 `Jc` and table data for the joint first rung (check first that the offsets
   `a2 .. aP` are constant over accepting runs; a run-dependent offset is a finding), SBC4-6 the one-window census
   system at the joint root (`WdCen`, `stCen`, `hwinCen`, `hshCen`, `hhbCen`, `BCen`), SBC7 `hFCen`, SBC8 assembly.
2. J7's block windows against the `hw` forms (Rel at `SBFrR.DSF`: J7 posted `BatWn.hwRel_wdJT`, not yet checked
   here; IO at `SBIf.ioSchS`; Sc at `blockSchedXR4 … 9`); J7's block LATER windows against `SBLwW.hcLater_jBSW`.

## Session 14 (2026-12-08)

Merged `claude/seal-red` @ `016556098`, `claude/seal-j7c` @ `b17d6ed05`, `claude/seal-j7` @ `b926ed9b2`,
`claude/seal-j8` @ `33818a556` (root-import conflicts only, both sides kept, no duplicate line; every imported file
exists); no existing Lean file changed.

### Item 1: the offsets `a2 .. aP`; FINDING J7b-cen2 (posted about 13:19Z; ruling option (a), about 13:21Z)

On every accepting run the six offsets are geometry constants (one chain item per absorb/squeeze; `drawField` one
squeeze; `challengeIndices n` exactly `ceil(n/4)` squeezes and `n` positions, no rejection; fold rounds guarded to
`rowVars`; `|gens| = |pos| = checks` by the column guard). But every later facts provider (`SBCo.J7CenOpW.hFCen`,
`CenOpAS.J7CenOpS.hFCen`, `CenLaterAS.hLaterJ_AS`'s `hF`, `LaterEvW.hcLater_jB`'s `hF`, this lane's `SBLw`/`SBLwW`
`hF`) quantified over EVERY `ptarget2 ptarget3 gens2 gens3` (and `w2Root`/`b2`/`tail`) meeting only the replay
equations; `LaterChainFacts.ha2`/`hb2` then pin `|gens2|` to two values. Lean evidence (`SBCf`):
`lcf_gens_rigid`, `hFCen_forces_w2good` (any `J7CenOpW` forces `W2GoodJS` on every accepting run). Ruling (a): twins
with `hF` at the run-pinned call-site values.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `116fb5ca8` .. `108c8aee0` | merges of the four lane branches | root conflicts resolved | |
| `746481c90` | `JRunSoundClosure/SBCf.lean`, `SBRw.lean`, `SBCp.lean`, `SBCoP.lean`, `SBLwP.lean` | sj7b-g29 PASSED (AXIOMS OK 1874 modules / 59,678 decls; NONVACUITY OK 1141 owned) | `bc8d155b0e94e27b8b6a2c8f8fca4d36cd57154581816cc8c28f91b6656fc920` |
| `a287da06f` | root imports of the five | root builds in the next gate | |

* `SBCp.PinR` (an accepting replay's parts at given `ptarget`, `gens`), **`SBCp.hLaterJ_ASP`** (`hF` receives the run
  trace `T` with `decodeJoint`/`bindJoint`/`firstJointR`/terminal equation, the replay equations, `PinR` at rungs 2
  and 3);
* **`SBCoP.J7CenOpP`** (+ `J7CenOpP.bound`, `J7CenOpW.bound`'s conclusion): the final theorem's `co` (reduction lane
  switches by name);
* `SBLwP.PinB` (W2GoodB's premises: slot loop, `M` opening, tower bytes, `w2HandOf`), `evLaterG_unpackP`,
  **`SBLwP.hcLater_jBSP`** (J7 states the block facts provider in this form);
* Item 5 (Rel): **`SBRw.hwRel_SS`**: `BatWn.hwRel_wdJT` at `prMS`, `cfg.key`, `cfg.domain`, `DSF` IS `SBFl.hcRel_SS`'s
  `hw`; no mismatch. IO and Sc: J7 has not posted them yet.

### Offsets constant on pinned data (`SBOf`, gate sj7b-g30 PASSED: AXIOMS OK 1875 modules / 59,697 decls; NONVACUITY OK 1142 owned; output SHA-256 `13c49b33565516aadfdcd7a41d9ae610430c09a09a869c04702ffcb525095c73`)

`pin_lens` (accepting replay + `PinR`: `|gens| = checks`, `|rounds| = rowVars`), **`offsets_of_pin`**: every
`LaterChainFacts` at pinned rungs 2 and 3 has `b2a = a2 + d2`, `a3 = a2 + k2`, `b3a = a3 + d3`, `aB + 1 = a3 + k3`,
`aP = aB + 3` (closed forms in `rowVars`, `checks`, `idxCnt checks checks`). Open: `a2` itself (`= |pre| + 4`, the
joint first rung's item count: 8 child absorbs + `firstJointR`'s ops) to be fixed with `Jc` in SBC1-3.

| Commit | Files | Gate |
|---|---|---|
| `f5ebc305d` | `JRunSoundClosure/SBOf.lean` | sj7b-g30 PASSED (root of g29's imports built) |
| `f2a087343` | root import of `SBOf` | root builds in the next gate |

## Plan for the next session

1. `co` at `SBCoP.J7CenOpP`: SBC1-3 `Jc` (`JFirst` of the joint first rung) and table data, with `a2` = 4 + the joint
   first rung's item count (prove it constant from `firstJointR`'s decomposition); SBC4-6 the one-window census system
   at `(some kJ, startMsg (ascii jointOpening))`; SBC7 `hFCen` in the pinned form (check that the census heads computed
   from the output meet `hτC` for the run's `T`); SBC8 assembly and satisfiability at S; post "J7b CO READY".
2. J7's IO and Sc block windows against `SBIf.ioSchS` / `blockSchedXR4 … 9` when posted.

## Session 15 (2026-12-08)

Merged `claude/seal-red` @ `8da30682a`, `claude/seal-j7c` @ `4185be322`, `claude/seal-j7` @ `a404a56ad` (no conflicts;
`claude/seal-j8` already in); no existing Lean file changed.

### FINDING J7b-cen3 (posted about 13:36Z; ruling option (a), about 13:38Z; block twin J7-blk1, split ruling about 13:40Z)

`co`'s `Jc` cannot be built as stated. `LaterFirstVals.hts : tsOf xθ = ts`, `.hwb` (W2 weights from `ts`) and
`LaterChainFacts.hcx : J.childX (τ.take J.a₂) = some xθ` ask a HEADER-only reader (`JFirst.xOf₁`, `bindDraws`) to give
the joint first rung's weighted terms. `firstJointR`'s `claimBatch` multiplies every site term by an outer draw `w ∈
ws`; `bindJoint` absorbs the sites and draws `ws` on the OUTER transcript, and the census window's chain (the child
from `Tr.newTagged (ascii jointOpening) kJ`) absorbs only the outer key, the anchor `t.state`, the draw count, the root
and four shapes before `eps`. `Jc` is fixed before `G` and `hFCen` is for every `G`, so no header function works. The
block has the same shape (J7's FINDING J7-blk1). Ruling (a): the bind statement is read from the prover LOG at the
anchor by a cut reader; same family and bound. Split: this lane builds the generic twins once (parametric in the
reader) and the census reader; J7 builds the block reader and the block `hF` instance.

### Generic interface (posted 13:40Z) and piece 1 (`SBLr`)

* `SBLr.jcAtL J0 xR P := { J0 with xOf₁ := xR P }` (`jcAtL_childX`, `jcAtL_a₂`, by `rfl`);
* **`SBLr.XRFrozen R Ks off st hinj hst Wf hW hW64 a₁ xR`**: for every root `c`, chain `τ` (queries logged in `P`),
  `P <+: P'`, step-family reading `Lr` of `τ` with `a₁ ≤ |τ|`: `∀ n, xR P' (Lr.take n) = xR P (Lr.take n)` (strengthened
  from the posted `Lr.take a₁` form to every prefix: the rung states read `childX` at short prefixes too);
* **`xRFrozen_oRd`**: a cut reader `fun P hdr => oRd A x dflt P (Block.absAt hdr p)` with `p < a₁` meets it;
* `lmEq2_refl`, `lmEq2_trans`, `lmEq2_forall₂_trans` (to compose a reader congruence with `ljSix_mem`);
* census reader: **`ancTs C sJ cut anc`** (`traceBindFromOuterAnchor`, then `claimBatch sJ.rowVars sJ.width true
  [(0, sites.map (terms, value))] (ws.map challengeFp2Of)`), **`tsRdS A C sJ pA P hdr`**, **`tsRdS_frozen`**, `tsRdS_eq`.

### Plan (the twins; several sessions)

1. `ljSixCs` congruence in the W2 statement reader (`xOf`, `xOf'` equal at every prefix of the reading): twin of
   `LaterMem.ljSix_mem`'s structure (`lm_head`, `lm_nextDat` uses), then `ljFamJL`/`ljStabJL` = `ljFamJ`/`ljStabJ` at
   `ljCsFL P := ljCsF .. (jcAtL J0 xR P) .. P` with `hxR : XRFrozen ..` and `a₁ ≤ a2 - 1`, composed by `lmEq2_forall₂_trans`.
   Check first that `fL (jcAtL J0 xR P)`'s reading and `w2BIn` do not use `xOf₁` (single-sided `rfl` lemmas).
2. `ljCsF_rbrL` (pointwise at `jcAtL J0 xR P`), then `hLaterJ_ASL` (twin of `SBCp.hLaterJ_ASP`: `J0`, `xR`, `hxR`; facts
   `LaterFactsES` at `J := jcAtL J0 xR Plog`, `Plog` the run's log).
3. The census `J0` (joint labels, `wT = 0` bind round or the anchor's position as `a₁`; check `cRd` at width `0`), `pA`
   (the anchor's chain position), the correctness of `ancTs` on accepting runs (`traceBindFromOuterAnchor_of_chain`;
   a guessed-anchor run is a probability event: post its constant), then SBC4-8 at the twin.
4. Ruling on J7's FINDING J7-io1 (about 13:46Z, option (a)): `SBIf.hcIO_SS`'s `hw` is for every `G`, but `ioSchS` reads
   the fourth cut and the root bytes at `G` while the window is fixed before `G`. Restate `hcIO_SS` (new SB* file) at a
   LOG-read IO schedule (the fourth cut read from the log as Sc's schedule does); J7 supplies the twin IO window. Not
   started this session; do it alongside item 1 (read Sc's log-read schedule `blockSchedXR4 … 9` and
   `SBRk.cbIO_coverG` first). No constant change expected.
5. Ruling on the reduction lane's FINDING red-W (about 13:46Z): `hPreW` is not true for every oracle (a planted W2 node
   digest the replay later answers). The next time `co`'s structure is touched (the twin of `SBCoP.J7CenOpP` at the
   log-read facts, item 2), its `hPreW` field takes the GUARDED form (holds on the good event, outside the prediction bad
   event). The reduction lane owns the bad event, its bound (under 1 unit) and `PreWC` on the good event. Nothing else
   in `co` changes. (Existing files are not edited: the change lands in the new twin structure.)

## Session 16 (2026-12-08)

Merged `claude/seal-red` @ `0600028d6`, `claude/seal-j7c` @ `e8487839e`, `claude/seal-j7` @ `9906ed347`
(`claude/seal-j8` @ `53c7af024` came in through J7); root-import conflicts only (both sides kept, no duplicate line,
every imported file exists); no existing Lean file changed.

Posted for J7c (coordinator's request): the per-block later side event at S is
`CenSrcSJ.XwLS (cfg.pubAt sJ).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4 hL2 hL3 hLB hLm (SBLs.b4SSw .. k).A
(rW k) (r3f k) (rBf k) (rMf k) (V k)`; the same term in `hcLater_jBS`, `_jBSW`, `_jBSP` and the log-read twin (the
roots and `V` are block `k`'s, pinned by `LaterFactsES.roots`, supplied by J7's block facts provider); bound
`FixNXS3.xwLS_units` (16·qa + 16 units per block), `xw26_units` (416·qa + 416).

### Route change for the log-read W2 statement (posted 14:08Z)

The `SBLr.jcAtL` route (`J := J0 with xOf₁ := xR P`) needs `ljSixCs` congruent in its statement reader: the members
then compare `ljW2 xOf` with `ljW2 xOf'` (records differing in one field) and the elaborator's definitional check
timed out (1.2M heartbeats; FINDING 13's hazard). New route, same family, same bound, same reader premise: ONE first
rung `J0` whose bind statement is the header (`xOf₁ := id`), and the LOG read moved into the claim terms
`tsL P (h, θ) := f (xR P h, θ)`. `ljCsF` reads `tsOf` only through W2's incoming batch `w2BIn`, a `ljSixCs`
parameter, so every comparison stays inside one record. `SBLr.jcAtL` stays gated but unused.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `2cd73d314` and parents | merges of the three lane branches | root conflicts resolved | |
| `43df67580` | `JRunSoundClosure/SBLj.lean` | sj7b-g32 PASSED (AXIOMS OK 1904 modules / 60,229 decls; NONVACUITY OK 1171 owned; SBLr's root import built) | `37e1953c908ce7f07648909e17ba340cfa1b01fe77a37d0bc1abc99535aa76e6` |
| `14f68aa7e` | root import of `SBLj` | root builds in the next gate | |

`SBLj`: generic congruences of a later rung's hand-off data in the claim weights (`nextT_eq`, `nextDat_eq`,
`baseDat_eq`, `nextWt_eq`, `baseH_eq`, `nextX_fst`, skeleton lemmas `head_sk2`, `bat_sk2`, `lbase_hsk`, `lbase_tsk`,
one-sided `ljW2_xOf`/`ljW2_a`/`ljW3_xOf`/`ljW3_a`); **`ljSix_b`** (the six members under a change of W2's incoming
batch, at every reading of a take-closed family); `ljSix_skb`; `w2Wts_eq`, **`w2BIn_ts`**, **`ljCsF_ts`**;
`ljCsFL`; **`TsFrozen`**, **`tsFrozen_of_xR`** (from `SBLr.XRFrozen` at `xOf₁ = id`); **`ljFamJL`**, `ljStabJL`,
**`ljCsF_rbrL`**, `ljSkL`, **`winOK_ljL`**.

### Item 2: `hLaterJ_ASL` (`SBCl`)

`wdFix`, `isLWinK2_fix`, **`wdFix_St`** (a window with its state read at another schedule; equal state at a log where
the schedules agree), **`hLaterJ_ASL`** (`SBCp.hLaterJ_ASP`'s twin: window on `ljCsFL .. tsL`, `WinOK` from
`winOK_ljL`, new premises `a₁`, `hts : TsFrozen ..`, `ha1`; `hF` returns `LaterFactsES` at `J0` and
`tsL (advF A log ++ forest log)`; the cover `ljCoverXS` is applied at the fixed window `wdFix Wd .. (ljCsF .. (tsL Pl))`
and transferred back by `wdFix_St`). Satisfiability: `hts` at the census by `tsFrozen_of_xR` + `SBLr.tsRdS_frozen`
(`pA < a₁`); the guessed-anchor event goes into `hF`'s `Xo` slot (its bound `εXo`), so no premise carries a conclusion.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `4364fd285` | `JRunSoundClosure/SBCl.lean` | sj7b-g33 PASSED (AXIOMS OK 1905 modules / 60,238 decls; NONVACUITY OK 1172 owned; root with `SBLj` built) | `521a162ddfd262aaf3a16046fe2ecbd7dc4e857eada16ff6d4c449923cb551dc` |
| `dc65ab1e5` | root import of `SBCl` | root builds in the next gate | |

### The guessed-anchor event (constant proposal, posted; not yet proved)

The census reader cuts the prover's log at the anchor's first absorption and traces the bind back from there
(`traceBindFromOuterAnchor_of_chain` needs every bind-chain query in the cut and `NoCollL`). It fails on an accepting
run only if the prover's log names, before the query that answers it, a digest of the bind chain (the anchor or an
earlier link): a prediction of a fresh oracle answer. As a `FreshHitQ` event with `F P y` the at most `|P|` digests
named in `P`, `FSChain.freshHitQ_prob_le_gen` gives at most `T(T−1)/2 · 2^-256` (`T` the run's query bound), under
one unit of `2^-128` for `T < 2^64`. It has red-W's shape ("the prover's log contains a digest that a later query
answers"); one prediction event over the whole run can carry both (proposal to the reduction lane). It enters
`hLaterJ_ASL`'s `Xo` slot. Fixed-part change at most one unit (far below the 2^33-unit FOR VICTOR threshold).

## Plan for the next session

1. Census `J0` (joint labels; bind window `a₁` = the anchor's absorb position + 1, `xOf₁ := id`; check `bindDraws`
   at the joint bind round, `wT = 54`) and `pA` (the anchor's chain position in the census child chain: after the
   key absorb). `tsL P (h, θ) := (SBLr.tsRdS (advF A) C sJ pA P h).getD []`; `hts` by `tsFrozen_of_xR` +
   `tsRdS_frozen`.
2. `ancTs` correctness on accepting runs outside the prediction event: `ancTs C sJ (cut) anchor = some ts` with `ts`
   `firstJointR`'s terms (`traceBindFromOuterAnchor_of_chain`, the bind facts near `FirstJointJCov` line 7571); prove
   the prediction bound (`freshHitQ_prob_le_gen`).
3. SBC4–8: `co` at the twin of `SBCoP.J7CenOpP` on `SBCl.hLaterJ_ASL` with the GUARDED `hPreW` (red-W; wait for the
   reduction lane's statement name); premises satisfiable at S; post "J7b CO READY".
4. `hcIO_SS` at a log-read IO schedule (J7-io1); 5. check J7's IO and Sc windows when posted.

## Session 17 (2026-12-08)

Merged `claude/seal-red` @ `1bf1366b3`, `claude/seal-j7c` @ `c60f9f7a6`, `claude/seal-j7` @ `0ee105e9b`,
`claude/seal-j8` @ `1e8e8e638` (no conflicts); no existing Lean file changed.

### FINDING J7b-cen4 (posted about 14:21Z; ruling option (a), about 14:23Z)

`LaterChainFacts.hcx : J.childX (τ.take J.a₂) = some xθ` is unsatisfiable on the joint tower chain for EVERY
`JFirst J`: `childX` needs `bindDraws`, i.e. `cRd J.R₁ J.W (hdr.drop J.a₁)` completing its one round, and the scheduled
reader completes a round only on a squeeze (`W k > 0`, so width `0` never completes). The tower (child from
`Tr.newTagged (ascii jointOpening) kJ`) has no squeeze before `eps` (eight `jointChildOps` absorbs, then
`firstJointR`'s fold-target and mask-sum absorbs); `bindJoint`'s 54 draws are on the OUTER transcript; `hrd` reads `eps`
in the first rung's round 0 from `J.a₂`. The block tower has the same shape (posted for J7). Ruling (a): the later
chain at a first-rung statement reader `xF` in place of `J.childX`, built once and shared (J7 supplies the block `xF`);
the census `xF` is draws-free (`childXH`), the bind's terms come from the log (`tsL`). No constant change.

### Done: the `xF` twins (generated by a substitution script from the originals; same proofs)

`JRunSoundClosure/`: `SBXa` (**`w2XG xF J a₃F labB a hdr`** := `(((fL J ..).readAll hdr).map (fun r => (xF (hdr.take
J.a₂), r)), absAt hdr (a-2), absAt hdr (a-1))`, `w2x_doomedG`), `SBXb` (`w2x_doomed_execG`), `SBXc` (`w2T_posG`),
`SBXd` (**`ljCsFG`**, `ljFamJG`, `ljStabJG`), `SBXe` (`ljCsF_rbrG`), `SBXh` (`ljCsF_winG`, `ljStartJG`, `ljCovJG`,
`ljEvJG`), `SBXi` (`winOK_ljG`), `SBX2` (`ljSix_execRG`), `SBX3` (`ljT_execRG`, `ljSix_posRG`, `ljCoverJRG`), `SBX4`
(`side_w2SG`, **`ljCoverXSG`**), `SBXj` (`SBLj`'s twins: **`ljCsFLG`**, `w2BIn_tsG`, `ljCsF_tsG`, **`TsFrozenG`** (terms
frozen at every statement `xF` returns on a prefix of a step-family reading), `ljFamJLG`, `ljStabJLG`, `ljSkLG`,
`ljCsF_rbrLG`, **`winOK_ljLG`**), `SBXk` (**`LaterChainFactsG`**, `hcx : xF (τ.take J.a₂) = some fv.xθ`), `SBXm`
(**`LaterFactsESG`**), `SBXl` (**`hLaterJ_ASLG`**: `SBCl.hLaterJ_ASL` at `ljCsFLG`, `hts : TsFrozenG`, facts
`LaterFactsESG`; same bound), `SBXn` (census reader: **`childXH a₁ W`**, `childXH_take`, `childXH_some`,
`childXH_fst`, **`tsLC A C sJ pA`** (`SBLr.tsRdS` at the statement's header), **`tsFrozenG_census`**: `TsFrozenG` at
`childXH a₁`/`tsLC` for every `pA < a₁`, no further premise). `xF` is always the explicit argument `(xF := xF)`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | four lane branches | no conflicts | |
| `9c7b12839` | `SBCx.lean` (FINDING J7b-cen4's evidence: `cRd_absorbs`, `childX_none_of_absorbs`, `childX_none_of_allAbs`, `jointChildOps_absorbs`) | sj7b-g34 PASSED (AXIOMS OK 1924 modules / 60,514 decls; NONVACUITY OK 1191 owned; root with `SBCl` built) | `0bc983a45585cf9a07b917c7c6a91238ee95db21aa320d3300bde8accbdfa52c` |
| `381895f1e` | root import of `SBCx` | root builds in sj7b-g35 | |
| `e4d89b813` | `SBXa`..`SBXn` (15 files) | sj7b-g35 PASSED (AXIOMS OK 1939 modules / 60,637 decls; NONVACUITY OK 1206 owned) | `70e81c58aa9fca6808097cb4ceaf833fd8e8863e2be95e1233a54cbc026e1a65` |
| `63acc6247` | root imports of the 15 | root builds in the next gate | |

Satisfiability at S (census): `hts` of `hLaterJ_ASLG` is `tsFrozenG_census` (no premise); `hcx` at `childXH a₁` is
`childXH_some` once the tower's first `a₁` entries are whole steps (all absorbs, `tRem = some 0`) and `a₁ ≤ J0.a₂`.

### Item 2 (`hcIO_SS` at a log-read IO schedule): read only, not started

Shape of the fix: a twin of `defSqR` whose `Φ` also receives the fourth cut `cutO absOf (absAt hdr 9) Lg` and J's root
bytes `absAt hdr 9` (Sc's `blockSlotXR4` pattern), the IO schedule `ioDefSchedJ` at `bInS`/`bOutS` of those, and a
transfer of the window state to `SBIf.cbIO_coverS`'s `G`-fixed schedule at the run's log and header (`SBCl.wdFix_St`
pattern; the run's entry 9 is J's root absorb, `jr4`).

## Plan for the next session

1. Census `J0` (the reading fields only matter: `p = gP`, `eF`, `h = 20`, `kr = 5`, `t = 275`, `m2 = idxCnt 275 275`,
   `W` the window's, `a₂` at the mask-sum absorb, `hasMsg₂`/`lab₂` the joint labels `joint-classifier-fold-mask-sum`,
   fold-round labels, `joint-classifier-w2-root-before-source-columns`; `a₃F`/`labF` the BAT label
   `joint-classifier-w2-bat-weights`) and `hrd` on accepting runs (the tower's keyed trace of `firstJointR`'s ops);
   `pA` (the anchor absorb, child position 1).
2. `ancTs` correctness outside `PredW` (`traceBindFromOuterAnchor_of_chain`), then `co` at a twin of
   `SBCoP.J7CenOpP` on `SBXl.hLaterJ_ASLG` / `LaterFactsESG` with the guarded `hPreW` (needs the reduction lane's
   guarded first-rung bound); satisfiability at S; post "J7b CO READY".
3. Item 2 above (J7-io1); 4. J7's IO and Sc windows against the `hw` forms.

## Session 18 (2026-12-08)

Merged `claude/seal-red` @ `2f57a3f9c`, `claude/seal-j7c` @ `68ebd415c`, `claude/seal-j7` @ `ad9e79378`,
`claude/seal-j8` @ `522e7710b` (no conflicts; root imports checked: no duplicate, every imported file exists); no
existing Lean file changed.

### Coordinator's request (about 14:49Z): the per-block pins of the later side event `XwLS` (for J7c's `hSide_SE2`)

`JRunSoundClosure/SBVl.lean` (gate sj7b-g36):

* `colOC`, `colsOC`, **`VL tags L h64 s2 s3 sB hL2 hL3 hLB hLm t`** (the salted opening queries of a later tail's W2,
  W3, BASE data and mask columns, at most `checks` per rung, a column only at the shape's word count and depth);
* **`nVL s2 s3 sB`** = `s2.checks·(s2.codeLog+1) + s3.checks·(s3.codeLog+1) + sB.checks·2·(sB.codeLog+1)`,
  `VL_bounded`, **`bind_VL_bounded`** (`A.Bounded qA` gives `(A.bind (VL .. ∘ tl)).Bounded (qA + nVL)`);
* **`VL_q2`, `VL_q3`, `VL_qd`, `VL_qm`**: the four query fields of `LaterRootQueriesS` at `V := VL .. ∘ tl`, from the
  column counts (`≤ checks`) and depths (`= codeLog`), both of which an accepted tail meets;
* `rawFirstW2`, **`rawTower`**, **`rawTower_of_decode`**, **`firstDecodeR_w2`** (S's first decoder returns the raw root);
* block pins at `o : JOut` (bytes `o.1.2`): **`tlB`, `rWB`, `r3fB`, `rBfB`, `rMfB`, `VB`**; **`rB_of_decode`** (on a tower
  `decodeTower .. (firstDecodeR ..)` accepts: `tlB = t`, `rWB = fp.w2Root`, the three later roots);
* **`blockT_bounded`**: block `k`'s prover `(P.bind V0).bind (ret ∘ f k)` (`b4Prv`'s form) then `VB` asks at most
  `qa + qV + nVL` (ONE `T` for all blocks); `blockT_le` (`≤ qa + 2^63` when `qV, nVL ≤ 2^62`); `nVL_V2_le`
  (`nVL laterV2.. ≤ 2^20`). At S: `qV := QCntS.qPreS` (`vOCS_bounded`) or `bVE2S` at `vOCSE2`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | four lane branches | no conflicts | |
| `ff04d216e` | `JRunSoundClosure/SBVl.lean` | sj7b-g36 PASSED (2042 source modules; AXIOMS OK 1960 modules; ZKLEAN NONVACUITY OK; root with `SBXa..SBXn` built) | `f506147c7b2b1dabab63e6cfedfabe318e9c92f8e483566406036e062d5e032f` |
| `fdffc606b` | root import of `SBVl` | root builds in the next gate | |

### FINDING J7b-anc1 (posted 14:55Z; ruling option (a), about 14:58Z; this lane owns it)

The census terms reader (`SBLr.tsRdS`, `SBXn.tsLC`) reads `ancTs` on the PROVER's log; the outer bind chain (to the
anchor) is computed by the verifier (`bindJoint` on `tr2`), so a prover that never queries it makes `tsLC = []` and
`co.hFCen` false on its accepting, non-W2-good runs (not a prediction event). Ruling (a): the census window's
computation is prover, then a deterministic replay `Rb` to the anchor (`PreOC`, then `bindJointOC` on its `tr2`), then
the forest; the reader reads `Rb`'s bind chain; the prover alone is charged `εmax`.

**Tool found (no new generic theorem needed):** `ChgJ.run_chain_sound_FR` is already the run-level theorem at
`A.bind V` charging `qa·εmax + nX·εmax + B`, with the components' log free at positions that are non-links
(`C.ldec = none`), in a counted set `X`, or replay steps of listed chains `rep H` (`RepAt`; `rep` may depend on the
oracle). Plan: `V := Rb`, `rep H :=` the run transcript chain and the outer bind chain to the anchor (and the child's 8
absorbs) as forest chains from roots added to the census root type (no window on them, so their `vTotF` is the census
window's alone), `X := ∅`; Merkle hashes are non-links. Collision terms take `qa + bV + nV`, below one unit.

## Plan for the next session

1. Option (a) at the census: `ι` extended with the run root and the outer root; `Rb`; `rep`; `hpos` (each `Rb` query
   a non-link or a replay step) and `hrep`; restate `hLaterJ_ASLG` at `run_chain_sound_FR` (twin, `Ar := advF A`,
   `V := Rb`); the census reader on `proverLog (advF A .bind Rb)` (or the full log); ask the reduction lane on the log
   whether PredWR needs the bind-chain digests (one widening, at most one unit per query) and share the no-step lemma
   with its `NoTraceC`.
2. Item 1: the census `J0` (joint labels: `jfLab`'s twin with `joint-classifier-fold-mask-sum`,
   `b6b-source-fold-round`, `joint-classifier-w2-root-before-source-columns`, BAT `joint-classifier-w2-bat-weights`;
   `t3` labels `joint-classifier-scalar-target`, `-sampled-source-index`, `-authenticated-source-and-u`) and `hrd`
   by twins of `ReadJ.readH/readB`, `RdExec.rdH_exec/rdB_exec`, `FirstJ.jfJ_rdH/rdB`, `LaterHrd.fL_readAll_J`
   (a label-substitution copy; `xOf₁ := id`, `SxF := List (TItem × Dig)`).
3. `co` (twin of `SBCoP.J7CenOpP` on `LaterFactsESG`, guarded `hPreW`, guarded first-rung bound as a named parameter if
   not posted); satisfiability at S after 1-2; the census `rW .. rMf`, `Vx` from `SBVl` at `s2J s3J sBJ`.
4. Item 4 (J7-io1) moved to J7c (coordinator, 14:49Z).

## Session 19 (2026-12-08)

Merged `claude/seal-red` @ `682efe31f` (RootFS, SWLkG, SWSdS, CenFirstASG, PredWR: the guarded first-rung bound) and
`claude/seal-j8` @ `0dc6c1758` (`claude/seal-j7c` @ `cd566fc35` and `claude/seal-j7` @ `2798d6288` already in); root
imports checked (no duplicate, every imported file exists); no existing Lean file changed.

### Item 1 done: the census `J0` and `hrd` (`SBHrC`, gate sj7b-g37)

Label-substitution twin of the block readers. `jfLabC`, `jfBatLabC`; **`jfJC`** (`FirstJ.jfJ`'s fields at a GENERIC
statement type `SxF`, so `xOf := id` at `SxF := List (TItem × Dig)`; census labels); single-sided `rfl` lemmas
`jfJC_a₁/a₂/kr/m2/t/h/W`; the census steps `s2C ms rs w2 m2 x` (fold target, mask sum, `ε`, fold rounds, W2 root
`joint-classifier-w2-root-before-source-columns`, `m2` position squeezes), `t3StpsC` (`jointT3`), `batStpsC`, rounds
`rsHC`/`rsBC`; `readHC`, `readBC`, `rdHC_exec`, `rdBC_exec`, `jfJC_rdH`, `jfJC_rdB`; **`fL_readAll_JC`** (`hrd` at the
census, same premise forms as `LaterHrd.fL_readAll_J`). The census `ε` is `drawField .. true` = `challengeFp2` (one
squeeze), the fold rounds are `advance`'s (`b6b-source-fold-round`), so only labels differ from the block.

### Item 2 (generic part done): option (a) at the census

* `SBXr` (gate sj7b-g38): `lj_logR` (run log at `Ar.bind Rb` = prover ++ replay ++ forest) and **`hLaterJ_ASLR`**
  (`SBXl.hLaterJ_ASLG` with window computation `Ar.bind Rb`, facts at `advF A`'s log ++ replay ++ forest, on
  `ChgJ.run_chain_sound_FR`; bound `qa·εmax + nX·εmax + B + collBound (qa+bV+nV) + collBound (qa+bV+nV+1)` + the same
  side terms).
* Correction to my session-18 note ("no new generic theorem needed"): `FR`'s `hpos` frees a replay query only if it is
  a NON-LINK (`C.ldec = none`). The census forest admits every key (`Ks_J := True`), so every keyed transcript step of
  `PreOC` and of the outer bind is a link; listing all of them as replay chains would need every stage chain's root in
  `ι`. Hence `SBRz` (gate sj7b-g39): **`chgV_le0`, `chgF_sum_le_rep0`, `run_chain_sound_FR0`** (`hpos`'s first
  disjunct `chgF (log before t) y = 0`, proofs verbatim), `hpos0_of_ldec` (FR's form implies FR0's), and the no-step
  core **`chgF_zero_of_trace`** (uncharged when: already logged, collision, non-link, trace-back fails, or the traced
  chain is in no window). `SBXz` (gate sj7b-g39): **`hLaterJ_ASLZ`** (`hLaterJ_ASLR` on `FR0`).
* `SBRb` (gate sj7b-g40): **`RbC PreOC kJ J b`** (`PreOC b`, then
  `bindJointOC kJ J 54 tr2 root sites`; keeps `b`), `RbC_bounded` (`qPre + 1200`), `RbC_fst`, `RbC_run_none`,
  `RbC_run_some`.

At S the window computation is `Ar := A` (output `(s, frames)`; `advF A = A.bind (ret ∘ Prod.snd)` by definition),
`Rb := RbC (SBX.PreOCS ..) kJ shield3bOutJointGeo`; the census reader is `SBXn.tsLC (A.bind Rb) ..` (`TsFrozenG` by
`tsFrozenG_census`, any prover); the heads `hd` read the replay's output.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `880c81cc2`, `82d7ceda0` | merges of `claude/seal-red`, `claude/seal-j8` | no conflicts | |
| `2c7ac21db` | `JRunSoundClosure/SBHrC.lean` | sj7b-g37 PASSED (AXIOMS OK 1969 modules / 61,099 decls; NONVACUITY OK 1236; SBVl's root built) | `f2b7d8df9384bb80a87e8c22202b0e1a6c67e5dff78b8c7a6febeebcf01091f9` |
| `10e4e1bd2` | root import of `SBHrC` | built in sj7b-g38 | |
| `f149344ab` | `JRunSoundClosure/SBXr.lean` | sj7b-g38 PASSED (AXIOMS OK 1970 / 61,104; NONVACUITY OK 1237) | `dcc234b2777532e71c02d302f99e928a78417a17aebd0e716174c3b606d37075` |
| `9bd2e4b5e` | root import of `SBXr` | built in sj7b-g39 | |
| `d1e8eed5f` | `JRunSoundClosure/SBRz.lean`, `SBXz.lean` | sj7b-g39 PASSED (AXIOMS OK 1972 / 61,115; NONVACUITY OK 1239) | `30ae2fab8971f888cff3ed0eeca00d277805a4032758dd0517a8ea39f1a7bd48` |
| `1417e2b84` | root imports of `SBRz`, `SBXz` | built in sj7b-g40 | |
| `17aeca1a9` | `JRunSoundClosure/SBRb.lean` | sj7b-g40 PASSED (AXIOMS OK 1973 / 61,125; NONVACUITY OK 1240) | `55177e6e6902391adf76a519869c8a548f89e0c5730c16dd8fe09d8c1d764c52` |
| `749429b08` | root import of `SBRb` | builds in the next gate (sj7b-g41) | |

Confirmed on the log (J7's ask, ruling 15:03Z): shared `T := BatPin.TS qa = qa + 2^63` (`SBVl.blockT_le`).

## Plan for the next session

1. Census `hpos` at S (the no-step property, `SBRz.chgF_zero_of_trace`): for each query of
   `RbC (SBX.PreOCS ..) kJ shield3bOutJointGeo b`: keyed transcript steps of the run and of the outer bind trace back
   to a start that is not the census root (`forestJ1 kJ`: `domain ≠ jointOpening`), so `traceBackF = none` under
   `NoCollL` (needs a chain invariant: every logged answer on the chain is the chain's own step); Merkle and leaf
   queries: non-links or trace-back none (the reduction lane's length analysis, `NoTraceC`); the child's eight header
   absorbs: `RepAt` with `rep G := [(census root, the eight header items)]` (their chain queries are `Rb`'s own) or
   `eF = 0` (before the window start `a2 - 1`). Coordinate with the reduction lane (asked on the log 15:14Z).
2. `ancTs` correctness on accepting runs outside `PredWR`: `traceBindFromOuterAnchor_of_chain` on
   `cutAt absAny anchor (proverLog (A.bind Rb) P)`; the bind chain is `Rb`'s; ask whether PredWR needs the bind-chain
   digests (the anchor or a link named by the prover before `Rb` asks it).
3. Census heads `hd` from `RbC`'s output (child header ++ `firstJointR`'s ops ++ the later chain, as forest items),
   `chs := SBCa.chsS`, one-window `Wd` at the census root, `hwin` at `J0 := SBHrC.jfJC .. id ..`, offsets from `SBOf`.
4. `co`: twin of `SBCoP.J7CenOpP` on `SBXz.hLaterJ_ASLZ` / `LaterFactsESG`, guarded `hPreW` with
   `CenFirstASG.hFirstJ_ASG`, `RootFS.preWCS`, `PredWR` (`prH_guard`, `predWR_bind_le`); satisfiability at S; post
   "J7b CO READY".
5. J7's IO window against J7c's `SWIoS.hcIO_SS4` (gated sj7c-g39) once J7 posts its IO twin window.

## Session 20 (2026-12-08)

Merged `claude/seal-red` @ `f2b116903` then @ `d8b84b0d2` (NoTrG/NoTrK/NoTrS/NoTrP), `claude/seal-j7c` @ `a3f07ea17`,
`claude/seal-j7` @ `ce1e96535` (`claude/seal-j8` @ `893661352` contained); root-import conflicts resolved by keeping both
sides with no duplicate (every imported file exists); no existing Lean file changed.

### Choice on the census hpos (coordinator, about 15:22Z)

Asked the reduction lane (15:22Z) to generalize its TrpN/NTX calculus to a parametric per-query predicate and to add the
log-free key clause `y.1 ≠ some kJ` for every query of `PreOCS (kcS ..)` (transcript queries by TrOK's key clause;
Merkle/decoder queries by key separation of S's tags from `some kJ`), plus the output transcript's key.

### Item 1 done: the census replay's no-step property (`SBNs`, gate sj7b-g41)

The census window's forest is **`forestC kJ hLJ`** (`forestJ R_J (KsC kJ) L (stC kJ hLJ) ..`, `KsC kJ := (· = some kJ)`,
single root `(some kJ, startMsg jointOpening)`; the census chain items are all `std (some kJ) _`, CenFjChSJ). Then a
query not under `some kJ` is no link, and `RbC`'s only joint-keyed queries are the child's start (no link) and its 8
header absorbs, whose trace-back (no collision) is the header prefix (`CAt`, `traceBackF_len`): at most 7 items, before
the window start `n0 = a2 - 1 ≥ 8`. **`hposC`** is `SBXz.hLaterJ_ASLZ`'s `hpos` at `Rb := RbC PreOC kJ J` (first
disjunct), from `hPreK`/`hPreT` (PreOC's key facts, the reduction lane's), `hfitC` (header lengths), `hin`, `h8`.

### Item 2: the census guard (`SBPw`, gate sj7b-g42); ruling about 15:36Z

The reader cuts at the first absorb of the anchor as DATA (`absAny`, byte `48 + |label|`), outside `digs2`. Ruling:
**`PredWR'`** (`digsP'` adds each prover query's absorbed-data digest; `≤ 3·qa + 1` digests) replaces `PredWR` as the
single prediction event; **`predWR'_prob_le_256`** `(qa + qp)(3qa + 1)/2^256`, **`predWR'_units`** `≤ qa·uJ` at
`1 ≤ qa`, `qa + qp ≤ 2^126`; **`freshHit_prefix`**, **`predWR'_prefix`**, **`bindRbC_prefix`**, **`predWR_census`**
(PredWR on `A.bind PreOC`'s log implies PredWR' on `A.bind (RbC ..)`'s). ONE census guard
`Xc G := PredWR' qa rt ((A.bind (RbC PreOC kJ J)).runLog G).2 ∨ ¬ NoCollL (..)` pays the first-rung guard once.

### Item 4 prep: the later bound outside the guard (`SBXo`, gate sj7b-g43)

**`hLaterJ_ASLZn`**: `hLaterJ_ASLZ` on the event `RunAcc ∧ ¬ W2GoodJS ∧ ¬ Xo`, no `εXo` term (the guard is paid once by
`co`'s bound).


| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f8025e8c5`, `ad225c189`, `cfbe385f5`, later red merge | merges of `claude/seal-red`, `-j7c`, `-j7` | root-import conflicts kept both sides | |
| `99d8d4da0` | `JRunSoundClosure/SBNs.lean` | sj7b-g41 PASSED (AXIOMS OK 1,985 / 61,450; NONVACUITY OK 1,252; SBRb's root built) | `4d07a17b0e01de07a50e7a6b30b068ba86eb787241f4d5623da40e453dd3594b` |
| `71c0a40e8` | root import of `SBNs` | built in sj7b-g42 | |
| `abe5ff195` | `JRunSoundClosure/SBPw.lean` | sj7b-g42 PASSED (AXIOMS OK 1,986 / 61,478; NONVACUITY OK 1,253) | `caff6cdb2ca767d7c6923819c4adbb949469afbbdec6f1016b4991c634fa8e84` |
| `bb008749b` | root import of `SBPw` | built in sj7b-g43 | |
| `c7b6cc82f` | `JRunSoundClosure/SBXo.lean` | sj7b-g43 PASSED (AXIOMS OK 1,987 / 61,482; NONVACUITY OK 1,254) | `b78d52b076d3eb331a1bd8caf88583092b9750c63f24a4b5a510d0fcd044c145` |
| `dd2bee475` | root import of `SBXo` | builds in the next gate (sj7b-g44) | |

### Coordination this session

* Coordinator 15:29:50Z: co at the final instance (Adv := aProj s0 A, PreOC := PreOCS (kcS ..)), prefix/guarded premises
  only; acknowledged 15:34Z (the census op has no vOC argument; its window computation is `advF A` then `RbC`).
* Reduction lane 15:37:30Z: generalized calculus `NoTrW.TrpG N` (any per-query predicate) and a census `NCen` route on
  forestJ1. Answered 15:40Z: the census forest is `forestC` (joint key only), so Merkle/leaf queries need key separation,
  not eF; what I need is `hPreK`/`hPreT` (TrpG at `N := fun _ y => y.1 ≠ some kJ` at `PreOCS (kcS ..)`). Awaiting confirmation.

## Plan for the next session

1. **co** (new file, e.g. `SBCz`): `J7CenOpZ`, the twin of `SBCoP.J7CenOpP` with: the census forest fixed to `forestC kJ hLJ`
   (`Rcen := R_J`, `KsCen := KsC kJ`, `ιCen := Unit`, `stCen := stC kJ hLJ`); `ArCen := A`, `fkCen := Prod.snd`
   (`SBCa.hAdvA_S`), `Rb := fun o => RbC PreOC kJ shield3bOutJointGeo o`, `αCen := (ClsStmt Hdr × List (List UInt8)) × RbOut`,
   `bV := qPre + 1200` (`RbC_bounded`); window/facts at the G versions (`ljCsFLG`, `LaterFactsESG`, fields `xF`, `tsL`,
   `hts : TsFrozenG ..` at R_J/KsC: needs a generic-Ks twin of `SBXn.tsFrozenG_census`, whose proof is generic, via
   `SBLr.xRFrozen_oRd` at any R Ks); `hpos` from `SBNs.hposC` with fields `hPreK`, `hPreT`, `hfitC`, `h9 : 9 ≤ a2`
   (`hin` from `hwinCen.inW_eq`, csIn); `X := ∅`, `nX := 0`, `rep := []`; guarded `hPreW` (hFirstJ_ASG's form, field `rt`);
   `hFCen` asked only outside `Xc G := PredWR' qa rt ((A.bind (RbC ..)).runLog G).2 ∨ ¬ NoCollL (..)`.
   **Bound**: `prH_guard` with `P := Xc`, then `jopen_bound` at `RunAccQ := RunAcc ∧ ¬ Xc`: first part
   `hFirstJ_ASG` by monotonicity (`¬ Xc → ¬ PredWR (A.bind PreOC log)`, `SBPw.predWR_census`), later part
   `SBXo.hLaterJ_ASLZn` (Xo := Xc); `prH Xc ≤ (qa + qPre + 1200)(3qa + 1)/2^256 + collBound (qa + qPre + 1200) Dig`
   (`predWR'_prob_le_256` at qp := qPre + 1200, `SoundRO.collision_prob_le` via the log's queries). Units:
   `laterJ_units_q100` at `nVL := qPre + 1200 + nVCen`, `predWR'_units`.
2. Satisfiability at S (after 1): `hPreK`/`hPreT` (reduction lane), `hfitC` (header op lengths at `shield3bOutJointGeo`),
   `9 ≤ a2` (first-rung offsets), heads/`Wd`/`hwin` at `jfJC` (item 3), `hFCen` outside `Xc` (item 2: `ancTs` via
   `traceBindFromOuterAnchor_of_chain` on the cut; the cut is after RbC's bind chain unless PredWR' or a collision).
   Then post "J7b CO READY" with co's vOC statement (none; window = advF A then RbC).
3. IO window check (J7's BatIo against J7c's hcIO_SS4 / SWIoP) when asked.

## Session 21 (2026-12-08)

Merged `claude/seal-red` @ `eceee97e5`, `claude/seal-j7c` @ `5f8aa3e09`, `claude/seal-j8` @ `f38f5f4bb`,
`claude/seal-j7` @ `68afc69f5`; root-import conflicts kept both sides, no duplicate, every imported file exists; no
existing Lean file changed.

### Item 1 done: co (`SBUz`, `SBCz`, gate sj7b-g44)

* `SBUz`: **`XcZ PreOC kJ J A qa rt G`** (the one census guard: `PredWR'` on `A.bind (RbC PreOC kJ J)`'s log or a
  collision in it), `noColl_prob`, **`xcZ_prob_le`** (`(qa+qPre+1200)(3qa+1)/2^256 + collBound (qa+qPre+1200)`),
  `xcB_small`, `cenZ_quad_large`, **`cenZ_units`** (later window bound at `nX = 0` + guard term `≤ qa·capLJ·u +
  (bLJ+18)·u + qa·u` for `1 ≤ qa < 2^100`, `qp ≤ 2^26`, `nV ≤ 2^62`, `TV ≤ qa + 2^63`).
* `SBCz`: `tsFrozenG_censusK` (census reader frozen at any window forest), **`J7CenOpZ`** (same parameters as
  `J7CenOpP`; forest `forestC`, window computation `A` then `RbC PreOC kJ shield3bOutJointGeo`, `hpos` derived by
  `SBNs.hposC`, `rep = []`, `X = ∅`; fields `hPreK`, `hPreT`, `hfitC`, `hL64`, `h9`, `rt`, guarded `hPreW`, `xF`,
  `tsL`, `a₁`, `hts`, `ha1`, `hFCen` outside `XcZ`, `hnV62`, `hTV`), **`J7CenOpZ.bound`** (extra premise `1 ≤ qa`;
  right-hand side exactly `J7CenOpP.bound`'s, i.e. the census slot `εCenJ qa + qa·uJ`). The guard's term sits in the
  slot's `qa·u` (unused below `2^64` queries; above `2^63` the four quadratic terms plus the guard are `≤ 100·qa²`).

### Item 2 (part): `SBSz` (gate sj7b-g45): `hfitC_S` (from `384 ≤ L`, `jointChildOps_bounds`), `h8_of_h9`.

Posted "J7b CO READY" (16:01:40Z) with the statement, bound term and classified premise list.

### Coordinator's added item (block reader / block hF): `SBLwG` (gate sj7b-g46)

* **`tsFrozenG_oRd`**: any claim-terms reader `fun P xθ => g (oRd A x dflt P (Block.absAt xθ.1 pA))` is frozen at
  `childXH a₁ Wc` for `pA < a₁`, at every window forest (the block reader for any anchor reader `x`);
* **`hcLater_jBSPG`**: `SBLwP.hcLater_jBSP` on `ljCsFLG` (`xF`, `tsL`), `hF` returning `LaterFactsESG` at the claim terms
  of the window's own log (`bi.A`'s then the forest's), pinned (`PinB`, replay equations, `PinR`), outside `Xo`.

### Review of J7c's M1 twin (SWVdE, sj7c-g46): no finding. `hlogA` is discharged by `SBLs.b4SSw_log` inside
`vdSS3wE` (not a premise); the window pass is a parameter (same proofs); `hX` is a matrix pin shown at the final
instance by `hX_fin`. Note: its docstring carries a timestamp (as do the older gated SBXo/SBLwP docstrings).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `65104eb04`, `1dbb0d27e`, `f05646a4f` | merges | root-import conflicts kept both sides | |
| `1ace9a824` | `SBUz.lean`, `SBCz.lean` | sj7b-g44 PASSED (AXIOMS OK 2,000 / 61,898; NONVACUITY OK 1,267) | `f75a37e4cc6d92683873492b2ec95b280dc7ecda5cf2d44772863f25d7abe584` |
| `c636a2bf6` | root imports of SBUz, SBCz | built in sj7b-g45 | |
| `ca89691b9` | `SBSz.lean` | sj7b-g45 PASSED (AXIOMS OK 2,001 / 61,903; NONVACUITY OK 1,268) | `760b4e7e34519458...` |
| `0a75e2b8a` | root import of SBSz | built in sj7b-g46 | |
| `0dcacce5a` | `SBLwG.lean` | sj7b-g46 PASSED (AXIOMS OK 2,002 / 61,907; NONVACUITY OK 1,269) | `f9bad4d5ed54b20d369e6bad2fe3969c61f23d469515fc9e8df7bbad8fa8a80b` |
| `de9343286` | root import of SBLwG | builds in the next gate (sj7b-g47) | |

## Plan for the next session

1. co satisfiability at S, window combinatorics: build the census window at `SBHrC.jfJC` (`Jc`, `xF := childXH a₁ Wc`,
   `tsL := tsLC ..` with `hts` from `SBCz.tsFrozenG_censusK`), offsets (`a2 ≥ 9`, `SBOf`), `WdCen`, `hdCen`, `chsCen`,
   `hwinCen`, `hshCen`, `hhbCen`, `hchsCen`, `hℓCen`, `hnVCen`, `hBCen`/`hBle`, `hnV62`.
2. `hFCen` outside `XcZ`: `ancTs` on the cut via `traceBindFromOuterAnchor_of_chain`; the bind chain is `RbC`'s.
3. `hPreK`/`hPreT` from the reduction lane's key clause at `PreOCS` (in progress there; `NoTrJk.keySepJS` gated).
4. IO window check: J7c's `SWIoE.hcIO_SE` / `hcIO_SE2F` (posted) against J7's `BatIo` once J7 re-posts it.
5. J7 instantiates `SBLwG.hcLater_jBSPG` / `tsFrozenG_oRd` with the block anchor reader; answer its questions.

## Session 22 (2026-12-08)

Merged `claude/seal-red` @ `0736bc7e5`, `claude/seal-j7c` @ `908a842bf`, `claude/seal-j7` @ `2395deb75`
(`claude/seal-j8` @ `f38f5f4bb` already in); root-import conflicts kept both sides, no duplicate, every imported file
exists (2,047 imports); no existing Lean file changed.

### FINDING J7b-hd1 (posted 16:14:53Z; ruling option (a), 16:16Z)

`co.hFCen` (SBCz.J7CenOpZ) was not satisfiable for ANY heads function: `LaterChainFactsG.hτC` equates the window
heads' chain with `τ = pre ++ K2 ++ K3 ++ KB ++ ZZ`, and `K2`'s steps (`lStps`, `lt3Stps`) absorb `fpB [ptarget2]`
(the fold result from the drawn `ε`) and the drawn positions in `gens2`. The heads are a function of the window
computation's output `(A.bind (RbC ..)).run G`, and `RbC` stops at the anchor, so no output determines those
messages. Ruling (a): the census replay also runs and RECORDS the joint later verification; `hdCen` := guarded lifted
step heads of the recorded census ops; the replay's chain-step queries are freed by `rep` (the same one-chain
listing), Merkle/leaf queries are non-links (keys ≠ `some kJ`); `B ≤ 2·19·capLJ ≤ 2^25`, `bV` inside the `2^26`
room; constant unchanged. Option (b) (adaptive forest) declined.

Route posted (16:16:14Z) after the coordinator's check-first: no existing recording pass runs the joint verification
(`SBHBr.vOCS` = `vSingOCT`: IN, block frames with tower records, OUT-C decode; `SWPassE.vOCSE`: + run-chain replay;
`RDSe2.vOCSE2`: + block tower records under `some kO`). Reusable: `TwRung.jcLaterChainOCT` (recording later chain,
value `laterChainR lrV2` at `auLeaf (lrV2OC).oc`, `SBAuS.laterChainA_run`), the `TwPrim` recording primitives, the
non-recording joint first rung `CenFjOCSJ.firstJointOCA`. New: a recording twin `firstJointOCAT` with its `prj`
lemma, `RbC2`, its bound, the co twin with `rep`, `hpos` on the extension, heads, `hFCen`.

### Item 1 (head-independent part): `SBWz`

`ljZ_ns`, `ljZ_rounds` (19 rounds at J), `ljZ_eps`, `potSk_ljZ_le`; **`wCenZ`** (wK2 at `ljCsFLG`), **`wCenZ_is`**
(`hwinCen`), **`wCenZ_heads`** (`hchsCen` at `CenWinJ.chsCenJ`; `hℓCen`/`hnVCen` by `chsCenJ_len`/`chsCenJ_fLen`),
`sum_le_len`, **`wCenZ_bndL`** (any listing ≤ `|l|·bCenJ`), **`wCenZ_bnd`** (`hBCen`), **`wCenZ_bnd2`** (two listings ≤
`2·bCenJ`), **`hBle2_J`** (`2·bCenJ s2J s3J εmax ≤ bLJ·u` for `εmax ≤ capLJ·u`: 31,591,338 ≤ 33,554,432),
`hnV62_of`.

### Item 4 (IO window check): NO FINDING

`SWIoE.hcIO_SE2F.hw` is `BatIo.hwIO_BJ`'s conclusion at `Ap := ApSE2 ..`, `fk k := fOutT o0 k.1`,
`sx k := ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2`, `sk k := fun _ => sqSk (sx k)`, `εmax k := scEps 1`,
`Wd := wdB gS (gBJS .. (wIOS .. sx) gT) hi` (same profile, key, offsets, start `hdrLen + posH + 1`, root, cap 1);
textual check, not type-checked.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `639e8f99d`, `8a1997d72`, `9eba1a269` | merges | root-import conflicts kept both sides | |
| `75f980f0e` | `JRunSoundClosure/SBWz.lean` | sj7b-g47 PASSED (2,102 source modules; AXIOMS OK 2,018 / 62,087; NONVACUITY OK 1,285; also built SBLwG's root `de9343286`) | `9cdc9664aaf4e2e5a2c9df3e1ddbc1e32ede4ff119b449dd9b7426f1b1aad9fe` |
| `7a33c18be` | root import of `SBWz` | builds in the next gate (sj7b-g48) | |

## Plan for the next session (ruling (a) on J7b-hd1)

1. `SBFjT`: recording twin `firstJointOCAT` of `CenFjOCSJ.firstJointOCA` from `TwPrim` (`wOGuard`, `wOps`,
   `jcDrawFieldOCT`, `jcFoldRoundsOCT`, `jcChIdxOCT`, `jcDrawsOCT`), `prj_firstJointOCAT` (= `firstJointOCA`, so
   `firstJointOCA_run` / `_bounded` carry over).
2. `SBRb2`: `RbC2 := RbC`, then on `some` the recording joint verification (`firstJointOCAT`, then
   `TwRung.jcLaterChainOCT (auLeaf (lrV2OC).oc) .. ⟨s2J, s3J, sBJ⟩`); output = RbC's plus the record; bound
   `qPre + 1200 + 7500 + later chain's` (check `≤ 2^26` with `qPre ≤ 2^25`).
3. Heads: `hdCen` := `BatSZ.hdBS`-pattern guarded lifted step heads of (child header ops ++ record) under
   `some kJ`; `hshCen`, `hhbCen` by construction; `a2 .. aP` from the joint geometry (`SBOf.offsets_of_pin`).
4. co twin `J7CenOpZ2` (Rb := RbC2, rep G := `chsCenJ .. ((A.bind RbC2).run G)`, `hB` via `SBWz.wCenZ_bnd2`,
   `hBle` via `SBWz.hBle2_J`), its bound (same RHS), `hpos` on the extension (chain steps: RepAt; Merkle/leaf:
   non-links by `NoTrJk.keySepJS`), `hrep`.
5. `hFCen` outside `XcZ` at the recorded heads (`hτC` from the record; `ancTs` on the cut).

## Session 23 (2026-12-08)

Merged `claude/seal-j7` @ `ecdb35f7f` (BatTwW, sj7-g97) and `claude/seal-j8` @ `eab3a7f02` (FreshKeyJ, FreshKeyPJ,
FreshTowerJ, FreshBlkJ, FreshPinsJ; sj8-g113/g114); `claude/seal-red`, `claude/seal-j7c` had nothing new; root-import
conflicts kept both sides, no duplicate, every imported file exists (2,054 imports); no existing Lean file changed.

### Item 1 done: the recording joint first rung (`SBFjT`)

**`firstJointOCAT au tags C sites child ws root fr : OC (QB L) Dig (Option Batch × List Op)`** from the `TwPrim`
primitives (the source-column loop is `wLift`, recorded `[]`); **`prj_firstJointOCAT`** (`prj … = firstJointOCA …`),
`firstJointOCAT_fst`, `firstJointOCAT_log`, `bounded_of_prj` (a twin is bounded by its projection's budget),
**`firstJointOCAT_bounded`** (`7500` under `CenAuSJ.AuContract`).

### Item 2 done: `RbC2` and the room check (`SBRb2`); no finding

* The run replay must return the later tail as well: **`PreOut2 := Tr × Dig × List SiteJ × LaterP × LaterTail`**;
  `preOf P2` drops it (`dropT`) and is `RbC`'s `PreOC` (`preOf_run`, `preOf_log`, `preOf_bounded`). At S this is a
  twin of `SBX.PreOCS (KcS.kcS ..)` whose `kcProj` also returns `decodeJoint`'s tail; then `preOf P2S = PreOCS (kcS ..)`
  must be shown (an equation of computations), so `hPreK`/`hPreT`/`hPreM`/`hPreW` carry over.
* **`jVerT`** (`firstJointOCAT`, then `TwRung.jcLaterChainOCT au tags nL J.later fr.nextRoot b2 tail`), **`RbC2 au
  tags C nL P2 kJ J b : OC ((σ × List (List UInt8)) × RbOut × JRec)`**, `JRec := Option Tr × List Op`;
  `RbC2_fst`, **`RbC2_snd`** (= `RbC (preOf P2)`'s result), **`RbC2_log`** (`RbC (preOf P2)`'s log `++ extLog`),
  **`bindRbC2_prefix`**.
* **`RbC2_bounded`** at `auLeaf lo.oc`: `qPre + (1200 + (7500 + chainB lo.bd J.later))`; **`chainJ_eq`**:
  `chainB 1 shield3bOutJointGeo.later = 9289` (decide +kernel); **`bV2_room`**: `qPre ≤ 2^25 → bV ≤ 2^26`. The bV growth
  (17,989 queries) FITS `SBUz.cenZ_units`' `qp ≤ 2^26` room: constant unchanged.

### Item 3 (part): the guard on `RbC2` (`SBUz2`) and the heads (`SBHdC`)

* `SBUz2`: **`XcZ2`** (PredWR' or a collision on `A.bind (RbC2 ..)`'s log), **`xcZ2_prob_le`** (`(qa+bV)(3qa+1)/2^256 +
  collBound (qa+bV)`, `bV` as above), `predWR'_mono`, `noCollL_prefix`, **`not_xcZ_of_not_xcZ2`**, **`predWR_census2`**.
  With `bV2_room` this is `cenZ_units` at `qp := bV`.
* `SBHdC`: **`cenOps kJ J a`** (the child's 8 header absorbs `jointChildOps kJ key J root trial` at the outer key, then
  the record `a.2.2.2`; `[]` on refusal), **`hdCen L kJ J Wf hW hW64 off sHd e n := BatSZ.hdBS R_J (KsC kJ) .. (some kJ)
  rfl (cenOps kJ J) sHd e n`**, `hdCen_shape` (`hshCen`), `hdCen_hhb` (`hhbCen`), `hdCen_pos`, `hdCen_neg`,
  `cenOps_some`.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `a05a924eb`, `a4f808112` | merges of `claude/seal-j7`, `claude/seal-j8` | root-import conflicts kept both sides | |
| `d19398545` | `SBFjT.lean`, `SBRb2.lean` | sj7b-g48 PASSED (2,110 modules; AXIOMS OK 2,026 / 62,250; NONVACUITY OK 1,293; also built root `7a33c18be`) | `ee318a7f1a2a106a5feafa019c980baeb5e21a636e6beb26d41193fee8523dfa` |
| `ffd27bd57` | root imports of SBFjT, SBRb2 | built in sj7b-g49 | |
| `09f3c3b5e` | `SBUz2.lean`, `SBHdC.lean` | sj7b-g49 PASSED (2,112 modules; AXIOMS OK 2,028 / 62,277; NONVACUITY OK 1,295; also built root `ffd27bd57`) | `2cb92805c895b32d667a93843fd74a3b46db347f699cdf12c54fe0208f8f16f8` |
| `a7ec5ee1c` | root imports of SBUz2, SBHdC | builds in the next gate (sj7b-g50) | |

## Plan for the next session (ruling (a) on J7b-hd1, continued)

1. Offsets: `a2 .. aP`, `sHd`, `nH` at the census chain (8 header absorbs, then the joint first rung's operations
   at `sJ` with `gens.length = sJ.checks` on acceptance, then `K2`), from the joint geometry (`SBOf.offsets_of_pin`
   pattern); the parse `parseR (Wf · + off (some kJ)) (cenOps ..)` by `CBHdr.parseR_eq` at an explicit step list
   (`StpOK` = the absorbs' rule fit, the `hokZ` pattern), so `hdCen_pos` gives `stpHeads` of known steps.
2. `J7CenOpZ2` (new file): `J7CenOpZ` with `P2` (and `preOf P2` wherever `PreOC` was), `Rb := RbC2 (auLeaf
   (lrV2OC).oc) tg (attachmentCfg kJ nL) nL P2 kJ shield3bOutJointGeo`, `αCen := (ClsStmt Hdr × List (List UInt8)) ×
   RbOut × JRec`, guard `XcZ2` (bound `xcZ2_prob_le`, first rung via `predWR_census2`), `bV := qPre + 17989`
   (`bV2_room`), `rep G := chsCenJ () hdCen ((A.bind RbC2).run G)`, `B := 2·bCenJ` (`SBWz.wCenZ_bnd2`, `hBle2_J`).
   Bound: the same right-hand side as `J7CenOpZ.bound` (`cenZ_units` at `qp := bV`).
3. `hpos` on the extension: generalize `SBNs`'s `PZ` calculus with a RepAt disjunct; Merkle/leaf queries non-links
   (keys ≠ `some kJ`, `NoTrJk.keySepJS` / `AuContract`), child-chain queries before `a2 - 1` uncharged (trace-back
   shorter than the window start, `pz_bindJoint` pattern), later ones `RepAt` the listed census chain
   (`TailKs.posOK_repPK` pattern, the record = the operations replayed); `hrep` (every listed chain query is in the
   log: the replay asked them).
4. `hFCen` outside `XcZ2` at the recorded heads (`hτC` from the record; `ancTs` on the cut).
5. co at S: `P2S` (PreOCS twin with the tail, `preOf P2S = PreOCS (kcS ..)`), remaining parameters `hPreK`/`hPreT`
   (reduction lane), then post "J7b CO AT S".

## Session 24 (2026-12-08)

Merged `claude/seal-red` @ `bccfea662` (RedKW, RedKT, CenZS, sred-g99; SWDryW, SWCenZ, SWDry2 from J7c sj7c-g49) and
`claude/seal-j8` @ `95e9447f5` (SiteKeyJ, SiteStateJ, sj8-g116); root-import conflict kept both sides, no duplicate,
every imported file exists; no existing Lean file changed. Scope (coordinator, about 16:40Z): co at S only
(J7CenOpZ2 per hd1, plus PreOCS2); the window fields at ApSE2 and the block D data went to J7c.

### Item 1 done: the PreOCS twin (`SBPq`, gate sj7b-g50); same log, no finding

* Generic: **`inPreD_map`** (a pure map after `SBX.inPreD` moves into its default and continuation), `drop3`,
  **`PreOCS2 Lq cfg kc2`** (PreOCS's prefix, continuation with the later tail, result `PreOut2`), `prjK`,
  **`preOf_PreOCS2`** (`preOf (PreOCS2 kc2) = PreOCS (prjK kc2)`, an equation of computations).
* At S: `tlZ`, `tailOf`, `kcProj2`, **`kcS2`**, `prjK_kcS2`; the ruling's lemmas **`preOf_PreOCS2S`**
  (`preOf (PreOCS2 Lq cfg (kcS2 ..)) = PreOCS Lq cfg (kcS ..)`), **`PreOCS2S_log`**, **`PreOCS2S_run`**,
  **`PreOCS2S_bounded`**; **`kcS2_hPreM`** (the twin returns `(T.tr2, T.root, T.wc, fr, tail)` on a trace).
  Every PreOC fact transfers by `rw [preOf_PreOCS2S]`.

### Item 3 (generic part) done: `J7CenOpZ2` and its bound (`SBCz2`, gate sj7b-g51)

* **`xcZ2_prob_gen`** (XcZ2's probability at any budget `bV`), **`hposC2`** (hLaterJ_ASLZn's hpos at
  `Rb := RbC2 ..`: the RbC part by `SBNs.pz_RbC`, the verification part `extLog` by the field `hposE`).
* **`J7CenOpZ2`**: J7CenOpZ with `P2` (facts at `preOf P2`), `bV`/`hRbB`/`hbV`, αCen with `JRec`, `rep`/`hℓr`/
  `hposE`/`hrep`, `hBCen` over `rep G ++ chsCen ..`, `hFCen` outside `XcZ2`. **`J7CenOpZ2.bound`**: EXACTLY
  J7CenOpZ.bound's right-hand side (`CenZS.cenRhs qa`), matrix at `A.bind (preOf P2)`.

### Item 5 (part): the replay facts and budget at S (`SBCoT`, gate sj7b-g52) and the bridge (`SBCzS`, sj7b-g53)

`P2S`, `preOf_P2S`, **`hPre2S`**, `hqPre2S`, **`hPreK2S`**, **`hPreT2S`** (RedKT through the projection),
**`hPreM2S`**, `bVS`, **`hRbB_S`** (lrV2OC, `auContract_S`), **`hbV_S`**. `SBCzS`: **`cenB_of_Z2`** (J7CenOpZ2 at S's
families gives `Pr[CenZS.CenEvS .. (preOf P2) ..] ≤ cenRhs q`), **`cenSU_Z2`** (the census slot `εCenJ q + q·uJ`).

Design note (posted): at S take `rep G := chsCenJ` over the UNGUARDED lifted heads (`BatSZ.hdBHS`), not `hdCen`:
`SBWz.wCenZ_bndL` bounds any one-chain listing, so `B = 2·bCenJ` holds and `RepAt` does not depend on the head guard.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `0b8ef6878` (+ fast-forward to `bccfea662`) | merges of `claude/seal-j8`, `claude/seal-red` | root-import conflict kept both sides | |
| `0dc29a396` | `SBPq.lean` | sj7b-g50 PASSED (2,127 modules; AXIOMS OK 2,043 / 62,644; NONVACUITY OK 1,310; also built root `a7ec5ee1c`) | `6929d6fc2cc0c98133d76c2b8b83be71b5fea610dfe03c85bff526b0d837d948` |
| `a72b7be1f` | root import of SBPq | built in sj7b-g51 | |
| `8ada9f9c2` | `SBCz2.lean` | sj7b-g51 PASSED (2,128 modules; AXIOMS OK 2,044 / 62,763; NONVACUITY OK 1,311) | `238e7d63ce909a5ce3c3e460554f339ffc61cb2676311c01ecaa84fc619e4db5` |
| `e35d6a279` | root import of SBCz2 | built in sj7b-g52 | |
| `edc6bf88e` | `SBCoT.lean` | sj7b-g52 PASSED (2,129 modules; AXIOMS OK 2,045 / 62,775; NONVACUITY OK 1,312) | `6f7a33d9b34cd4c83531d3610c3d6056007ed6c86d1bb6e189c08b50c3a55720` |
| `1febf0ddd` | root import of SBCoT | built in sj7b-g53 | |
| `0130cfaab` | `SBCzS.lean` | sj7b-g53 PASSED (2,130 modules; AXIOMS OK 2,046 / 62,779; NONVACUITY OK 1,313) | `3672d798cde4e0c4c488c3078e779282f07f0d85997c1f243bc566f807cda0dd` |
| `61eaba809` | root import of SBCzS | builds in the next gate (sj7b-g54) | |

## Plan for the next session (co at S)

1. Offsets `a2 .. aP`, `sHd`, `nH` at the census chain and the parse of `cenOps` (8 header absorbs, the first
   rung's operations at `sJ`, then `K2`), `CBHdr.parseR_eq` at an explicit step list; `hdCen_pos` then gives
   `stpHeads` of known steps (needed by `hwinCen`/`hFCen`).
2. `hposE` and `hrep` at S with `rep G := chsCenJ () (hdBHS .. (cenOps kJ J)) ((A.bind RbC2).run G)`: verification
   queries under keys other than `some kJ` (Merkle/leaf) are non-links (`pz_keys`); child-chain queries before the
   window start are uncharged (trace-back shorter than `a2 - 1`, the `pz_hdr` pattern); later ones `RepAt` the listed
   chain (the record = the operations replayed, `TailKs.posOK_repPK` pattern); `hrep` (the replay asked every listed
   chain query). Then `hBCen` by `SBWz.wCenZ_bnd2`, `hBle` by `SBWz.hBle2_J`.
3. `hFCen` outside `XcZ2` at the recorded heads (`hτC` from the record; `ancTs` on the cut).
4. co at S: assemble `J7CenOpZ2 .. (auLeaf lrV2OC.oc) (attachmentCfg (kJS cfg) 21) (P2S ..) (aProj s0 A) q` from
   `SBCoT` (hPre, hqPre, hPreK, hPreT, hPreM, bV), SBSz (`hfitC_S`), SBWz (window, B), the reduction lane's
   `hPre_no_trace` / `hPreW` at PreOCS (transfer by `preOf_P2S`); then `SBCzS.cenSU_Z2` (gated) and post "J7b CO AT S" with the remaining parameter list.

## Session 25 (2026-12-08)

Merged `claude/seal-j7c` @ `a51fff31e` (= `claude/seal-j7`; contains `claude/seal-red` @ `c8b761189`: BatPb, BatPbS,
sj7-g100); no conflict; no existing Lean file changed.

### Item 1 (part): the records of an accepting joint verification (`SBRec`, gate sj7b-g54)

Scoping finding (no FINDING, design only): `hFCen` needs `LaterChainFactsG.hτC` (the window heads' chain is
`pre ++ K2 ++ K3 ++ KB ++ ZZ` with `K2 = opTrace .. (stpsOps (lStps ..))`), `hok2/3/B` (`StpOK` of `lStps`/`bStps`
under `Wf (· + offK kk)`), and `hposE`/`hrep` need the parse of `cenOps` to be a known step list. No existing lemma
identified the record of `jVerT` (BatRecJ.frT_rec covers only the block first rung `jcFirstReplayOCT`). `SBRec` does:

* `fjStpsC ms rs w2 tgt pt gens := s2C .. (idxCnt sJ.checks sJ.checks) tgt ++ t3StpsC pt gens ++ batStpsC (1+2|gens|)`,
  `fjStpsC_ops`, `lStps_ops`, `bStps_ops` (step lists as operations);
* **`fjT_rec`**: an accepting `firstJointOCAT` (any `au`) records `stpsOps (fjStpsC fr.fold.maskSum fr.fold.rounds
  fr.nextRoot tgt r2.2.1 gens)`, with `claimBatch .. = some (tgt, ts)`, the draw/fold/index/column run equations,
  `|rounds| = sJ.rowVars`, `|r3.1| = |gens| = |fr.cols|`;
* **`rpT_rec`** (later rung: `stpsOps (lStps T root b p (idxCnt c c) pt gens (1+2|gens|))`), **`bsT_rec`** (BASE:
  `stpsOps (bStps .. (idxCnt c c))`), **`chainT_rec`** (W2 ++ W3 ++ BASE), **`jVerT_rec`** (first rung ++ chain);
  `jcLaterColsOCA_len`, `jcSrcColsOCA_len`.
* Lean hazard met: `wOBind_some` against a hypothesis whose transcript is `runOps (liftH G) b.tr ops` made the
  unifier evaluate the absorbs (whnf timeout at 6M heartbeats); `generalize runOps (liftH G) b.tr ops = t0 at h ⊢`
  first fixes it.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `81ba0d65e` | `JRunSoundClosure/SBRec.lean` | sj7b-g54 PASSED (2,133 source modules; 2,051 in axioms scope, AXIOMS OK; NONVACUITY OK; also built root `61eaba809` (SBCzS)) | `feca07228d150a4ed65d51a4678635d9b838fb2d4e24c4398f897e5c306cf6e1` |
| `9e8897ee8` | root import of SBRec | builds in the next gate (sj7b-g55) | |

## Plan for the next session (co at S, continued)

1. `WfCen`/`offCen := 0` from the counter positions of the census step list `Zc := jointChildOps as .ab ++ fjStpsC ++
   lStps W2 ++ lStps W3 ++ bStps` (`ε` at 0, fold rounds at 1..R, `m2J` at 1+R, `wBJ` at 1+R+m2J, then each rung's);
   `StpOK WfCen 0 Zc` on acceptance (`|gens| = checks` by `SBOf.chIdx_len` and the guards); `parseR = Zc`
   (`CBHdr.parseR_eq`); `a2 = |pre| + 4` etc. from `SBOf.offsets_of_pin`; `sHd`, `nH`.
2. `hposE`/`hrep`: key-filtered replay of `jVerT` (`TailKs.RepPK` with ops := the record; twins of
   `TailRep.repPK_replay/_base/_chain` at `au`, Merkle keys outside `some kJ` by `KeyTailS.auLeaf_keysQ` + `keySepJS`),
   then `TailKs.posOK_repPK` at `rep G := chsCenJ () (hdBHS .. (cenOps kJ J)) ((A.bind RbC2).run G)`.
3. `hBCen` (`SBWz.wCenZ_bnd2`), `hBle` (`hBle2_J`); `hwinCen`/`hchsCen` (`wCenZ_is`/`wCenZ_heads`), `hts`.
4. `hFCen` outside `XcZ2` (LaterFirstVals, LaterChainFactsG at `Zc`'s trace, `SBVl` roots); then co at S.

## Session 26 (2026-12-08)

Merged `claude/seal-j7` @ `2d219162d`, `claude/seal-red` @ `4fc6ce8c6`, `claude/seal-j7c` @ `1134560cc`,
`claude/seal-j8` @ `4d270f755`; no conflict; no existing Lean file changed.

### Item 1 (core): the census rule and the parse (`SBZc`, gate sj7b-g55)

* **`nsCen Gm := SWTwB.rsRep sJ ++ SWTwB.rsLat Gm`** (the census chain's squeeze runs), **`WfC ns c := Link.wRuns 0
  ns c.toNat`** (the census rule; take `WfCen := WfC (nsCen shield3bOutJointGeo.later)`, `offCen := fun _ => 0`),
  `WfC_pos`, `WfC_le`, `nsCen_pos`; **`stpOK_WfC`** (runs `= ns`, sum `< 2^64` give `StpOK (WfC ns) 0`).
* `chIdxT_len`; **`rpT_recL`**, **`chainT_recL`**: SBRec's rung/chain records with the lengths kept
  (`|rounds| = rowVars`, `|gens| = checks`), so the rung BAT draws are `1 + 2·checks` (LaterChainFactsG's form).
* **`Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3`** (child absorbs ++ `fjStpsC` ++
  `lStps` W2 ++ `lStps` W3 ++ `bStps`), **`sqLs_Zc`**, **`stpOK_Zc`**, **`parse_Zc`** (`parseR (fun c => WfC .. (c + off
  (some kJ)))` of its operations IS `Zc` when `off (some kJ) = 0`).
* **`cenOps_Zc`**: on an accepting `jVerT`, `cenOps kJ J (b, some (x, some z), v) = stpsOps (Zc ..)` at the run's
  values, with the first rung's run equations (claimBatch, draw, fold, chIdx, source columns), the chain's (W2, W3,
  BASE), all lengths, and the parse. At S: `geoS`, `sumS` (decide). Premises: public geometry only.

### Item 1 (offsets): `SBZo` (gate sj7b-g56)

`foldOpsT_len`, `fjOps_len`, `bOps_len`; constants `fjN`, `lN s`, **`a2C`** (`8 + fjN + 4`), **`b2aC`, `a3C`,
`b3aC`, `aBC`, `aPC`** (SBOf.offsets_of_pin's closed forms), **`sHdC`** (`19 + 2·sJ.rowVars + 2·sJ.checks`),
**`nHC`**; **`cenOps_len`** (`|stpsOps Zc| = nHC` at the shape's lengths); `ord_C` (the bundle's `ho0..ho4`, `h9`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `65522159d` | `JRunSoundClosure/SBZc.lean` | sj7b-g55 PASSED (2,147 source modules; AXIOMS OK 2,063 / 63,120; NONVACUITY OK; also built SBRec's root `9e8897ee8`) | `1b88cd9010315be635f1fb5a3f8dff4a135f41a25fb7527a2e7775ae91f24f57` |
| `b587c1f05` | root import of SBZc | builds in sj7b-g56 | |
| `985c640cd` | `JRunSoundClosure/SBZo.lean` | sj7b-g56 PASSED (2,148 source modules; AXIOMS OK; NONVACUITY OK 1,331; also built root `b587c1f05` (SBZc)) | `d79ad82d863d604ee9d74480661873ecd8b62405f11380bde03d6b23f020ef0a` |
| `3e6b6474a` | root import of SBZo | builds in the next gate (sj7b-g57) | |

## Plan for the next session (co at S, continued)

0. Merge `claude/seal-red` @ `2aaa4c51c` (gated sred-g104: `RedDcI.noTraceC_S`, NoTraceC at S at `PreOCS Lq cfg (kcS ..)`); transfer
   `hPre_no_trace` (and `hPreW` when posted) to `P2S` by `SBCoT.preOf_P2S`.
1. The head guard on accepting runs: `GdBS sHdC (a2C - 1) (nHC ..)` at `cenOps` (RunHd.heads_items at `Zc` under
   `WfC (nsCen ..)`, `FitJ.stpHeads_length`, take of `liftF` over fitting heads; fits: `R_J = fun _ => false`, absorb
   lengths fixed except BASE's msg/pads, bounded on acceptance by `SWTwB.okR_base`'s ShR or BASE's guard
   `p.msg.length = s.width ∧ p.pads.length = s.pads`); then `hdCen = hdBHS` on accepting runs.
2. `hposE`/`hrep` (key-filtered replay of `jVerT`, `TailKs.posOK_repPK` at `rep G := chsCenJ () (hdBHS ..)`).
3. `hBCen` (`SBWz.wCenZ_bnd2`), `hBle` (`hBle2_J`), `hwinCen`/`hchsCen` (`wCenZ_is`/`wCenZ_heads`), `hts`.
4. `hFCen` outside `XcZ2`: LaterChainFactsG at `Zc`'s trace (`pre` = child ++ first-rung trace, `offK := fun _ => 0`,
   hok2/3/B by `stpOK_right` of `stpOK_Zc`, ha2.. by `SBZo`), the twin's gens/pt = PinR's (same oracle); then co at S.

## Session 27 (2026-12-08)

Merged `claude/seal-red` @ `2aaa4c51c` (RedTwP, RedTwS, RedDcI, sred-g104), `claude/seal-j7` @ `0a6c97704`,
`claude/seal-j7c` @ `008e580d4` (`claude/seal-j8` already contained); no conflict; no existing Lean file changed.

### Item 0 done: `hPre_no_trace` and `hPreW` at `P2S` (`SBNtW`, gate sj7b-g57)

* **`hPreNT2S`** (`J7CenOpZ2.hPre_no_trace` at `P2S`, `kJ := kJS cfg`, `hLJ := fitJS hL20`): `RedDcI.noTraceC_S`
  through `SBCoT.preOf_P2S`; premises `Lq < 2^64`, the domain pin, `JHdrPinS cfg.hw` (public).
* **`hPreW2S`** (`J7CenOpZ2.hPreW` at `P2S`, `rt := RootFS.rtRootS cfg.pubAt A`): `RootFS.preWCS`. Form note (no
  finding): the field is guarded by `¬ PredWR` (smaller event), so `RootPw.preWCS'` (guarded by `¬ PredWR'`) does
  not fit it; its base `preWCS` does. The single prediction event charged is `PredWR' qa rt` inside `SBUz2.XcZ2`.

### Item 1 done: the head guard on accepting runs (`SBGd`, gate sj7b-g58)

`pfxC` (child absorbs ++ first rung ++ the second rung's first three absorbs), `restC`, **`zc_split`**,
**`pfxC_len`** (`sHdC` steps), **`pfxC_ops_len`** (`a2C - 1` ops), **`pfxC_fit`** (S's geometry, `2^20 ≤ L`),
**`gdC`** (`GdBS sHdC (a2C - 1) nHC` on an accepting `jVerT`, via `BindEvJ.bindHd_take` and, for the bound,
`RDHr.liftF_pfx_items`, no fit premise on BASE), **`hdCen_acc`** (`hdCen = hdBHS` there).

### Item 2 (part): the census run shape on EVERY run (`SBOk`, gate sj7b-g59)

Design note for `hposE` / `hrep` (rep := `chsCenJ () (hdBHS ..)` per ruling): both quantify over ALL `G`, refused
runs included. `hrep` would be false at a run whose recorded census ops do not parse whole-stepped under `WfC
nsCen` (the fallback parse lists single steps whose squeeze heads expand to `WfC c` unasked squeezes). `SWTwA.OkR`
settles this: **`okR_fjT`** (the joint first rung records `rsRep sJ` or a prefix, on every run; twin of
`SWTwB.okR_replay`) and **`okR_jVerT`** (the joint verification records `nsCen J.later` or a prefix, with `okR_later`,
public `LatOK J.later`). With `SWTwA.stpOK_sqLs` (prefix runs) every run's `child ++ record` is whole-stepped and
fits, so `hdBHS`'s items ARE the run's census operation items (`RunHd.heads_items`).


| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `5bbe62823` | `JRunSoundClosure/SBNtW.lean` | sj7b-g57 PASSED (2,161 source modules; AXIOMS OK 2,077 / 63,338; NONVACUITY OK 1,344; also built root `3e6b6474a` (SBZo)) | `5c72423bb246455852ce3b0997a81ae4e1ddb5432cfb2d17dd1a4c68e5b4c273` |
| `c60fa1618` | root import of SBNtW | built in sj7b-g58 | |
| `bb4a97c15` | `JRunSoundClosure/SBGd.lean` | sj7b-g58 PASSED (2,162 source modules; AXIOMS OK 2,078 / 63,356; NONVACUITY OK 1,345) | `0ec831cf46c3ed6f8c2ca8efc7550390d6c62ef727229067b9199d461433a7ca` |
| `d949e3ee3` | root import of SBGd | built in sj7b-g59 | |
| `04c340289` | `JRunSoundClosure/SBOk.lean` | sj7b-g59 PASSED (2,163 source modules; AXIOMS OK 2,079 / 63,360; NONVACUITY OK 1,346) | `40fa8eaedaaf82a0b2adef29e10eccc6017063514812c496d7838be4f986cb76` |
| `cb87d80fc` | root import of SBOk | builds in the next gate (sj7b-g60) | |

## Plan for the next session (co at S, continued)

1. `hdC_items` (every run): `cenOps` = child ++ record, `ShR` of a prefix of `nsCen` (child via `SBSz.hfitC_S` /
   `shR_absAll`), `StpOK (WfC nsCen) 0` by `stpOK_sqLs`, `parseR_eq`, `RunHd.heads_items` (fits from `ShR`'s lengths,
   `opItems_fit`, `noRkJ`).
2. `hposE`: per-G case split on `P2`/bind (extLog `[]` otherwise); `TailKs.RepPK` of `jVerT` from the child with ops :=
   its record (Merkle keys outside `some kJ`: `KeyTailS.auLeaf_keysQ`, `keySepJS`), then `TailRep.posOK_ask` at
   `m := 8` (child's start/absorbs from the bind, as in `SBNs.pz_RbC`), `chgF_of_ldec_none`. `hrep`: the chain's
   queries are the bind's and the replay's (hdC_items).
3. Window facts (`wCenZ_is/_heads/_bnd2`, `hBle2_J`), `hts`; 4. `hFCen`; 5. co at S, post "J7b CO AT S".
6. (Coordinator, after CO AT S) the five window fields `hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk` at `ApSE2` / `gBJS`
   (PIN kr = 7, m2 = 69, wB = 551, lat = rsLat laterV2) from `SBLwG.hcLater_jBSPG`, SBFm / SBIc / SBFl, for
   `RedFin.dry5_badSUV`; post on the log.

## Session 28 (2026-12-08)

Merged `claude/seal-j7c` @ `2522c6297` (contains `claude/seal-j7` @ `bd70f6cb1` and `claude/seal-red`: SWRepA,
SWRepB sj7c-g55, SWLpA sj7c-g56, BatHgG/BatHgS sj7-g106) and `claude/seal-j8` @ `00e5ec296` (SiteCurJ, SiteInCurJ,
sj8-g121); no conflict; no existing Lean file changed. Ruling red-sc1 (forall A, forall q) answered on the log: every
gated J7b at-S piece is A-free or takes `A` (and `qa`, `hA`) explicitly.

### Item 2 core: the recording joint verification's record is faithful on EVERY run (`SBFa`)

* **`RecW Ks H A t out`** (the `Ks`-keyed log entries of `A` are the replay `jOpsOC t record`'s log; a transcript read
  off the value is the replay's end), combinators `recW_ret/ops/lift/liftO/bind/bindT/bindO/oBindT/oGuard`, `recW_key`;
* the recording primitives `recW_sq`, `recW_ab`, `recW_drawField`, `recW_adv`, `recW_fold`, `recW_idxLoop`,
  `recW_chIdx`, `recW_drawStep`, `foldNone`, `recW_drawFold`, `recW_draws`;
* **`AuK Ks au tags`** (the authenticator asks only outside `Ks`), `allQ_srcCols`, `allQ_laterCols`, `allQ_baseCols`;
* **`recW_fjT`**, **`recW_rpT`**, **`recW_bsT`**, **`recW_chT`**, **`recW_jVerT`**, **`fKs_jVerT`**.

### Items 1 and 2 done: `hdC_items`, `hposE`, `hrep` (`SBPe`)

* run cases of `RbC2` / `extLog` / `RbC` (`RbC2_runN1/N2/SS`, `extLog_N1/N2/SS`, `RbC_logS`); **`bindDec`** (the
  accepted bind's log ends with the child's fresh start and header absorbs; the child is their replay);
* **`itemsCen`**, **`cenOps_shR`** (on EVERY run the census operations have the run shape of a prefix of
  `nsCen J.later`: child absorbs by `hfitC`, record by `SBOk.okR_jVerT`), **`hdC_items`** (every run: the unguarded
  heads' items ARE the census operations' items under the joint key);
* **`repC kJ off o`**: `[((), hdBHS .. (cenOps ..) o)]` when the joint bind accepted, `[]` otherwise. Design note
  (posted, no finding): `chsCenJ () (hdBHS ..)` on a run whose bind refused lists the empty chain, whose start query
  was never asked, so `hrep` would be false there;
* **`coreJ`** (accepted bind: the verification's log meets `PosOK` with no counted position after any prefix ending in
  the census replay's log; every query of the listed chain is logged), **`hposE_C`**, **`hrep_C`** (the two
  `J7CenOpZ2` fields at `rep := fun G => repC kJ off ((A.bind RbC2 ..).run G)`, for every `A`);
* **`auK_leaf`**: `AuK (KsC kJ) (auLeaf lrV2OC.oc) tags` from `∀ r, KeySep (tags r) (some kJ)` (at S
  `NoTrJk.keySepJS`).

Premises of `hposE_C` / `hrep_C`: `2^16 ≤ L < 2^64`, `off (some kJ) = 0`, `hfitC` (at S `SBSz.hfitC_S`), `AuK` (at S
`auK_leaf` + `keySepJS`). Public facts only; satisfiable at S by those providers.

### Item 3 (part): the census listings' charge (`SBWb`, gate sj7b-g61)

`repC_len` (at most one chain), `chsCenJ_length`, **`bnd_le2`**, **`hBCen_C`**: any window charging a listing `l` at
most `|l|·B` (at S `SBWz.wCenZ_bndL`) charges `repC o' ++ chsCenJ () hd o` at most `2·B`; with `B := bCenJ s2J s3J
εmax`, `hBle` is `SBWz.hBle2_J` (constant unchanged).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | `claude/seal-j7c` @ `2522c6297`, `claude/seal-j8` @ `00e5ec296` | no conflict | |
| `cd7877e39` | `JRunSoundClosure/SBFa.lean`, `SBPe.lean` | sj7b-g60 PASSED (AXIOMS OK, NONVACUITY OK; also built root `cb87d80fc` (SBOk)) | `ac458f4c3a23b055d9daec8397491a0b1e8c9d712d834da01baca1ae16081581` |
| `1e3656972` | root imports of SBFa, SBPe | built in sj7b-g61 | |
| `e43342b1c` | `JRunSoundClosure/SBWb.lean` | sj7b-g61 PASSED (AXIOMS OK, NONVACUITY OK) | `d24bbb250ca7d7db2845900106dad858f9f09f4ff25f6d7a477eb17fb8c98101` |
| `5626ba68c` | root import of SBWb | builds in the next gate (sj7b-g62) | |

## Plan for the next session (co at S, continued)

1. `hℓr`: items of `repC`'s chain = `|cenOps o|` (`hdC_items`) `= |childOps| + |record|`; `|record| = |jOpsOC child
   record log|` (every op fits, `ShR`) `= |fKs jVerT log| ≤ |jVerT log| ≤` its budget (`SoundRO.runLog_length_le`,
   `SBRb2` bounds); take `ℓCen` the max of that and `nHC`.
2. Window at S: `WdCen := SBWz.wCenZ .. (hd := hdCen ..)`, `hwinCen` (`wCenZ_is`), `hchsCen` (`wCenZ_heads`),
   `hℓCen`/`hnVCen` (`chsCenJ_len`/`_fLen` from `hdCen_hhb`), `hBCen` (`SBWb.hBCen_C` + `wCenZ_bndL`), `hBle`
   (`hBle2_J`), `hshCen`/`hhbCen` (`hdCen_shape`/`_hhb`), offsets from `SBZo`, `hts`.
3. `hFCen` outside `XcZ2`; 4. co at S for every `A` (ruling red-sc1), post "J7b CO AT S"; 5. the five window fields.

## Session 29 (2026-12-14)

Merged `claude/seal-j7c` @ `6e07a1cd1` (fast-forward; contains `claude/seal-red` @ `777305035` FinD111/RedKs/RedHk/RedD8/
FinSeal and `claude/seal-j8` @ `0704157a0`; SWFnA/SWFnB, SWTlA/SWTlS) and `claude/seal-j7` @ `8a3af17f9` (BatXOt,
FINDING J7-s53); no conflict; no existing Lean file changed.

FINDING J7-s53 check (asked in the brief): nothing in this lane uses the block bind window's two closing absorbs. The
census window reads the census forest's own operations (`SBHdC.hdCen` = `BatSZ.hdBS` at `cenOps kJ`, key `some kJ`:
the joint child's eight header absorbs and the recording joint verification's record), never `opBk k`; the five block
window fields sit at `gRunSM`'s own windows (M, Sc, Rel, Lk) and at J7's `gT k .later`, not at `.bind`.

### Item 1 done: `hℓr` (`SBHl`)

* **`cenOps_len_le`**: on EVERY run the census operations number at most `8 + bJ` (`bJ` bounds `jVerT`): the record's
  operations fit (`SBOk.okR_jVerT`), so `|record| = |jOpsOC child record log|` (`RepTwI.jOpsOC_log_length`) `= |fKs
  log|` (`SBFa.fKs_jVerT`; child keyed `some kJ` by `SBPe.bindDec`, `SWTlA.jcNewOC_key`) `≤ |log| ≤ bJ`;
* **`hlr_C`** (generic, every `A`, any `ℓ ≥ 8 + bJ`), **`lJS`** (`= 16,797`, `lJS_eq`), **`hlr_S`** (S's
  authenticator `auLeaf lrV2OC.oc`, `tgS cfg`, `kJS cfg`, `keySepJS`; every `A`, `P2`, `C`, `nL`).

### Item 2 done: the window's run-independent fields at S (`SBWs`)

`hWCS`, `hW64CS` (the rule `WfC (nsCen J.later)`), **`hdCS`** (heads: offset `0`, `sHdC`, entry `a2C - 1`, cap
`nHC`), `hshCS`, `hhbCS`, **`nHC_le_lJS`** (one cap `ℓCen := lJS` for both listings), **`hlCen_S`**, **`hnVCen_S`**
(`nVCen := nHC + 1`), `hnV62_S`, **`ofs_S`**, **`hBle_S`** (`BCen := 2·bCenJ s2J s3J (capLJ·uJ)`), **`hts_S`**
(`TsFrozenG` at the census forest for every `oRd` log reader with `pA < a₁`, reader `childXH a₁`). `WdCen`,
`hwinCen`, `hchsCen`, `hBCen` are then one-line applications of `SBWz.wCenZ` / `wCenZ_is` (`hc := rfl` at `stC`) /
`wCenZ_heads` / `SBWb.hBCen_C` + `wCenZ_bndL` once `hFCen` fixes the schedule's reader parameters (`xF`, `Jc`, `a₃F`,
`labF`, `mw`, `tsL`, `kk`, `hasMsgB`, `labB`, `relB`, `hmP`, `labP`, `dVr..dMn`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | `claude/seal-j7c` @ `6e07a1cd1` (ff), `claude/seal-j7` @ `8a3af17f9` | no conflict | |
| `1a26e3abc` | `JRunSoundClosure/SBHl.lean` | sj7b-g62 PASSED (2,203 source modules; AXIOMS OK 2,119 / 63,950; NONVACUITY OK 1,386; also built root `5626ba68c` (SBWb)) | `733517a2f4a88a7fa029c68a24b5e4a32a9c37e4b43135d3467dd8b5f37f2dd0` |
| `6762d2433` | root import of SBHl | built in sj7b-g63 | |
| `7edcb72be` | `JRunSoundClosure/SBWs.lean` | sj7b-g63 PASSED (2,204 source modules; AXIOMS OK 2,120 / 63,964; NONVACUITY OK 1,387) | `446b226449315ecc1ce229e862c4957ac58755c2fa1af8e1e6f651ec93bd5e33` |
| `2e5b6bcca` | root import of SBWs | builds in the next gate (sj7b-g64) | |

## Plan for the next session (co at S, continued)

No provider of `LaterFactsESG` (or v1's `LaterFactsES`) exists anywhere yet, block side included (`SBLwG` keeps `hF` a
premise). Item 3 is new work, several sessions; split it:

3a. `LaterFirstVals` at the accepted joint first rung (`firstJointR .. = some b2`; values `T, rounds, eps, x0, point,
    ptarget, tw, pos, t5, label, gens, z, sc, tg, ps, w0, ts, m0, w2`; `SBRec`'s rung records, `SBOf.pin_lens`).
3b. `LaterChainFactsG` at `SBZc.Zc`'s trace: `pre` = child ++ first-rung trace, `offK := fun _ => 0`, `K2/K3/KB` the
    rung traces, `hok2/3/B` from `stpOK_Zc` (`stpOK_right`), `ha2..haP` from `SBZo` (`a2C` etc.), `hτC` from
    `SBGd.hdCen_acc` + `SBPe.hdC_items` + `SBZc.cenOps_Zc`, `hgd` (fits, `RlF`), `hrd`/`hcx` fix the reader `Jc`
    (`JFirst` at `sJ`), `a₃F`, `labF`, `xF := SBXn.childXH a₁ (WfC ..)`.
3c. `LaterRootQueriesS`: `Vx`, `rW/r3f/rBf/rMf` read off `advF A`'s run; the column queries are in the recording
    verification's log (`SBFa` records, `RbC2_log`).
3d. `hFCen` = the three, outside `XcZ2`, at the claim terms `tsL` of the window's own log (an `oRd` reader, so `hts`
    is `SBWs.hts_S`).
4. co at S: assemble `J7CenOpZ2` from `SBCoT` (replay facts, `bV`), `SBNtW` (`hPre_no_trace`, `hPreW`), `SBSz`
   (`hfitC`), `SBPe` (`hposE`, `hrep`), `SBHl` (`hℓr` at `ℓCen := lJS`), `SBWs` (window fields), `SBWb` (`hBCen`),
   `hTV`/`hCmV` with `Vx`; post "J7b CO AT S" (premises: public facts and `A.Bounded qa`, `1 ≤ qa < 2^100`).
5. The five window fields at `ApSE2` / `gBJSS` at the PIN for `RedD8.ksSUV8` from `SBLwG.hcLater_jBSPG` (needs its
   own `hF`: same provider as 3, block twin), `SBFm.hcM_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS`/`hcLk_SS` with J7's
   `BatWB.hwM_BJ`, `BatWX.hwSc_BJS`, `hwRel_BJS`, `hwLk_BJS`.

## Session 30 (2026-12-14)

No new gated work on `claude/seal-red`, `claude/seal-j7c`, `claude/seal-j7`, `claude/seal-j8` or the main line since
session 29 (nothing to merge). The session was stopped once by a process restart; it resumed from the untracked drafts.

### Item 1, part 1 done: `LaterFirstVals` from an accepted first rung (`SBFv`, gate sj7b-g64)

* `foldRounds_pt_len` (the fold point gains one coordinate per round), `mapM_fstK`, **`srcColsR_fst`** (accepted
  source columns' generators sit at the drawn positions);
* **`lfv_of_bat`** (generic in `J`, the shapes, the reader `tsOf`): `ε` on `T`, the fold, the position draw, generators
  at the positions and an accepted `firstBatchW` give a `LaterFirstVals` record whose fields ARE those values (20
  field equations returned);
* **`lfv_fjR`** (census): an accepting `firstJointR lr (liftH G) tags (attachmentCfg kJoint nttLog) ..` gives a
  `LaterFirstVals J nttLog sJ sJ.maskWords tsOf s2J L b2 G` for every `J` with `J.kr = sJ.rowVars`, `J.t = sJ.checks`,
  `J.h = sJ.codeLog` (all `rfl` at `SBHrC.jfJC .. sJ .. sJ.rowVars ..`) and the reader fact `hR` (at the statement
  `xθ`, `tsOf` returns the run's `claimBatch` terms); it names `T` (child after the fold-target and mask-sum absorbs),
  `rounds = fr.fold.rounds`, `x0`, `tw` (the W2 root absorb), the source columns, `t5 = jointT3 ..`, the census BAT
  label, `z = true`, `xθ`, and the three read messages `fpB [maskSum]`, `fr.nextRoot.toList`,
  `scalar,ordered-source-and-u` (exactly `SBHrC.fL_readAll_JC`'s, so `hrd` can be stated at them).

### Item 1, part 2 (core) done: the window chain's reading is the recorded trace (`SBTc`, gate sj7b-g65)

* `liftN_of_items`; **`forest_trace`**: at a root whose start is `(key, startMsg domain)`, the forest chain over items
  whose nest items are `(opItems 0 ops).map (NIt.std key)`, read through `toTFK`, IS `opTrace (liftH G) (Tr.newKeyed
  (liftH G) domain key) ops` read through `keyE key off` (`LaterChainFactsG.hτC` for every recorded operation list);
  **`forest_trace_split`** (cut at an operation prefix, `hτR`'s shape). At the census the item premise is
  `SBPe.hdC_items` and the root is `SBNs.stC`.

Design notes (no finding):
* The census reader `tsL := SBXn.tsLC (A.bind (RbC2 ..)) (forestC ..) sJ pA` (oRd over the prover AND the recording
  pass, as `SBXr` fixed): on hFCen's log `(advF A).runLog ++ RbC2 log ++ forest log`, `proverLog` is the whole
  `A.bind RbC2` log (`proverLog_runLog`), which holds the verifier's bind chain; `cutAt` stops at the anchor's first
  absorb. If the prover absorbed the anchor before asking the bind chain's last squeeze, that squeeze is a fresh query
  whose answer the prover named: `PredWR'`, inside `XcZ2`. Outside `XcZ2` the chain is in the cut and
  `FirstJointJCov.traceBindFromOuterAnchor_of_chain` gives `ancTs = some ts` (the reader fact `hR` of `lfv_fjR`).
* Bridge from hFCen's pure values to the recording record (`SBZc.cenOps_Zc`'s `b2, pt2, gens2, ..`): `hPreM` (P2 at
  S returns `(T.tr2, T.root, T.wc, fr, tail)`, `SBCoT.hPreM2S`), `FirstJointJCov.bindJointOC_run`,
  `SBFjT.firstJointOCAT_fst` + `CenFjOCSJ.firstJointOCA_run` (AuContract), and at S's leaf authenticator `SBAuS.laterChainA_run` (`(prj (jcLaterChainOCT (auLeaf lo.oc) ..)).run G
  = laterChainR lr (liftH G) ..`), `SBAuS.prj_replayA`, `prj_verifyBaseA`. Every piece of the bridge exists.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `00d18c5bd` | `JRunSoundClosure/SBFv.lean` | sj7b-g64 PASSED (AXIOMS OK, NONVACUITY OK; also built root `2e5b6bcca` (SBWs)) | `0f067a4b053401d05d7240d7a6526c45732a837c99450e034ca8eca9ab349582` |
| `bf27e918c` | root import of SBFv | built in sj7b-g65 | |
| `a9ce3642c` | `JRunSoundClosure/SBTc.lean` | sj7b-g65 PASSED (AXIOMS OK, NONVACUITY OK) | `ed1e2de85aa4b2b273548c7bbd7809fab4b70110a84df6ffbdd906ffcb85eea5` |
| `a70c7ae71` | root import of SBTc | builds in the next gate (sj7b-g66) | |

## Plan for the next session (the provider, continued)

1. **Bridge** (`SBBr2`-style, new file): on hFCen's premises at S, `(RbC2 .. (A.run G)).run G = (A.run G, some (dropT x,
   some (trial, child, ws)), (jVerT ..).run G)` with `((jVerT ..).run G).1 = some terminal`, and `cenOps_Zc`'s record
   values equal hFCen's (`b2`, `b3`, `bB`, `ptarget2/3`, `gens2/3` from `PinR` by determinism of the replays).
2. **`LaterChainFactsG` at the census**: `offK := fun _ => 0`, `kk := some kJ`, `pre` = child ++ first rung trace
   (`SBTc.forest_trace_split` at `Zc`'s operations, `SBPe.hdC_items` + `SBGd.hdCen_acc`), `K2/K3/KB` the rung traces
   (`b2.tr` = the transcript after the first rung: `firstBatchW_eq`'s `t5`), `hok2/3/B` from `SBZc.stpOK_Zc`
   (`stpOK_right`), `ha2..haP` from `SBZo`, `hpre` (`tRem` of whole steps), `hrd` by `SBHrC.fL_readAll_JC` at
   `SBFv.lfv_fjR`'s named fields, `hcx` by `SBXn.childXH_some`, `hgd` (fits of the first `a2 - 1` items, `RlF`).
3. **Reader fact `hR`** at `tsL := SBXn.tsLC (A.bind RbC2) ..`: `traceBindFromOuterAnchor_of_chain` on the cut log
   outside `PredWR'` / with `NoCollL` (design note above).
4. **`LaterRootQueriesS`** at `Vx := SBVl.VL .. ∘ tl`, readers `rW .. rMf` off the frames (the joint wire's tail; the
   twin of `SBVl.rawTower` for the joint proof inside the last frame), `SBVl.VL_q2/q3/qd/qm`.
5. `hFCen` = the three, co at S, post "J7b CO AT S"; then the block instance and the five window fields.

## Session 31 (2026-12-14)

Merged `claude/seal-red` @ `ab46baa6b` (the reviewed Sol / Astra deliveries; RedG6/RedG9/FinSl9) and `claude/seal-j7`
@ `c2db69fdb` (BatTk, BatMsg; ruling J7-s53 (a)); no conflict; no existing Lean file changed.

### Item 1 done: the bridge from the provider's pure values to the recording record (`SBBp`)

* **`rpT_recP`** (`SBZc.rpT_recL` with the rung's run values kept), **`pin_of_recP`** (at `auLeaf lo.oc` those
  values ARE `SBCp.PinR`), **`pinR_uniq`** (PinR pins `ptarget` and `gens`), **`chainT_recP`** (accepting recording
  later chain at the leaf: pure `replayR`, `replayR`, `verifyBaseR`, `PinR` at rungs 2 and 3, the rung transcripts
  `b3.tr`, `b4.tr` by `SBFa.recW_rpT`, the record);
* **`jVerT_fst_leaf`** (the recording joint verification's result = `firstJointR >>= laterChainR`),
  `cols_of_fjR`, `laterChainR_of`; **`cenOps_ZcP`** (`cenOps_Zc` with the later rungs pure and pinned and the
  transcripts `b2.tr`, `b3.tr`, `b4.tr`);
* **`bridgeC`**: on hFCen's premises (`(P2 b).run G = some (outer, root, wc, fr, tail)`, site facts, pure bind, first
  rung, both later rungs, BASE, PinR at 2 and 3; public `hau : AuK (KsC kJ) (auLeaf lo.oc) tags`) the recording
  census replay returns `(b, some ((outer, root, wc, fr), some (trial, child, ws)), record)`, the record accepts with
  `terminal`, and the census operations are `Zc`'s AT THE PROVIDER'S `b2 b3 bB ptarget2/3 gens2/3`, with the first
  rung's pure run equations, `child = runOps (newKeyed jointOpening (some kJ)) childOps` and the transcripts
  `b2.tr`, `b3.tr`, `bB.tr`.

### Item 2 (part): the chain's cut, whole steps and offsets at the census (`SBCc`)

* **`tauC`**: on an accepting recording census replay at S's rule (offset `0`) the chain over `SBWs.hdCS` read
  through `toTFK` IS `pre ++ (K2 ++ (K3 ++ KB))` (`pre` = keyed trace of the child's absorbs and the first rung from
  the joint opening; `K2/K3/KB` from `b2.tr`, `b3.tr`, `b4.tr`): `LaterChainFactsG.hτC` + `hτR` with `ZZ := []`;
* **`cutC`**: `hpre` (`tRem` of `pre` is `some 0`), `hok2`, `hok3`, `hokB` (at `offK := fun _ => 0`, `kk := some kJ`),
  and the lengths giving `ha2`, `hb2`, `ha3`, `hb3`, `haB`, `haP` at `SBZo`'s `a2C .. aPC`.

No finding; no premise carries a conclusion; constant unchanged.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | `claude/seal-red` @ `ab46baa6b`, `claude/seal-j7` @ `c2db69fdb` | no conflict | |
| `e74286ff4` | `JRunSoundClosure/SBBp.lean`, `JRunSoundClosure/SBCc.lean` | sj7b-g66 PASSED (2,247 source modules; AXIOMS OK 2,163 / 64,545; NONVACUITY OK 1,430; also built root `a70c7ae71` (SBTc)) | `6a20ae3f0f0922a6d72b54d730d87f4c4ba01ad7399af6f9d1ea129d674860cf` |
| `14ba32bc8` | root import of SBBp, SBCc | builds in the next gate (sj7b-g67) | |

## Plan for the next session (the provider, continued)

1. **`LaterChainFactsG` at the census** (new file): fields from `SBCc.tauC` / `cutC` and `SBBp.bridgeC`;
   remaining fields: `hrd` (`SBHrC.fL_readAll_JC` with `hd` = first `a₂` entries of `pre`, `es`/`ins`/`bat` cut of
   the first rung's trace from `child`, `T1 := child`, the first rung's values matched to `SBFv.lfv_fjR`'s `fv` by
   `bridgeC`'s pure equations), `hcx` (`SBXn.childXH_some` at `xθ := (τ.take a₁, 0)`, `tRem` of a whole-step prefix,
   `ZK60.Lib.SegmentRun.JTowerSound.LaterPos.tRem_pfx`), `ha2F` (reader constant), `hgd` (fits of the first `a2C - 1`
   chain items, as `SBGd.gdC`'s `pfxC_fit` / `RDHr.liftF_pfx_items`).
2. **Reader fact `hR`** at `tsL := SBXn.tsLC (A.bind RbC2) ..`: `traceBindFromOuterAnchor_of_chain` outside `XcZ2`.
3. **`LaterRootQueriesS`** (`SBVl` roots), then `hFCen`, co at S, "J7b CO AT S"; then the block instance and the five
   window fields.

## Session 32 (2026-12-14)

Merged `claude/seal-j7` @ `d34a15bce` (BatHdV, BatBIt, BatMsP, BatXSt sj7-g111, BatHbX sj7-g112); no conflict; no
existing Lean file changed. Coordinator ruling J7-s56 received (item 5: state the block instance of the provider and
`hcLaterF` with the PREFIX premise, the block prover's log a prefix of the window run's log, as a twin of
`SBLwP.hcLater_jBSP`; never instantiate through `hbiA`).

### Item 1 done: `LaterChainFactsG` at the census (`SBLc`, gate sj7b-g67)

* `a3FC` (`13 + 2·rowVars + idxCnt + 2·checks`), **`hdrC`** (the child's keyed absorbs from the joint opening),
  `s2C_run`, `s2C_len`, `t3C_len`, `take_trC`, `relE_ofC`, **`hgdC`** (the header guard at every cut);
* **`lcfC`**: on hFCen's premises (`SBBp.bridgeC`'s) and the reader fact `hR` (at the statement `(hdrC .., 0)`, the
  reader returns the run's claim terms), `∃ fv : LaterFirstVals (jfJC U hbij sJ hn hnQ sJ.maskWords e sJ.rowVars B wT
  (WfC ..) 8 9 (some kJ) id datB uB gYP) nL sJ sJ.maskWords tsOf s2J L b2 G` with `Nonempty (LaterChainFactsG (xF :=
  childXH 8 (WfC ..)) .. a3FC (jfBatLabC (some kJ)) .. (some kJ) (some kJ) a2C b2aC a3C b3aC aBC aPC Wd () a fr.nextRoot
  b2 tail b3 bB pt2 pt3 gens2 gens3 G fv)`, for every census window `Wd` with `Wd.heads () a = hdCS L kJ (RbC2 ..).run G`
  (`rfl` at `SBWz.wCenZ`). `hrd` by `SBHrC.fL_readAll_JC` and determinism of the first rung's draws (`ε`, the fold,
  the positions, the source columns) between `lfv_fjR` and `bridgeC`; `hcx` by `childXH_some`.

### Item 2: FINDING J7b-hR1 (reader fact not provable outside `XcZ2` as typed); generic piece `SBTb` (sj7b-g68)

* `FirstJointJCov.traceBindFromOuterAnchor_of_chain` is in fixture form: its premises name the chain digests
  `digOfNat n` (`hd_abs`, `hsq_chain.1`), false on oracle runs. **`SBTb.tbfoaG`** is its twin at any start digest
  `d0`, anchor = the chain's last digest (premises: log entries are oracle answers, `NoCollL`, the chain's queries in
  the log, the bind's shape).
* FINDING: the census reader `tsLC` cuts the log at the FIRST absorb (any label, `absAny`) of the anchor
  `r = trial.state`. The verifier's own queries before the bind's last squeeze absorb 32-byte proof data (the bind's
  `final-source-root` absorb, `P2`'s replay of the outer transcript). If that data equals `r` while no prover query
  names it, the cut ends before the bind chain, `ancTs` is `none`, `tsOf = [] ≠ ts`, and neither `PredWR' qa rt`
  (names from the prover's first `qa` entries only) nor a collision holds. Such oracles exist for an adversary
  whose proof carries a fixed root, so `hFCen` (hence `co`) is unsatisfiable pointwise on them.
  Options: (a) widen the guard to `XcZ3 := FreshHit` with names from EVERY earlier entry (`digsP'` at the whole
  log's bound `qa + bV`) `∨ ¬ NoCollL`; bound `N(3N+1)/2^256`, `N = qa + bV` (tiny change of the expression; twins of
  `XcZ2`, `xcZ2_prob_le`, `J7CenOpZ2.bound`; `ksSUV9`'s `co` type changes); (b) recommended: keep `XcZ2` and cut the
  reader at the first absorb of `r` UNDER THE LABEL `joint-classifier-outer-anchor` (a labelled twin of `oRd`/`tsLC`
  and of `tsFrozenG_oRd`); the verifier absorbs that label only in the child header, after the bind; a prover query
  absorbing `r` before the last squeeze is first asked is `PredWR'`. (b) changes ruling "tsL := SBXn.tsLC"; no constant
  change.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merge | `claude/seal-j7` @ `d34a15bce` | no conflict | |
| `d6b710438` | `JRunSoundClosure/SBLc.lean` | sj7b-g67 PASSED (2,253 source modules; AXIOMS OK 2,169 / 64,585; NONVACUITY OK 1,436; also built root `14ba32bc8` (SBBp, SBCc)) | `a240c4ea0b7812c1d1fcada097c3b9be7ba0bdd68545d584c195d2ecacaacbf7` |
| `52ac32ad9` | root import of SBLc | builds in sj7b-g68 | |
| `c18fe5287` | `JRunSoundClosure/SBTb.lean` | sj7b-g68 PASSED (2,254 source modules; AXIOMS OK 2,170 / 64,589; NONVACUITY OK 1,437; also built root `52ac32ad9` (SBLc)) | `e55b088117a96be9f5cb5074535aee5eb2fe94059ae1db9a795cbb18a5371010` |
| `6bc84a9df` | root import of SBTb | builds in the next gate (sj7b-g69) | |

## Plan for the next session (the provider, continued)

0. Read the coordinator's ruling on FINDING J7b-hR1 (options (a) widened guard, (b) labelled cut reader).
1. Under (b): a labelled twin of `oRd` / `SBXn.tsLC` cutting at the first `absK "joint-classifier-outer-anchor" r`
   (check every label `P2S` and `bindSitesOps` absorb), its `TsFrozenG` (twin of `SBLwG.tsFrozenG_oRd` / `SBWs.hts_S`);
   under (a): `XcZ3` with its bound and the `J7CenOpZ2` bound twin.
2. The reader fact `hR` of `SBLc.lcfC` outside the guard: the bind chain as a `chainSeg` of the outer forest from
   `outer.state` (`opsToIts key (bindSitesOps wc root)` then `54` squeezes; last digest `trial.state`), its queries in
   `RbC2`'s log, the cut contains them (`PredWR'` / `NoCollL` otherwise), then `SBTb.tbfoaG` and `SBLr.tsRdS_eq` at
   `hdrC[1]` (the anchor absorb).
3. `LaterRootQueriesS` (`Vx`, readers `rW .. rMf`, the column queries), `hFCen`, "J7b CO AT S".
4. Item 5 per ruling J7-s56: block instance and `hcLaterF` with the PREFIX premise (twin of `SBLwP.hcLater_jBSP`).

## Session 33 (2026-12-14)

Merged `claude/seal-j7` @ `712b73da0` (BatBhT sj7-g113, J7 record s56); no conflict; no existing Lean file changed.
Ruling (b) on FINDING J7b-hR1 received (keep `XcZ2` and the constant; labelled reader; inclusion lemma).

### Item 1 done: the labelled reader twins and the inclusion lemma (`SBLb`)

* `absAtL`, **`cutRdL`**, **`oRdL`** (twins of `LaterFamJ.cutRdD` / `oRd`: the cut is at `absK l`, `l` the header
  absorb's own keyed label; at S `keyBytes (some kJ) ++ "joint-classifier-outer-anchor"`, `SBAr.hdrC_anchor`);
  frozen: `cutRdL_of_mem`, `oRdL_abs`, `xRFrozen_oRdL`, **`tsFrozenG_oRdL`** (twin of `SBLwG.tsFrozenG_oRd`);
* **`tsRdSL`**, **`tsLCL`** (twins of `SBLr.tsRdS`, `SBXn.tsLC`), `tsRdSL_eq`, **`tsFrozenG_censusL`** (`hts` for the
  labelled census terms at `childXH a₁`, every forest);
* **`predWR'_of_absPre`** (the ruling's inclusion lemma): a prover entry (position `< qa`) absorbing `G q` under the
  label, `q` logged, not the entry, first asked after it, is a fresh hit of `PredWR' qa rt`;
* `first_before`, **`segQs_take`** (outside `PredWR'` a chain segment whose last query was asked before `j ≤ qa`, each
  query naming its predecessor, was asked before `j`), **`cut_holds`** (the cut holds a region with no absorb of `r`).

### Item 1 done: `hR` outside `XcZ2` (`SBAr`)

* `keyBytes_app_inj`, `absK_key` (the joint key's label is asked under the joint key), `msg_take32`, `name_link`,
  `absK_link_none`, `opsToIts_std`, `sqRangeIts_std`, `bindSitesOps_lbl` (no bind absorb uses the anchor label),
  `chainLogSeg_mem`, `chainSeg_snd_acc`, `hdrC_anchor`;
* **`tsRdSL_bind`** / **`hR_C`**: on `A.bind (RbC2 .. kJ shield3bOutJointGeo)` with `(P2 (A.run G)).run G = some x`, the
  joint bind accepted (`bindJoint (liftH G) kJ shield3bOutJointGeo 54 x.1 x.2.1 x.2.2.1 = some (trial, child, ws)`),
  outside `XcZ2 .. A qa rt G`: for the outer key, `tsLCL (A.bind (RbC2 ..)) C s 1 (log ++ R) (hdrC G kJ key x.2.1
  trial, 0) = ts` whenever `claimBatch s.rowVars s.width true [(0, wc ..)] ws = some (tgt, ts)` (exactly `SBLc.lcfC`'s
  `hR` at `tsOf := tsLCL ..`). Premises: `384 ≤ L`, the census encoder's link/start (`rfl` at
  `FirstJointJCov.forestJ1 kJ hLJ`), `A.Bounded qa`, `hPreK` (at S `SBCoT.hPreK2S` via `SBRb2.preOf_log`), `heval :
  projectWide c = some x.2.2.1` (at S `RunTrace.heval` with `SBCoT.hPreM2S`). Proof: the cut lands in the prover's
  log (then the bind's last squeeze is first asked after the absorb: `PredWR'`; or the whole bind chain was asked
  before it: `segQs_take`), never in the replay's (other keys) or the bind's own queries (other labels), else after
  the bind chain (`cut_holds`); `bindJointOC_chain`'s trace-back on the cut (answers; `NoCollL` of a prefix).

No finding; no premise carries a conclusion; constant unchanged.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merge | `claude/seal-j7` @ `712b73da0` | no conflict | |
| `1a3e52bc1` | `JRunSoundClosure/SBLb.lean`, `JRunSoundClosure/SBAr.lean` | sj7b-g69 PASSED (2,257 source modules; AXIOMS OK 2,173 / 64,635; NONVACUITY OK 1,440; also built root `6bc84a9df` (SBTb)) | `a949e21b21a5fcea708508b8b8d1dcf7718499bfccdc9e6276cacab8d9de509a` |
| `3d32b99dc` | root import of SBLb, SBAr | builds in the next gate (sj7b-g70) | |

## Plan for the next session (co at S, continued)

1. **`LaterRootQueriesS`** (`CenLatJSJ`): readers `rW r3f rBf rMf` off `Adv.run G` (the joint wire's tail inside the
   last frame, twin of `SBVl.rawTower`), equal to `w2Root`, `tail.second/third.nextRoot`, `tail.base.maskRoot`; the
   column queries `encS .. openQs` of `tail.second/third.cols`, `tail.base.cols` (data and mask) in `OC.queries G
   (Adv.bind V)` (the recording verification's log: `SBFa` records, `SBRb2.RbC2_log`; `SBVl.VL_q2/q3/qd/qm`).
2. **`hFCen`** = `lcfC` (with `hR := SBAr.hR_C` at `tsOf := SBLb.tsLCL (A.bind RbC2) (forestJ1 kJ hLJ) sJ 1`, `hts :=
   SBLb.tsFrozenG_censusL`) + `LaterRootQueriesS`, outside `XcZ2`; at S `heval` from `RunTrace.heval`, `hPreK` from
   `SBCoT.hPreK2S` + `SBRb2.preOf_log`, `hbind` with `ZK60.J.sites = 54`.
3. co at S for every A; post "J7b CO AT S" (remaining parameters: public premises and `A.Bounded qa`, `1 ≤ qa < 2^100`).

## Session 34 (2026-12-14)

Merged `claude/seal-j7` @ `ce576a6d2` (BatGT, BatHcO sj7-g115; the block later reader from `sol/seal-pos` ssp-g8;
the prefix twins BatPf* sj7-g114); no conflict; no existing Lean file changed. `claude/seal-red` @ `ab46baa6b` was
already in.

### Item 1 done: `LaterRootQueriesS` for the joint tower (`SBRq`, gate sj7b-g70)

* the attachment's bytes: `rdU32_sfx`, `rdRestore_sfx`, `jOutRetainedRead_sfx`, `jDecOpens_sfx` (every frame
  reader returns a suffix), **`jAtt js st b`** (the `js` bytes before the last `st`), **`endpoint_jAtt`**,
  `jointOut_jAtt`, **`proof_jAtt`**: the rule-`lrV2` OUT-C attachment IS the 648,400 bytes before the 32-byte
  trailer, at any geometry, expansion and oracle (no `outcLay` evaluation);
* readers with no oracle and no statement: **`jdF`**, `tlF`, **`rWF`**, `r3fF`, `rBfF`, `rMfF`, **`VxF`** (`SBVl.VL`
  at the decoded tail); **`jdF_of_trace`**;
* the decoded tail's shape: `rdMany_all`, `rdBody_path`, `rdOpened_path`, `rdBaseCol_path`, `rdLater_shape`,
  `rdBase_shape`, `TailShape`, `rdTail_shape`, **`decodeJoint_shape`** (exactly `checks` columns per rung, every path
  at the rung's depth);
* **`rootsC`** (`LaterRootQueriesS` at every prover whenever `jdF` of its frames is `(fr, tail)`), **`hCmV_F`**
  (`(advF A).bind VxF` asks at most `qa + nVL s2J s3J sBJ`), `nVL_J_le` (`≤ 2^20`), **`hTV_F`**.

### Item 2 done: `hFCen` outside `XcZ2` (`SBHq`, gate sj7b-g71)

* `sites_54`; **`hFCenG`**: `J7CenOpZ2.hFCen`'s body at the census window's reader parameters (first-rung reader
  `jfJC`, statement reader `childXH 8`, census rule `WfC`, `SBZo` offsets, labelled terms `tsLCL (A.bind RbC2 ..)
  (forestJ1 kJ hLJ) sJ 1` of the window's own log, `SBRq` readers): `first`/`chain` from `SBLc.lcfC` (`hR` from
  `SBAr.hR_C`, bind rewritten to `54`), `roots` from `SBRq.rootsC` at `jdF_of_trace`. Premises public: the instance
  pins, the replay's keys and its output on a trace, the window's heads, `A.Bounded qa`.

### Item 3 done: `co` at S for every adversary (`SBCq` sj7b-g72, `SBCqS` sj7b-g73)

* `SBCq`: `WcJ`, `JcG` (first-rung reader at `e := 0`, `B := 0`, `wT := 1`, zero bind data: any choice is sound,
  the bound `J7CenOpZ2.bound` does not read them), `RbG`, `tsG`, **`WdG`** (`SBWz.wCenZ` at the census reader
  parameters), **`coG`**: `J7CenOpZ2` at `auLeaf lo.oc`, `attachmentCfg kJ nL`, generic in the replay's facts
  (`hPre`, `hPre_no_trace`, `hPreM`, `hPreW` at `rt`, `hPreK`, `hPreT`, `hP2`, `hRbB`), the pins, `hau`, `ac`, the
  verifier budget `bJ` (`8 + bJ ≤ lJS`), `|K'| = p²` (`hcapJ`), `A.Bounded qa`. Window fields from `SBWs`/`SBWz`
  (`hchsCen` by the singleton listing), `rep := SBPe.repC` with `hposE_C`/`hrep_C`/`hlr_C`, `hBCen` by
  `SBWb.hBCen_C` + `wCenZ_bndL`, `hts := SBLb.tsFrozenG_censusL` at `a₁ := 8`, `pA := 1`, later verifier/readers
  `SBRq`, `TV := qa + nVL`, `hFCen := SBHq.hFCenG` (forest log and window given explicitly: an inferred `Rf`
  hit a whnf timeout at 3.2M heartbeats).
* `SBCqS`: **`hP2S`** (S's `P2S` on a trace, `SBPq.kcS2_hPreM`), **`coS`** (`coG` at S's actual objects:
  `cfg.pubAt`, `cfg.baseEntry`, `cfg.hw`, `icsDS`, `tgS cfg`, `kJS cfg`, `21`, `lrV2OC`, `auContract_S`,
  `auK_leaf`/`keySepJS`, `jVerT_bounded`, `P2S`, `aProj s0 A`; providers `SBCoT`, `SBNtW`, `RootFS.rtRootS`),
  **`cenSU_coS`** (`SBCzS.cenSU_Z2` at `coS`), **`cenSU_coS_kc`** (the same slot at `PreOCS Lq cfg (kcS ..)`:
  exactly `SWCenZ.cenSU_leZ`'s conclusion at the final chain's `kc`).
* Remaining parameters of `coS`: `2^20 ≤ Lq < 2^64`, `cfg.domain = jRunDomainBytes`, `JHdrPinS cfg.hw`,
  `|K'| = p²`, `A.Bounded qa`; `cenSU_coS_kc` adds `U² = 7`, `1 ≤ q < 2^100`. Public premises and the budget only.

### Item 4: the plug (FINDING J7b-co1, for the reduction lane)

`RedG9.ksSUV9`'s `co` slot has type `SBCz.J7CenOpZ .. (PreOCS Lq cfg kc) (aProj s0 A) qa` (through `SWDry2.dry2_badSUV`
→ `SWCenZ.cenSU_leZ`), the census data FINDING J7b-hd1 showed unsatisfiable; it cannot be instantiated by `coS`
(`J7CenOpZ2`). The chain reads `co` only through `cenSU_leZ`, whose conclusion is `cenSU_coS_kc`'s. Option (a): the
reduction lane twins `dry2_badSUV` (and `SWRepB`/`SWFnA`/`RedG6`/`RedG9` above it) with the census term argument
`hCen` in place of `co`, supplied at the pinned `kc := KcS.kcS ..` by `SBCqS.cenSU_coS_kc` (no new bound, constant
unchanged). Not done here: those files are the reduction lane's.

No premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merge | `claude/seal-j7` @ `ce576a6d2` | no conflict | |
| `d9e1faa44` | `JRunSoundClosure/SBRq.lean` | sj7b-g70 PASSED (2,275 source modules; AXIOMS OK 2,191 / 64,837; NONVACUITY OK 1,458; also built root `3d32b99dc` (SBLb, SBAr)) | `372f19d7dcef2f2fe2c5dc8a981bcf47dcfe708bb79c46aa0766fcb1e15590ed` |
| `283c02ec2` | root import of SBRq | built in sj7b-g71 | |
| `49e226ad6` | `JRunSoundClosure/SBHq.lean` | sj7b-g71 PASSED (2,276; AXIOMS OK 2,192 / 64,841; NONVACUITY OK 1,459) | `8de9e5a02f6f01836d58c2bc29eeefdc1ed6338449d5c3bfd7f838f56a104ee0` |
| `1a3436c74` | root import of SBHq | built in sj7b-g72 | |
| `bce339ce6` | `JRunSoundClosure/SBCq.lean` | sj7b-g72 PASSED (2,277; AXIOMS OK 2,193 / 64,849; NONVACUITY OK 1,460) | `8d134f86de9292050e0f654beda7fc60b3a4cb836ec3cfdb2a8d669664483874` |
| `f03499820` | root import of SBCq | built in sj7b-g73 | |
| `b70beb72f` | `JRunSoundClosure/SBCqS.lean` | sj7b-g73 PASSED (2,278; AXIOMS OK 2,194 / 64,855; NONVACUITY OK 1,461) | `55e1b05472045f4c1248ccb964b13a1253aab8ff4315f21c8092bec53a162adc` |
| `49dfbbbbe` | root import of SBCqS | builds in the next gate (sj7b-g74) | |

## Plan for the next session

0. Read the coordinator's ruling on FINDING J7b-co1 (the `co` slot of `ksSUV9` is the unsatisfiable `SBCz.J7CenOpZ`;
   option (a): the reduction lane twins the chain with the census term `hCen := SBCqS.cenSU_coS_kc`).
1. If assigned to J7b: new `SB*` twins of `SWDry2.dry2_badSUV` .. `RedG9.ks9` with `hCen` in place of `co` (or a
   single file instantiating the reduction lane's twin), gate, post.
2. Next gate (sj7b-g74) builds root `49dfbbbbe` (SBCqS).
3. The five window fields at `ApSE2` stay with Sol's block provider (ruling J7-s56); `SBRq.rootsC` / `jdF` are
   generic in the frames reader and may serve the block's `.later` window only with the block's own reader
   (`SBVl.rawTower`).

## Session 35 (2026-12-15)

Reassigned the BLOCK side of the later-window work (from the position lane). Merged `claude/seal-red` @ `fbce6beb9`,
`claude/seal-j7` @ `8101e6d29`, `sol/seal-pos` @ `2f37f135f` (`SolLatCoverG.hcLater_prefixG`, `SolLatHeadsS`); no
conflict; no existing Lean file changed.

### Item 2 done: `csL`, `skL`, `hskL`, `hpotL`, `hTl` at S (`SBKw`, `SBKs`, gate sj7b-g74)

* `SBKw` (generic): **`csB`** (`SBXj.ljCsFLG` at `laterV2`'s shapes, radii `ljRad`, `B = A = N`, entry `a2 = 1203`),
  **`csB_rbr`** (members round-by-round sound, `TwOkJ.ljCodeV`), **`csB_sk`** (one skeleton for every first-rung
  reader, rung, claim terms, prover, cut readers and log: `head_sk_of`/`bat_sk_of` with `ljRung_a/RH/err` at an
  abstract statement reader; a closing `rfl` at the concrete `w2XG` readers timed out at whnf), **`csB_pots`** /
  **`csB_pot`** (potential `9·(2^18+1) + 9·(2^15+1) + 2·(2^16+1)` units `= budB .later`; `r2E_le` from
  `ljCapL_blk_le`, `r3E_le`, `bE_le` at the W3 / BASE caps, `foldV_c`), **`hTl_G`** (`BatGTL.wLS` WinOK at `capB
  .later · uJ` / `itemCap`: `SBXj.winOK_ljLG`, `laterHeads_shape`, `HpfxTJ.rungHdG_bnd`, `ForestJT.stT_tower`).
* `SBKs` (S): **`bAS A k`** (`(b4SSw .. (aProj s0 A) .. k).A` at `d0F b0`), offsets **`b2aB` … `aPB`** (`SBZo`
  closed forms from 1203) and **`ordB`**, **`csLS`** / **`skLS`** (the salted cut readers `xLatS`/`xLatUS`/`xPair0S`
  at S's tags, BASE labels under the block key, zero defaults; generic in `xF`, `J0`, `a₃F`, `labF`, `nttLog`, `s`,
  `mw`, `tsL`), **`hskL_S`**, **`hpotL_S`**, **`hTl_S`** in `BatOVF.ksJ7W`'s binder form; `hTl_S`'s one input `hts`
  (`TsFrozenG` at `a₁ ≤ 1202`; labelled reader: `SBLb.tsFrozenG_oRdL`).

### Item 3 (part): `hcLaterF` at the final family (`SBKl`, gate sj7b-g75)

* **`BlkFactsS k`**: `hcLater_prefixG`'s `hF` at S's objects (block prover `b4SSw`, window run `runP (aProj s0 A)
  vOCSE2`, the bounded final family at `gTL csLS skLS`, the run guards `¬ FreshHitQ ∧ NoCollL`, the prefix log).
* **`hcLaterF_S`**: `hcLaterF` in `hcFirst_O`'s exact form at `.later` (conclusion at `SWDry.XwFin`'s `.later`
  member) with every premise but `hF` discharged: `BatPfx.b4SSw_pfxF`, `SBLs.b4SSw_hW2` at `e2S = ljRad w2V`, the
  shape facts at NTT size 21, BASE labels, `hwin` from `BatGTL.hwL_F` through the bound (free at `.later`), the side
  event via `SBLs.b4SSw_hbiA` (`bAS = BatPin.AfS`). Remaining: `J0`'s public shape, `nttLog k = 21`, `hF`.

### FINDING J7b-blk1 (route, not protocol): the four block fields' providers use log EQUALITY

`SBFm.hcM_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS`, `SBFl.hcLk_SS` each take `hlog : ((b k).A.runLog G).2 =
(Ap.runLog G).2`; at the final instance `Ap = ApSE2` adds the replays' queries, so `hlog` is false on every oracle
(as J7-s56 for `hcFirst`/`hcLater`). Option (a), as ruled for J7-s56: prefix twins (`hpfx` from
`BatPfx.b4SSw_pfx`), each needing its event (`EvMJFG`, the score/define/lookup events) to read the block prover's log
stably under extension (first-occurrence extractors, entries already in the prefix). No constant change.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| merges | `claude/seal-red` @ `fbce6beb9`, `claude/seal-j7` @ `8101e6d29`, `sol/seal-pos` @ `2f37f135f` | no conflict | |
| `ca4dbeb64` | `JRunSoundClosure/SBKw.lean`, `SBKs.lean` | sj7b-g74 PASSED (2,299 source modules; AXIOMS OK 2,215 / 65,091; NONVACUITY OK 1,482; also built root `49dfbbbbe` (SBCqS)) | `5aa1654a1e2bf493e9b00b1dd2595b109b8104f5c83890dd0cc0f0c2bfcfc6d3` |
| `9f178e6f5` | root import of SBKw, SBKs | built in sj7b-g75 | |
| `3b4edc744` | `JRunSoundClosure/SBKl.lean` | sj7b-g75 PASSED (2,300; AXIOMS OK 2,216 / 65,095; NONVACUITY OK 1,483) | `1c43612d467dd8de0b292dbec723d16f3c429f8ebf7e6f4fbc942f4c97273ae7` |
| `8be498c9d` | root import of SBKl | builds in the next gate (sj7b-g76) | |

## Plan for the next session (block later, continued)

1. **Fix the block reader parameters** of `SBKs.csLS` with the facts provider: the block first rung `J0 A k` (the
   rung at the block prover, `BatHcO`'s `jIk k` / `jfJLG`), its statement reader `xF k` (header length `a₁ = 9`,
   `SBXn.childXH 9`), `a₃F`, `labF`, `s`, `mw`, `nttLog := 21`, and the labelled block claim terms `tsL` (a twin of
   the draft `SolLatReaderJ.blockTs`: outer cut under the tower parent's label `b6b-native-rung-parent`, inner cut
   under `b6b-outer-state`; frozen by `SBLb.tsFrozenG_oRdL`, giving `hTl_S`'s `hts`).
2. **The block facts provider `hF`** (`SBKl.BlkFactsS`): `LaterFirstVals` (twin of `SBFv.lfv_fjR` at the block
   rung), `LaterChainFactsG` (twins of `SBCc`/`SBBp`/`SBLc.lcfC` at the block chain: offsets `SBKs.b2aB` … `aPB`,
   `hrd`, `hcx`, `hgd`), `hR` (twin of `SBAr.hR_C`: the labelled cut lands after the block bind chain outside the
   run guards), `LaterRootQueriesS` (twin of `SBRq.rootsC` with `SBVl.rWB` … `VB`).
3. **FINDING J7b-blk1**: prefix twins of `hcM_SS`, `hcSc_SS`, `hcRel_SS`, `hcLk_SS` at `ApSE2` / `gBJS` (each event
   stable under log extension), after the coordinator's ruling.
4. Post "BLOCK LATER READY" once 1-3 close.

## Session 36 (2026-12-15)

Nothing new to merge: `claude/seal-red` @ `fbce6beb9`, `claude/seal-j7` @ `8101e6d29`, `claude/seal-j7c` @ `6e07a1cd1`
and the main line were already in. Ruling on FINDING J7b-blk1: option (a) accepted, with the stability condition
(each of the four events stable when the replay suffix extends the log, or the same bound at the longer log).

### Item 1 done: the block reader parameters (`SBRdB`, `SBKr`, gate sj7b-g76)

* `SBRdB` (the position lane's checked draft, re-checked): **`blockTs`**, the labelled two-cut block claim reader
  (outer cut under the tower header's own label `b6b-native-rung-parent`, trace plan and anchor, inner cut under
  `keyBytes (some kO) ++ "b6b-outer-state"`, trace the run, `J.childX`, `LaterHrd.tsOfJ`); `parentRead_of_chains`;
  **`blockTs_frozen`** (`TsFrozenG` at `childXH 9`).
* `SBKr`: **`jfJB`** (`jfJC` at the block labels `FirstJ.jfLab`, generic statement type), **`J0B`** (block first
  geometry `BatTwF.G0S`, `a₁ = 9`, `a₂ = 10`, `wT = 156`, radius `524150`, `B = 2^21`, rule `SBKw.WfL`, key `some
  P₀.blockKey`, zero bind data), **`xFB`** (`childXH 9`), **`a₃FB`** (`BatHdS.a₃S`), **`labFB`** (`jfBatLab`),
  **`nttB`** (`21`), **`sB`**, **`mwB`**, **`tsLB A k`** (`blockTs` at `BatTwF.JkS .. k`, S's forest and `toTFK`,
  the block prover `SBKs.bAS`, fuel `40989`, `(b4SSw ..).jp.P`, `G0S.k`, `G0S.a.width`, `az = true`), **`csLB`**,
  **`skLB`**; **`hTl_B`** (`hTl` with NO input), **`hcLaterF_B`** (`hcLaterF` at the final family, one input
  `hF : ∀ k, SBKl.BlkFactsS ..` at these parameters).
* Why `J0B` is not `JkS`: `LaterChainFactsG.ha2F` needs `J.a₂ ≤ pre.length + 4 = 1203` in the tower chain, while
  `JkS`'s `a₂ = aMS k + 290` is a position in the block's OUTER chain (the bind window); and the later state's
  statement type must be the header (`childXH 9`), as the census's. `JkS` is used where it belongs: inside `tsLB`,
  whose `childX` reads the bind's statement and draws off the outer run chain.

### Item 3 (part): `M`'s prefix twin with the stability proof (`SBMpP`, gate sj7b-g77)

* `M`'s event reads the log ONLY through `SBMj.colsMG`, the log cut at the first absorb of `M`'s root (entry
  `hdrLen + 6` of the statement `chJ.take aM`), in `GMJG` and in `maskCSubX` (whose state reads `xOf (τ.take aM)`).
* **`subSt_toCSub_congr`**, **`dmJG_ext`** (`SWIoP.cutO_ext`), **`evMJFG_ext`**: THE STABILITY — `EvMJFG` moves from
  the block prover to a computation with the same run whose log EXTENDS its log, given `hMr` (the cut root absorbed
  in the prefix). The window's bound (`maskEps`, the skeleton) reads no log: the bound is the same.
* **`cbM_coverGP`**, **`cbM_coverSP`**, **`hcM_SSP`** (`hcM_SS` with `hlog : ∀ k G, ∃ V, Ap log = bi.A log ++ V`,
  from `BatPfx.b4SSw_pfx`, and `hMr` on the event).
* `SBMpR` (gate sj7b-g78): **`absM_acc`** (on an accepted run `M`'s cut root IS the core's mask root,
  `run_accJG` + `rootsAtJ_trace`), **`hMr_of`** (`hMr` from `SWIoP.RtAbs`; at S `SWRtS.hRt_S` on every accepted run).

No finding; no premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b12023265` | `JRunSoundClosure/SBRdB.lean`, `SBKr.lean` | sj7b-g76 PASSED (2,302 source modules; AXIOMS OK 2,218 / 65,130; NONVACUITY OK 1,485; also built root `8be498c9d` (SBKl)) | `84aba4d9ac7a78fa4ab845e4bd46e2eb771601b9fb00a13e5de4699062cc5770` |
| `c7bdd4b73` | root import of SBRdB, SBKr | built in sj7b-g77 | |
| `06147bc9c` | `JRunSoundClosure/SBMpP.lean` | sj7b-g77 PASSED (2,303; AXIOMS OK 2,219 / 65,138; NONVACUITY OK 1,486) | `9bfd85c741af6ceb7e7189e18f33c0ecd90eac7fe01e16af189fc797c469e24b` |
| `e2b641642` | root import of SBMpP | built in sj7b-g78 | |
| `8330c351c` | `JRunSoundClosure/SBMpR.lean` | sj7b-g78 PASSED (2,304; AXIOMS OK 2,220 / 65,142; NONVACUITY OK 1,487; also built root `e2b641642` (SBMpP)) | `4519d0cf98ca0a20d2fc65cf1cd58bc2ef36295b717cfb3d4f1f95e883230df0` |
| `66b913d06` | root import of SBMpR | builds in the next gate (sj7b-g79) | |

## Plan for the next session (block later, continued)

1. **`hMr` at S and `hcMF` at the final family**: from the field's `evMG` (its `∃ bga rs acc, JAccWG ..`) by
   `SBMpR.hMr_of` with `hcs := SBDc.hdecS_bi`, `hsq := SBHs2.hsqS_bi`, `hRt := SWRtS.hRt_S` at `A := (b4SSw .. k).A`
   (`hA` / `hlogA` from `SBLs.b4SSw_run` / `b4SSw_log`; `RunAcc` is the final field's premise); then `hcM_SSP` at
   the final window prover `ApSE2` with `hrun := SWIoE.hrun_SE2`, `hlog := SWIoE.hlog_SE2` (exactly `hcM_SSP`'s
   `∃ V` form), as `SWIoE.hcIO_SE2F` does for IO.
2. **The other three prefix twins** (same stability argument): `EvScF`, `EvDefF`, `EvLkF` read the log only through
   `cutsOf` (the cuts at the core's three roots, `SWIoP.cuts3_ext` given `RtAbs` = `hRt_S`) and, for `Sc`, `cut4` /
   `jr4` at J's root (`hJr_S`). `SWIoP.evDefF_ext` exists; add `evScF_ext`, `evLkF_ext` (twins of
   `CBKind.cbScF_mv` / `cbLkF_mv`), then `hcSc_SSP` (`SBIc`), `hcRel_SSP`, `hcLk_SSP` (`SBFl`).
3. **Item 2, the provider `hF` (`SBKl.BlkFactsS` at `SBKr`'s parameters)**:
   (a) `LaterRootQueriesS` at the block: `SBVl.rB_of_decode` from `PinB`'s `w2HandOf` (`decodeTower laterV2` at
       `firstDecodeR lrV2`, `fHS`'s `decode` / `w2Root`), the queries by `SBVl.VL_q2/q3/qd/qm` from the decoded
       tail's shape (a twin of `SBRq.decodeJoint_shape` for `decodeTower`'s tail);
   (b) `LaterFirstVals` at the block (`SBFv.lfv_of_bat` from `firstBlockReplayR`, the reader fact at `tsLB` by
       `SBRdB.parentRead_of_chains` and `LaterHrd.tsOfJ_eq`);
   (c) `LaterChainFactsG` at the block chain (the pass's recorded tower of block `k`, `SBTc.forest_trace(_split)`,
       offsets `SBKs.b2aB` … `aPB`, `hrd` by a twin of `SBHrC.fL_readAll_JC` at `jfJB`, `hcx` by `childXH_some 9`,
       `hgd`).
4. Post "BLOCK LATER READY" once 1-3 close.

## Session 37 (2026-12-15)

Nothing new to merge (`origin/perf/zk-batch-optimizations`, `claude/seal-red`, `claude/seal-j7`, `claude/seal-j7c`
already in).

### FINDING J7b-m1 (posted 04:16Z): `M`'s side event has no slot in the final side family

`SBFm.hcM_SS` / `SBMpP.hcM_SSP` conclude `evWin .. (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G` and need `hXw : EvXJS ⊆
Xw (.inr (k, .m))` (`SBMs.EvXJS`, the salted extraction failure at `M`'s root; bound `SBMs.extract_fail_jmS`, positive).
At the final instance `Xw := SWDry.XwFin = SWXw.XwS ..`, whose `(k, .m)` member is `False` (`SWSide.xbJ`'s catch-all),
and the field's run guards do not exclude `EvXJS` (`guessTgtJ` names link-decoded and absorbed digests, not Merkle
kids; `NoCollL` covers only the collision half). So `hcMF` in `RedK10.ks10`'s form cannot come from `M`'s cover.
Options posted: (a) an `M` slot in the side family with `blocks · extract_fail_jmS` added to `hSide`; (b) Merkle kids
in the run guard's targets; (c) charge `EvXJS` in `M`'s window cap. `Sc`, `Rel`, `Lk` have no side event. Awaiting the
coordinator's ruling.

### Item 1 done up to the finding: `hMr` at S, `hcM` at the final window prover (`SBMfS`, gate sj7b-g79)

* **`hMr_jc`** (generic, `SBMpR.hMr_of` at `jcPrH`; `chJ_jcPrH`, `aM_jcPrH` by `rfl`), **`hMr_S`** (at any S block
  instance on every accepted run: `SWRtS.hRt_S`, `SBDc.hdecS_bi`, `SBHs2.hsqS_bi`, `prS_hPm`, the `SBPar` shapes);
* **`hcM_SE`**: the `hcM` field at `b4SSw` at a window prover whose log extends the block provers' (`∃ V` prefix),
  `hMr` discharged, so it takes `RunAcc`; **`hrunM_SE2`**, **`hlogM_SE2`** (at `ApSE2`, generic in the block instance
  parameters), **`hcM_SE2F`** (at `ApSE2`). Remaining: `hw` (J7), `hok` at `hdrLenS k + 8`, `hXw` (FINDING J7b-m1).

### Item 2 done: the `Sc`, `Rel`, `Lk` prefix twins with stability (`SBRkP` sj7b-g79; `SBFsP`, `SBFfS` sj7b-g80)

* `SBRkP`: **`cutsOf_ext`**, **`cut4_ext`**, **`jr4_ext`**, **`evLkF_ext`**, **`evScF_ext`** (THE STABILITY: the events read
  the log only through cuts at roots the prefix absorbs, and `Sc`'s fourth cut at J's root from the header), and
  **`cbRel_coverGP`** (via `SWIoP.evDefF_ext`), **`cbLk_coverGP`**, **`cbSc_cover4GP`**;
* `SBFsP`: **`cbRel_coverSP`**, **`cbLk_coverSP`**, **`cbSc_coverSP`** (the S covers verbatim, generated from the
  originals' text with the final step through the GP twins);
* `SBFfS`: **`hcRel_SE`**, **`hcLk_SE`**, **`hcSc_SE`** (the fields with the `∃ V` prefix `hlog`, `hhf`, `RunAcc`;
  `hRt_S` / `hJr_S` discharged). At `ApSE2`: `hrun` by `SBMfS.hrunM_SE2` (`bS` is an abbrev of `b4SSw`) or
  `SWIoE.hrun_SE2` (`bSS`), `hlog` by `hlogM_SE2` / `SWIoE.hlog_SE2`.

FINDING J7b-blk1 is closed for `Sc`, `Rel`, `Lk` (no bound changes). Their remaining final inputs are J7's window data
(`hw`, `hok` at the final family).

### Item 3 (part a): `LaterRootQueriesS` at a block (`SBRqB`, see the table)

* **`decodeTower_shape`**, **`rootsB`** (at any block prover whose bytes `decodeTower` accepts), **`w2HandOf_dec`**,
  **`rootsP`** (from `SBLwP.PinB`, with `hfirst`, `hw2`, `hlat`; at S `SBVl.firstDecodeR_w2`, `rfl`, `rfl`).

No premise carries a conclusion; the constant does not move. FINDING J7b-m1 is open (ruling needed).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `9602b8ea9` | `JRunSoundClosure/SBMfS.lean`, `SBRkP.lean` | sj7b-g79 PASSED (2,306 source modules; AXIOMS OK 2,222 / 65,162; NONVACUITY OK 1,489; also built root `66b913d06` (SBMpR)) | `687f0f899d703a57dee34b380e5a055695eb32829e7f11a274117113f8f29340` |
| `0de5fff11` | root import of SBMfS, SBRkP | built in sj7b-g80 | |
| `eb7503e38` | `JRunSoundClosure/SBFsP.lean`, `SBFfS.lean` | sj7b-g80 PASSED (2,308; AXIOMS OK 2,224 / 65,172; NONVACUITY OK 1,491) | `6592a2aadb3f19aae4ce7de166f276f013d6654c8c093da7d3b1ca1581c8a4f4` |
| `9fbe41e3d` | root import of SBFsP, SBFfS | built in sj7b-g81 | |
| `bf62616a7` | `JRunSoundClosure/SBRqB.lean` | sj7b-g81 PASSED (2,309; AXIOMS OK 2,225 / 65,178; NONVACUITY OK 1,492) | `fe78f56715b730c49980577114c2d79537c55e3664f141b5b2e566f4350d317b` |
| `79b8673a2` | root import of SBRqB | builds in the next gate (sj7b-g82) | |

## Plan for the next session (block later, continued)

1. **FINDING J7b-m1**: apply the coordinator's ruling. Under (a): a side-family twin with an `M` slot (`xbJ`'s `.m :=
   EvXJS` at block `k`'s prover `b4SSw (aProj s0 A) k`) and its sum term `blocks · extract_fail_jmS`, coordinated with
   J7c (`XwFin`) and the reduction lane (`hSide`); then `hcMF := SBMfS.hcM_SE2F .. (hXw := fun _ _ h => h)`.
2. **The provider `hF : ∀ k, SBKl.BlkFactsS ..` at `SBKr`'s parameters**:
   (a) roots: `SBRqB.rootsP` at `J := (jcAtH ((BWS k).atG ..) (fHS cfg sJ0) G).jp`, `A := (BWS k).A`, `Gl := laterV2`,
       `hfirst := fun sc aR hR first fp h => SBVl.firstDecodeR_w2 lrV2 (liftH G) _ _ aR hR first fp h`, `hw2`, `hlat`
       by `rfl` (state it generically in the config, then apply: concrete-config hazards);
   (b) `LaterFirstVals` at the block (`SBFv.lfv_of_bat` from `firstBlockReplayR`; the reader fact at `SBKr.tsLB` by
       `SBRdB.parentRead_of_chains`, `LaterHrd.tsOfJ_eq`);
   (c) `LaterChainFactsG` on the pass's recorded tower of block `k` (`SBTc.forest_trace(_split)`, offsets `SBKs.b2aB`
       … `aPB`, `hrd` as a twin of `SBHrC.fL_readAll_JC` at `SBKr.jfJB`, `hcx` by `childXH_some 9`, `hgd`).
3. The final field forms of `hcScF`, `hcRelF`, `hcLkF` at `RedK10.ks10`'s objects need J7's `hw` at the final family
   (`BatWB.hwSc_BJ`, `hwRel_BJ`, `hwLk_BJ` through `isBWinRB_bndW` at `gBF`) and `hok` at each window's start index
   (twins of `RedHk.hokS`): ask J7 or do them here if assigned.
4. Post "BLOCK LATER READY" once 1-3 close.

## Session 38 (2026-12-15)

Nothing new to merge (`origin/perf/zk-batch-optimizations`, `claude/seal-red`, `claude/seal-j7`, `claude/seal-j7c`
already in). Ruling on FINDING J7b-m1: option (a), owner the reduction lane; `hXw` stays `hcMF`'s one named input.

### FINDING J7b-sH1 (posted 04:41Z; ruling (a) 04:43Z): one head start for five run-root kinds

`RedGs.gBF` gets ONE head start `RedHk.sHS` (IO's: `(hdrLenS k − 265·k) + posH + 1`) for all run-root kinds
(`BatMS.gRunSM`). A window's heads are `headsRB .. Zh sH sI eI`, nonempty only under `OKRB`, whose count conjunct says the
first `sH` heads carry exactly `sI` items; `RedHk.hokS` puts that count at `hdrLenS k + 11`. So `M`'s guard (item start
`hdrLenS k + 8`) and `Lk`'s (`hdrLen + 1`) FAIL wherever the guard's antecedents hold (`SBShF.okrb_sI_eq`,
`hokM_sHS_false`, `hokLk_sHS_false`): `hcMF` / `hcLkF` could not come from the covers. Ruling (a): per-kind head starts
`sHM k := (hdrLenS k − 265·k) + 8`, `sHL k := (hdrLenS k − 265·k) + 1`, `sHS` for Sc / Rel / IO; the family twin and its
re-instantiation are the reduction lane's.

### Done

* `SBShF` (sj7b-g82): **`okrb_sI_eq`**, **`okrbS_jo_n`** / **`hokS_n`** (`RedHk`'s guard at any item offset `n ≤ posH + 1`),
  **`sHM`**, **`sHL`**, **`hokM_S`**, **`hokLk_S`** (the guards at the per-kind head starts), the finding's evidence.
* `SBFvB` (sj7b-g82): **`oldColsR_fstB`**, **`lfv_fbR`** (`LaterFirstVals` from an accepted `firstBlockReplayR lr`, reader
  fact `hR` a premise as at the census), **`w2HandOf_rep`** (the hand-off's batch is the first rung's replay).
* `SBMhK` (sj7b-g83): **`hcM_SE2H`** (`SBMfS.hcM_SE2F` at S's window objects, `ZhS` / `sHM` / `eIS`; `hoff`, `hWr`, `hok`
  discharged; inputs `Wd`, `chs`, forest starts, `hw` at `sHM`, `Xw` / `hXw`).
* `SBLkH` (sj7b-g83): **`hcLk_SE2H`** (`SBFfS.hcLk_SE` at `aProj s0 A`, `ApSE2`, `fOutT o0 k`, `ZhS` / `sHL` / `eIS`; `hoff`,
  `hWr`, `hrun`, `hlog`, `hok` discharged; inputs `Wd`, `chs`, forest starts, `sk`, `εmax`, `hw` at `sHL`, `Xw`).
* `SBTsB` (sj7b-g84): **`termT_split`** (an accepting terminal twin's record = the first rung's replay record ++ the later
  chain's record), **`termT_splitP`** (at `auLeaf lo.oc`: the later part is W2's and W3's `lStps` and BASE's `bStps`
  operations at values meeting `replayR`, `verifyBaseR` and `PinR`).

No premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b039b3fa2` | `JRunSoundClosure/SBShF.lean`, `SBFvB.lean` | sj7b-g82 PASSED (2,311 source modules; AXIOMS OK 2,227 / 65,194; NONVACUITY OK 1,494; also built root `79b8673a2` (SBRqB)) | `0bfb9fe5113f661cd90bc45921552e5afa24b6ec464c2ce99ff9b217b29b012e` |
| `9839deaee` | root import of SBShF, SBFvB | built in sj7b-g83 | |
| `2d5175083` | `JRunSoundClosure/SBMhK.lean`, `SBLkH.lean` | sj7b-g83 PASSED (2,313; AXIOMS OK 2,229 / 65,200; NONVACUITY OK 1,496) | `92712950ef41f7dfbd0f8d42575f6b7efb7c8b6bca93b426f435ee9547c7e040` |
| `9fe1a37a8` | root import of SBMhK, SBLkH | built in sj7b-g84 | |
| `9b76eff52` | `JRunSoundClosure/SBTsB.lean` | sj7b-g84 PASSED (2,314; AXIOMS OK 2,230 / 65,204; NONVACUITY OK 1,497; also built root `9fe1a37a8` (SBMhK, SBLkH)) | `694872b41e3880fd3679a0649cc847a88e7395c4842b6d0caafc264b94023625` |
| `a11dcd532` | root import of SBTsB | builds in the next gate (sj7b-g85) | |

## Plan for the next session (block later, continued)

1. **`BlkFactsS` needs `RunAcc`** (route note, my files): the pass's record of block `k` is identified only on a trace
   (`BatPr.recT_SE2 .. (T : TrGS ..)`, `BatGtS.gate_SE2`), and `SBKl.BlkFactsS` has no acceptance premise. Twin in a new
   file: `BlkFactsSR` (`BlkFactsS` with `RunAcc ..` added) and `hcLaterF_SR` (`SBKl.hcLaterF_S`'s proof with `Acc := RunAcc
   ∧ guards`; `hcLater_prefixG`'s `hF` takes `Acc G`), then `hcLaterF_BR` (`SBKr.hcLaterF_B`'s twin).
2. **The `.later` heads = the record's heads**: on a trace, `hgate` (`BatGtS.gate_SE2`), `hrec0` (`BatPr.recT_SE2`), the
   gated heads `laterHeads` (`RungGJ.rungHdG` at `sHd = 584`, entry `a2 − 1 = 1202`) are `nHeads (some kO) 0` of the record
   (`BatFstJ.towHd_rungHdG`'s twin at the later reader's parameters, as `BatRecR.towHd_termR` does for `.first`).
3. **The record**: `SBTsB.termT_splitP` (later part, at `auLeaf lrV2OC.oc`, `hau` from `SBPe.auK_leaf`) and J7's
   `BatRecR.frT_recR` / `BatTwR` (first part = `towStps` at `cxJ`, `BatTwW.hacc_S`), with `b2` the hand-off's batch
   (`SBFvB.w2HandOf_rep`, `fHS`'s replay = `firstBlockReplayR lrV2`), the later values pinned to `BlkFactsS`'s by
   `SBBp.pinR_uniq` and determinism of `replayR`.
4. **`LaterChainFactsG`**: `hτC` / `hτR` by `SBTc.forest_trace_split` at the tower root (`ForestJT.stT_tower`), `pre` the
   `towStps` trace (`1199` items, `BatWF.nHS_pF`), `K2/K3/KB`; `hok2/3/B` and lengths vs `SBKs.b2aB .. aPB`; `hpre`; `hrd`
   (twin of `SBHrC.fL_readAll_JC` at `SBKr.jfJB`); `hcx` (`SBXn.childXH_some 9`); `hgd`.
5. **`LaterFirstVals`**: `SBFvB.lfv_fbR` at `J0B`, `G0S` (`J0B.kr = G0S.k`, `t = 275`, `2^h = domain`, fit `hm`), with the
   reader fact at `SBKr.tsLB` (`SBRdB.parentRead_of_chains` on the tower, anchor and run chains in the window log, outside
   `FreshHitQ` / with `NoCollL`).
6. Then `hF` and `hcLaterF_BR` with no input; post "BLOCK LATER READY" listing `SBMhK.hcM_SE2H` (inputs `hw` at `sHM`,
   `hXw`), `SBLkH.hcLk_SE2H` (`hw` at `sHL`), `SBFfS.hcSc_SE` / `hcRel_SE` at `sHS` (with `RedHk.hokS`), `SBShF.hokM_S` /
   `hokLk_S`.

## Session 39 (2026-12-15)

Nothing new to merge (`origin/perf/zk-batch-optimizations`, `claude/seal-red`, `claude/seal-j7`, `claude/seal-j7c`
already in).

### Item 1 done: the provider on accepted runs (`SBKlR`, gate sj7b-g85)

* **`BlkFactsSR`** (`SBKl.BlkFactsS` with `RunAcc ..` in front of the run guards; the route note of session 38),
  **`blkFactsSR_of`**, **`hcLaterF_SR`** (`hcLater_prefixG` with `Acc := RunAcc ∧ ¬ FreshHitQ ∧ NoCollL`),
  **`hcLaterF_BR`** (at `SBKr`'s block reader parameters; one input `hF : ∀ k, BlkFactsSR ..`).

### Item 2 (part): the window chain is the record's trace (`SBLhB` sj7b-g86, `SBLhS` sj7b-g87)

* `SBLhB` (generic): **`lpParse_exact`** / **`runHd_exact`** (the record heads of a whole-step list's operations are its
  lifted heads), **`hgE_of`** (`gHdG` at ANY entry `sHd`/`sEnt` over a whole-step record, head cap `≥` its step count),
  **`items_lift`** (`SBTc.forest_trace`'s `hits`), **`rungHdG_exact`** (gated rung heads = lifted record heads),
  **`chain_rung`** (the chain over them = trace of the record, cut at any operation prefix).
* `SBLhS` (S): **`len_le_ops`**, **`pfx_of_parse`**, **`chainL_S`**: on every trace `T : TrGS ..`, when block `k`'s record
  at the final pass is `stpsOps (Zp ++ (lPre Tl rt b ++ X))` with `Zp` whole steps (`581` steps, `1199` ops), the chain
  over `SolLatHeadsS.laterHeads k` is the trace of `Zp` from `towerDom`'s keyed start, then the rest's: the gate
  (`BatGtS.gate_SE2`), the parse / fits / length bound (`SWTwS.hparT_SE2`, `hfitT_SE2`, `RDTw.vOCS_towLen`) discharged.
  The entry split is `Zp ++ (lPre ..).take 3` (`584` heads, `1202` items: `lPre` is four absorbs).

No finding; no premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `1f2594f42` | `JRunSoundClosure/SBKlR.lean` | sj7b-g85 PASSED (2,315 source modules; AXIOMS OK 2,231 / 65,210; NONVACUITY OK 1,498; also built root `a11dcd532` (SBTsB)) | `e510e8695d1594898020726d5d5562afb84664cdd8a678c430f0bfccf7fb3338` |
| `acdd2d998` | root import of SBKlR | built in sj7b-g86 | |
| `3e5593927` | `JRunSoundClosure/SBLhB.lean` | sj7b-g86 PASSED (2,316; AXIOMS OK 2,232 / 65,222; NONVACUITY OK 1,499) | `c04e5f3225369e95852e02cc4a9868329287fb138bd754711b2d2cc6f97a2189` |
| `7c18c8227` | root import of SBLhB | built in sj7b-g87 | |
| `8e85df9a7` | `JRunSoundClosure/SBLhS.lean` | sj7b-g87 PASSED (2,317; AXIOMS OK 2,233 / 65,228; NONVACUITY OK 1,500) | `90225ad8e495bc8c1ea984ae3829763a3c1347057c17a124e0ff6899c291c69d` |
| `1ddad4a8b` | root import of SBLhS | builds in the next gate (sj7b-g88) | |

## Plan for the next session (block later, continued)

1. **The record identification `hrec` for `SBLhS.chainL_S`** on a trace `T` (`BatXIn.trGS_of` from `RunAcc`): block `k`'s
   record at the final pass is `BatPr.recT_SE2`'s terminal part at `T.blk k`; `SBTsB.termT_splitP` (its `hch`: the
   later chain's acceptance from the trace's tower acceptance, `BatTwT.tow_runG`) splits it into the first rung's replay
   record (= `stpsOps (towStps P o cxJ tgt pt gens)`, `BatRecR.frT_recR` / `BatHgG.towVR_ex`, as `BatHgG.hg_termSW` does)
   and the later chain's `lStps W2 ++ lStps W3 ++ bStps` at the record's values. `Zp := towStps ..`: `hZp` / `hZo` from
   `BatHgG.nHeads_tow` / `ops_tow` (`G.k = 7`, `|gens| = 275`), `hokp` from `WinSWf.hok_S`.
2. **Pin the record's later values to `BlkFactsSR`'s** (`w2Root`, `b2`, `tail` from `PinB` at the block prover's output;
   `b3`, `bB` by determinism of `replayR`; `ptarget2/3`, `gens2/3` by `SBBp.pinR_uniq`): the hand-off `SBFvB.w2HandOf_rep`
   and `BatSrcS.hdrT_S` / `BatSrcS.out_S` (the trace's block stage is the block prover's output on `T`).
3. **Whole steps of the later part** (`hok2`, `hok3`, `hokB`, and `hpre`): twin of `SBZc.stpOK_WfC` / `sqLs_Zc` at S's
   tower rule (`WfS .. 7 69 551 (rsLat laterV2)` via `SWTwA.stpOK_sqLs` and `WinSWf.WfS_tow`, as `SWTwS.hparT_S`): the
   step list `towStps ++ lStps W2 ++ lStps W3 ++ bStps` has squeeze runs `SWTwS.rsS` at the run's lengths
   (`SBZc.sqLs_lStps`, `sqLs_bStps`, `sqLs_rdStps` are generic; `sqLs (towStps ..)` is new: `towPre` absorbs, then
   `1`, the fold rounds' `1`s, `m2`, `wB`), then split (`RunHdJ.stpOK_split`) at the counters `b2.tr.counter`
   etc. (`opsCtr_stpsOps`).
4. **`LaterChainFactsG` at the block**: `pre` / `K2` / `K3` / `KB` / `ZZ := []` from `chainL_S` and `opTrace_append`
   (`b2.tr = runOps (newKeyed towerDom) (stpsOps towStps)` from the replay's transcript), the lengths vs `SBKs.b2aB ..
   aPB` (twin of `SBCc.cutC`), `ha2F` (`J0B.a₂ = 10 ≤ 1203`), `hrd` (twin of `SBHrC.fL_readAll_JC` at `SBKr.jfJB`),
   `hcx` (`SBXn.childXH_some 9`), `hgd` (every chain entry a one-key item, twin of `SBLc.hgdC`).
5. **`first`** (`SBFvB.lfv_fbR` at `J0B`, reader fact at `SBKr.tsLB` by `SBRdB.parentRead_of_chains`) and **`roots`**
   (`SBRqB.rootsP`); then `hF : ∀ k, SBKlR.BlkFactsSR ..` and `SBKlR.hcLaterF_BR` with no input; post "BLOCK LATER READY"
   with what the reduction lane still supplies (`hw` at `SBShF.sHM` / `sHL` / `RedHk.sHS`, `hXw`, the family twin).

## Session 40 (2026-12-15)

Merged `claude/seal-j7` @ `44209289a` (fast-forward; it carried `claude/seal-red` @ `0d2b4af6c`); `lake build ZK60Formal`
on the merged tree clean (5,682 jobs).

### Item 1 done: restated at the per-kind listing (`SBKlP`, gate sj7b-g88). Copy twin; NO FINDING.

`SBKlR.hcLaterF_SR`'s proof is generic in the listing: the listing enters only through the run `runF .. (chsW Wd)`,
the `.later` window's pins `hwin` (every family kind-wise equal to `gBF` passes the `.later` window through) and
`BatPfx.b4SSw_pfxF` (any `chs`). `blkFactsSR_of` is a one-liner over `SBKl.BlkFactsS` (single-start family) and has no
per-kind twin: the provider is now stated directly at the per-kind family.

* **`BlkFactsSG .. gB k`**: `BlkFactsSR` at `wdB gSF (gB (BatHcG.gTLG .. csLS skLS gB)) hiSJ`, any block family `gB`;
* **`hcLaterF_SG`** (over `gB`, `sHK`, `hkw`; `BatHcG.hwL_FG` where `hcLaterF_SR` used `BatGTL.hwL_F`);
* **`hcLaterF_BK`**: at `SBKr`'s block reader parameters and `RedK11.gBKS A` (`hkw := rfl`); one input
  `hF : ∀ k, BlkFactsSG .. (gBKS A) k`;
* **`ksJ7WPL`** / **`ksSUVJ7WPL`**: `BatOVP.ksJ7WP` at `csL := SBKr.csLB`, `skL := SBKr.skLB`, `hskL := SBKs.hskL_S`,
  `hpotL := SBKs.hpotL_S`, `hTl := SBKr.hTl_B`, `hcLaterF := Or.imp_right Or.inl (hcLaterF_BK .. (hF ..) ..)`. The
  field's side family is `RedCm.toWinM`'s M-slot family `RedXm.XwM XwFin xMS`, so `hcLaterF_BK`'s `XwFin` disjunct
  enters by `Or.inl`. This plug checks that `hcLaterF_BK`'s conclusion IS `ksJ7WP`'s `hcLaterF` binder. Remaining
  binders of `ksJ7WPL`: the public premises, `hF`, `hcMF hcScF hcRelF hcLkF`.

### Item 2 (part): the record split (`SBRsB` sj7b-g89, `SBRsS` sj7b-g90)

* `SBRsB` (generic): **`tvG_full`** (an accepting `towerVerifyG` decodes, binds, replays AND accepts the later chain at
  the decoded W2 root and tail), **`frT_tr`** / **`frT_key`** (the batch of an accepting recording first rung has
  `tr = runOps (newKeyed firstOpeningProfile (some kOpen))` of its own record; `SWTlA.recF_firstT`),
  **`termT_towSplit`** (`BatRecR.termT_towR`'s premises plus the later chain's acceptance: later values meeting
  `replayR` / `verifyBaseR` / `PinR`, and for every `TowVR lr` triple `b2.tr` is the tower chain's transcript from the
  tower start AND the terminal twin's record is `stpsOps towStps ++ lStps W2 ++ lStps W3 ++ bStps`).
* `SBRsS` (at S): `keySepB` (tower role tags separated from `some K_open`, pinned literals), `towStps_len`
  (`mHS P` steps), **`recS_split`**: on every trace `T : TrGS ..` and every accepted block run (`hw`, `hsc`:
  `BatHgS.towHd_SXF`'s premises), `∃ pk tgt pt gens tail b2 b3 b4 pt2 pt3 gens2 gens3 term`: `TowVR lrV2`, `Zp :=
  towStps (PSk k) o (cxJ ..) tgt pt gens` has `581` steps, `1199` operations, whole steps under S's rule from `0`;
  `b2.tr = runOps (newKeyed firstOpeningProfile (some K_open)) (stpsOps Zp)`; the trace's bytes decode to
  `(o.rung, tail)`; the later rungs meet `replayR` / `verifyBaseR` / `PinR` at W2 root `o.rung.w2Root`; and block `k`'s
  record at `vOCSE2` is `stpsOps Zp ++ (lStps W2 ++ (lStps W3 ++ bStps))`. This is `SBLhS.chainL_S`'s `hrec`
  (`lStps` begins with `lPre`).

Duplicate avoided: a draft re-proving the first rung's faithful record was dropped for `SWTlA.recF_firstT` (draft kept
as `drafts/s40/SBFtB_unused.lean`). No finding; no premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `dd7dab77a` | `JRunSoundClosure/SBKlP.lean` | sj7b-g88 PASSED (2,335 source modules; AXIOMS OK 2,251 / 65,393; NONVACUITY OK 1,518; also built root `1ddad4a8b` (SBLhS)) | `3f0abeb365f2d929f3f843007684ab775c0599a23b5cd70155dc4b1adff8fd87` |
| `76b07fb0c` | root import of SBKlP | built in sj7b-g89 | |
| `2e1562fae` | `JRunSoundClosure/SBRsB.lean` | sj7b-g89 PASSED (2,336; AXIOMS OK 2,252 / 65,399; NONVACUITY OK 1,519) | `8438cf4d52d4d5fc4956341960d8609e26d722538132f1ae51eee3115b220d9c` |
| `8ce1482dd` | root import of SBRsB | built in sj7b-g90 | |
| `17a04fb64` | `JRunSoundClosure/SBRsS.lean` | sj7b-g90 PASSED (2,337; AXIOMS OK 2,253 / 65,404; NONVACUITY OK 1,520) | `2fd95d584486da69f1534b594832ed2a74b10c4bbd6832f1be5d3fcead75b901` |
| `b76e3540c` | root import of SBRsS | `lake build ZK60Formal` clean (5,685 jobs); the next gate rebuilds it | |

## Plan for the next session (block later, continued)

The provider to prove is `SBKlP.BlkFactsSG .. (SBKr block reader params) (RedK11.gBKS .. A) k` for every `k`; then
`SBKlP.ksJ7WPL` has no `hF` and "BLOCK LATER READY" can be posted (remaining: the reduction lane's `hcMF hcScF hcRelF
hcLkF`, assembled from `SBMhK.hcM_SE2H`, `SBLkH.hcLk_SE2H`, `SBFfS.hcSc_SE` / `hcRel_SE`).

1. **Pin the provider's values to the record's (`pinB_rec`, new SB file at S).** Inside `BlkFactsSG`, the trace is
   `BatXIn.trGS_of` from `RunAcc`, the run is `BatXIn.runP_run`, and the block acceptance `hw` comes from `evLaterG`'s
   `∃ bga rs acc, JAccWG ..` at `jcAtH (jb4At .. BWS G k) (fHS ..) G` (convert to `{ (BW k).jp with first := fHS .. }`,
   `hdrLenS`, `(BW k).A` as `BatXOt.fstBatS_S`'s caller does for `evFirstG`). Then, given `PinB .. b2 w2Root tail`:
   PinB's `slotsLoop` / `maskVerify` / bytes equal `hw`'s (functions); `t5 = runOps (newKeyed domain key) (vSJ pr out)`
   (`W2HandJ.t5_vSJ`) is the trace's `tM` (`htM` in `SBRsS.recS_split`'s proof, `BatXIn.vSJ_prF`, `oRC_jo`); bytes are
   `(T.blk k).proof` (`hjo`); `SBFvB.w2HandOf_rep` decomposes PinB's hand-off into decode / bind / replay, which are the
   ones `recS_split` uses (`hdD`, `hbd`, `hrp` in its proof). For this, add a twin `recS_splitP` exporting also
   `bindBlock (liftH G) kOpen tM o.aRoot o.hRoot o.va o.vh true = some (trial, parent, ws)` and the first rung's pure
   replay at `context .. parent` (both already in `recS_split`'s proof). Conclude `b2`, `w2Root = o.rung.w2Root`, `tail`
   equal; then `b3`, `bB` by determinism of `replayR` and `ptarget2/3`, `gens2/3` by `SBBp.pinR_uniq`.
2. **`LaterChainFactsG` at the block** (twin of `SBLc.lcfC` with `SBCc.cutC` / `tauC`): `offK := offS ..`, `kk :=
   some kO`, `pre := (opTrace (newKeyed towerDom (some kO)) (stpsOps Zp)).map keyE` (`towerDom = ascii
   firstOpeningProfile`, so `b2.tr` from `recS_split` is `pre`'s end transcript), `K2/K3/KB` the later rungs' keyed
   traces from `b2.tr`, `b3.tr`, `b4.tr`, `ZZ := []`; `hτC` / `hτR` from `SBLhS.chainL_S` with `hrec` =
   `recS_split`'s record (`lStps = lPre ++ ..`, `Tl rt b` its first four absorbs) and `Block.opTrace_append`;
   `hpre`, `hok2/3/B` from whole steps of `Zp ++ lStps W2 ++ lStps W3 ++ bStps` under S's tower rule (twin of
   `SBZc.stpOK_WfC` / `sqLs_Zc`, at `WfS .. 7 69 551 (rsLat laterV2)`, split by `RunHdJ.stpOK_split`); the lengths
   `ha2 .. haP` against `SBKs.b2aB .. aPB` (`a2 = 1199 + 4 = 1203`); `ha2F` (`J0B.a₂ = 10`); `hrd` (twin of
   `SBHrC.fL_readAll_JC` at `SBKr.jfJB`); `hcx` (`SBXn.childXH_some 9`); `hgd` (twin of `SBLc.hgdC`).
3. **`first`** (`SBFvB.lfv_fbR` at `J0B`, reader fact at `SBKr.tsLB` by `SBRdB.parentRead_of_chains`) and **`roots`**
   (`SBRqB.rootsP`); then `hF` and `SBKlP.ksJ7WPL` with no `hF`; post "BLOCK LATER READY".

## Session 41 (2026-12-15)

Nothing new to merge (`claude/seal-j7` @ `44209289a` and `claude/seal-red` @ `0d2b4af6c` already in; no new gated
work announced on the log).

### Item 1 done: the provider's later values are the record's (`SBPnB`, gate sj7b-g91)

* `w2HandOf_repS` (generic): `SBFvB.w2HandOf_rep` on claims `hs ++ [bal]`, also returning `J.srcEval ac hs bal = some
  sc`;
* **`pinB_hand`** (generic in `LC`, the first rung `f`, the mask leaf rule `lr`): on `JAccWG LC key domain { Jp with
  first := f } .. (A.run G) bga rs acc` (with `pr`, `hPm`, `hd1`, `Jp.srcEval .. = some sc`) a pinned hand-off
  `SBLwP.PinB key domain { Jp with first := f } A G b2 w2Root tail` decodes the run's bytes at `f sc`, binds on
  `runOps (newKeyed domain key) (stpsOps (vSJ pr (A.run G)))` (`BatRA.t5_vSJR`), replays to `b2`, and `w2Root = (f
  sc).w2Root fp`. NO TRACE NEEDED: this is also the route to the first rung's replay at `cxJ` (plan item 1 below);
* **`pinB_rec`** (at S): `SBRsS.recS_split`'s premises + `PinB` at `{ (BW k).jp with first := fHS cfg sJ (liftH G) }`
  `(BW k).A` + the two `replayR` (`b3`, `bB`) + the two `PinR` (`pt2 gens2`, `pt3 gens3`) at `(cfg.pubAt sJ).nttLog`
  and `laterV2`'s shapes: `w2Root = o.rung.w2Root` and `∃ pk tgt pt gens`, `TowVR lrV2 ..`, `Zp := towStps (PSk k) o
  (cxJ ..) tgt pt gens` (`581` steps, `1199` ops, whole steps from `0`), `b2.tr` = `Zp`'s transcript from the tower
  start, bytes decode to `(o.rung, tail)`, `b3.tr`/`bB.tr` run on, and block `k`'s record at `vOCSE2` is `stpsOps Zp ++
  (lStps W2 w2Root b2 tail.second .. pt2 gens2 .. ++ (lStps W3 .. b3 .. pt3 gens3 .. ++ bStps .. bB ..))` at the
  PROVIDER's values. Proof: `recS_split`'s proof (copied) with the pinned decode / bind / replay identified with the
  trace's (`htM`, `hjo`, `hfS`), then `b3`, `bB` by `replayR` determinism and `pt2 gens2 pt3 gens3` by `pinR_uniq`.

### Item 2 (part): whole steps and `hrd` at the block (`SBStB` sj7b-g92, `SBHrB` sj7b-g93)

* `SBStB`: `sqLs_abOnly`, **`sqLs_towStps`** (`1`, one `1` per fold round, `m2`, `wB`), **`stpOK_blk`** (`towStps ..
  ++ (lStps W2 ++ (lStps W3 ++ bStps))` at `laterV2` is whole under `WfS cIn gO 7 69 551 (rsLat laterV2)` at `offS kO
  cIn gO (some kO)` from `0`; premises: `7` fold rounds, `m2 = 69`, `wB = 551`, W2/W3 round counts = `rowVars`,
  `cIn + 28366 + gO + 2866 < 2^64` (`SWPosS.h64TS`); its squeeze runs are exactly `twS`), **`stpOK_cut4`** (generic
  cut at the transcripts: gives `hok2 hok3 hokB` at `b2.tr.counter` etc.), **`tRem_pre`** (`hpre`'s form);
* `SBHrB`: `jfJB_rdH`, `jfJB_rdB`, **`fL_readAll_JB`** (`LaterHrd.fL_readAll_J` word for word at `SBKr.jfJB`, which is
  `jfJC` with the block head labels `FirstJ.jfLab`, i.e. `jfJ`'s readers at a generic statement type).

No finding; no premise carries a conclusion; the constant does not move. Every "at S" object is S's (`b4SSw`, `fHS`,
`lrV2`, `maskFieldR lrV2` via `SBHs2.prS_hPm`, `vOCSE2`); no v1 object. `pinB_rec`'s premises are satisfiable on an
accepting run (exactly what `BlkFactsSR` hands the provider, as for `recS_split`).

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `7541759b8` | `JRunSoundClosure/SBPnB.lean` | sj7b-g91 PASSED (2,338 source modules; AXIOMS OK 2,254 / 65,409; NONVACUITY OK 1,521; also built root `b76e3540c` (SBRsS)) | `9d6f15ef365d6c3a926746f27a64f1a032841c69d6c50a000ca8f249ad68fdda` |
| `20cad7d1a` | root import of SBPnB | built in sj7b-g92 | |
| `d6ede0d43` | `JRunSoundClosure/SBStB.lean` | sj7b-g92 PASSED (2,339; AXIOMS OK 2,255 / 65,421; NONVACUITY OK 1,522) | `603a7f60eb137a1fc0e41ddf17c943a14d56f919b8e8a95c31d311c7d31d169a` |
| `8aa014806` | root import of SBStB | built in sj7b-g93 | |
| `0c5d98703` | `JRunSoundClosure/SBHrB.lean` | sj7b-g93 PASSED (2,340; AXIOMS OK 2,256 / 65,426; NONVACUITY OK 1,523) | `5ccffb88c4205d442484202c8f009e02c2a3595007a17bc75a9829ceac73d8ce` |
| `ea6377e98` | root import of SBHrB | built in sj7b-g94 | |
| `951487a88` | `JRunSoundClosure/SBAcB.lean` | sj7b-g94 PASSED (2,341; AXIOMS OK 2,257 / 65,429; NONVACUITY OK 1,524) | `5793799abee224d112b2da07b768139b4ed8af14c12980210a133f2762029e48` |
| `2f1bf3a81` | root import of SBAcB | `lake build ZK60Formal` clean (5,689 jobs); the next gate rebuilds it | |

### Item 2 (part): the first rung's replay at `cxJ` from the pin (`SBAcB`, gate sj7b-g94)

* **`acc_pinB`** (at S; `RDRc.runC_S`'s premises + `PinB`, NO trace): `∃ pk ws, (PSk k).key = some pk ∧
  firstBlockReplayR lrV2 (liftH G) tags (PSk k).G (PSk k).kOpen nttLog (PSk k).z o.src (cxJ .. o pk) ws o.aRoot o.hRoot
  o.rung = some b2 ∧ w2Root = o.rung.w2Root` (`pinB_hand`, `bind_parent`, `context_ctx`, as `BatRA.acc_of_tvR`). This
  is `SBFvB.lfv_fbR`'s replay premise at the block (`(PSk k).G = BatTwF.G0S` by `rfl`).

## Plan for the next session (block later, continued)

Goal unchanged: `hF : ∀ k, SBKlP.BlkFactsSG .. (SBKr block reader params) (RedK11.gBKS .. A) k`, then `SBKlP.ksJ7WPL`
without `hF`, then post "BLOCK LATER READY" (remaining for the reduction lane: `hcMF hcScF hcRelF hcLkF`).

1. **`first` at the block** (new file): `SBFvB.lfv_fbR (J0B ..) (PSk k).G rfl rfl rfl hm G lrV2 tags (PSk k).kOpen 21
   true o.src (cxJ ..) ws o.aRoot o.hRoot o.rung b2 hacc (tsLB A k (log ++ Rl)) (τ.take 9, 0) hR m0 w2 mb` with `hacc`
   from `SBAcB.acc_pinB`; `hm` (fit of `G0S`) by `decide`/`norm_num` on the concrete geometry; `hR` (the reader fact
   at `SBKr.tsLB`) via `SBRdB.parentRead_of_chains` (its premises: the window log `P` honest (`hP`), the run guards `¬ FreshHitQ`, `NoCollL` (both are
   `BlkFactsSR`'s antecedents), the plan / anchor / run chains logged in `P`, `absAtR`/`anchorAt` links, fuel `f`;
   conclusion `parentRead .. (cutAt (absK lbl) .. P) .. = xr (τr.map ..)`; this is the one open research point).
   Then determinism against `pinB_rec`'s `TowVR` at the same `pk` (`(PSk k).key = some pk` is unique): `fv.rounds =
   o.rung.fold.rounds`, `fv.ptarget = pt`, `fv.gens = gens`, `fv.T`/`fv.t1`/`fv.t2`/`fv.t3`/`fv.t5` the record's
   transcripts (as `SBLc.lcfC` lines `htg` .. `et5'`, with `BatST.TowVR`'s fields).
2. **`LaterChainFactsG` at the block** (new file, twin of `SBLc.lcfC`): `offK := offS P₀.blockKey (cInS) (gOS)`, `kk :=
   some P₀.blockKey`, `pre := (opTrace (liftH G) (newKeyed towerDom kk) (stpsOps Zp)).map (keyE kk offK)`, `K2/K3/KB`
   from `b2.tr`/`b3.tr`/`bB.tr` (pinB_rec), `ZZ := []`, `hτR` by `rfl`;
   * `hpre`: `SBStB.tRem_pre` with pinB_rec's `Zp` StpOK;
   * `hok2/hok3/hokB`: `SBStB.stpOK_blk` (`hkr` from `runC_S`'s `n2J` conjunct + `e7`; `h3`/`h4` from `SBOf.pin_lens`
     on `hR3`/`hP3`; `h64` = `SWPosS.h64TS cfg`) then `SBStB.stpOK_cut4` (`t0 = newKeyed ..`, counter `0` by `rfl`);
   * lengths `ha2 .. haP`: `pre.length = 1199` (pinB_rec), `SBOf.rsL_cnt`, `lt3_len`, `lStps_cnt`, `unfold SBKs.b2aB ..
     SBZo.lN; omega` (`SolLatHeadsS.caps`: `a2 = 1203`); `ha2F`: `J0B.a₂ = 10`;
   * `hrd`: `SBHrB.fL_readAll_JB` with the cut of `SBLc`'s `hrd` bullet (`hd` = the 9 tower-header absorbs `towPre` plus
     the target absorb, `es`/`ins`/`bat` from `s2`/`t3Stps`/`batStps`), values matched by item 1's determinism;
   * `hcx`: `SBXn.childXH_some 9 (SBKw.WfL cfg)` (`tRem` of the 9 absorbs is `some 0`, `tRem_pre` on `towPre`);
   * `hτC`: `SBLhS.chainL_S` with `hrec` = pinB_rec's record (`lStps` begins with `lPre`: unfold `lStps`), then
     `Block.opTrace_append` twice at `b3.tr`, `bB.tr`;
   * `hgd`: `BatGL.relE_of` with `SBLhB.items_lift` (each chain entry a one-key item under `some P₀.blockKey`).
3. **`roots`**: `SBRqB.rootsP laterV2 .. hfirst hw2 hlat hPin` (`hfirst` at S: `SBVl.firstDecodeR_w2`; `hw2`, `hlat`: `rfl`).
4. **`hF`**: in `BlkFactsSG`, the trace `BatXIn.trGS_of`, `hw` from `evLaterG` (`obtain ⟨bga, rs, acc, hw, -⟩`),
   `hsc` from `runC_S`, `nttB k = 21 = (cfg.pubAt sJ0).nttLog` (`FinalCSJ2.nL_pin`, `rfl`); `pinB_rec`'s `hR3`.. are
   the provider's inputs at `nttLog k`. Then `SBKlP.ksJ7WPL` with `hF` discharged; post BLOCK LATER READY.

## Session 42 (2026-12-15)

Nothing new to merge (no new gated work on `claude/seal-j7` or `claude/seal-red` announced after session 41).

### Item 1, the reader fact `hR` at the block: research point RESOLVED, no finding

`lfv_fbR`'s `hR` at `tsOf := SBKr.tsLB A k ((bAS A k).runLog G).2 ++ Rl)`, `xθ := (τ.take 9, 0)` (the window chain's
nine-absorb tower header, `xFB = childXH 9`) unfolds as follows, and every input comes from what `BlkFactsSG` supplies
at the final instance (the trace `T := BatXIn.trGS_of ..` from `RunAcc`, the accepted block run `hw`/`hsc` from
`evLaterG`, the window guards `¬ FreshHitQ` / `NoCollL` on the window log, `PinB`), with no premise quantified over
unpinned values:

1. `SBRdB.tsRead_run`: the header's position `0` absorbs `cx` under `keyBytes (some kO) ++ "b6b-native-rung-parent"`,
   so the reader is `parentRead` on the BLOCK PROVER's log `(bAS A k).runLog` (`= (aProj s0 A).bind (vOCS ..)`'s log,
   `SBLs.b4SSw_log`) cut at `cx`.
2. `SBRdB.parentRead_of_chains` on that log: its guards follow from the window guards because the prover's log is a
   prefix of the window log (`SBPrB.freshHitQ_pfx`, `FirstCtOrd.noColl_sub`); it needs the plan, anchor and run chains
   with their queries in the prover's log, the plan's position `0` absorbing the anchor's digest, the anchor's
   LABELLED position `1` the run chain's digest, fuel `40989`, and `cx` = the plan's last digest.
3. The three chains on every trace (part 3, next): `BatMsP.rec0_SubT` (gate from `BatGtS.gate_SE2`, so no heads are
   needed) gives `Fa` (the run chain's queries in `vOCS`'s log) and `Sub (termPS ..) (vOCS ..)`; `TwHead.jcTermOCHT_hd`
   gives the record's head `absorb "b6b-native-rung-parent" (jcContextOC kO laterV2 r.2.1).run` and the bind `hr`
   (the nil case is impossible: the record is `stpsOps (towStps ..) ++ ..` by `SBPnB.pinB_rec`, nonempty);
   `RungLogJ.jcTermOCHT_sub` the bind and context logs; `RungGJ.runChain_of_fa` the run chain; then
   `SBChB.chains_of_bind` (part 2). `cx = cxJ ..` (pinB_rec's `Zp` head) = the plan's last digest: both are the first
   absorb's payload of the same record (`List.Vector.toList_injective`). The logs lift from `vOCS` to `bAS` by
   `OC.runLog_bind`.
4. `J.childX` (`J := BatTwF.JkS .. k`) on the run chain through the bind's draws: the reading is the keyed trace of
   `ops ++ bindOps .. ++ replicate n squeeze` (`SBTc.forest_trace`, `BatMsP.jTow_split`); `BatTwA.hcx_forest` /
   `hx_forest` (or their trace forms `BindRdJ.hcx_J` / `hx_J`) give `(xOf (take i0J), bdTh U 156 ws)` with the
   statement's accumulator the acceptance's; `LaterHrd.tsOfJ_eq` (with `hsrc` as in `BatST`'s `hsrc'`, `hcb` from
   `claimBatch` at `ws`, `hnw`, `hθ` from `bdTh`) gives `ts`. The identification of the record's ops / bind arguments
   with the trace's (`vSJ pr o.jo ++ bindAb o`, `ws` of `pinB_hand`'s bind) goes through `BatGtS.passRep_S`
   (`opsK = preOpsG T k`, `fr = T.fr`) and `BatPr.recT_SE2`, as `BatMsP.msgPass_S` / `BatTmS.termW_S` do.

### Gated this session

* `SBPrB` (generic, gate sj7b-g95): **`freshHitQ_pfx`**, **`anchorAt_std`**, **`anchorAt_chain`** (the anchor chain's
  labelled position `1` is the outer state), **`tsRead_chains`** (the reader on `(A.runLog G).2 ++ Rl` is `xr` of the
  run chain's reading, under the window guards on the extension and the three chains in `A`'s log),
  **`blockTs_chains`** (the same at `SBRdB.blockTs`, given `hcx` and `hts`: the reader returns `ts`).
* `SBChB` (generic, gate sj7b-g96): **`chains_of_bind`**: for any computation `B` whose log holds the run chain before
  the bind, the bind's and the context's queries (exactly `RungTrJ.TermW`'s conjuncts without the window heads): the
  plan chain (3 items, last digest `(jcContextOC kO Gm r.2.1).run`), the anchor chain (3 items, LABELLED position `1`
  = the outer state after the draws), the run chain `chainFrom (hdsR.take (m + (4 + n)))` (last digest `r.1.state`),
  all three with queries in `B`'s log, `absAtR τp 0` = the anchor's digest, `anchorAt kO τa` = the run chain's digest.

No finding; no premise carries a conclusion; the constant does not move.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `a99fcc34a` | `JRunSoundClosure/SBPrB.lean` | sj7b-g95 PASSED (2,342 source modules; AXIOMS OK 2,258 / 65,439; NONVACUITY OK 1,525; also built root `2f1bf3a81` (SBAcB)) | `0fc2e61757463e3f64185488f4a03c298253a7bf9eed716a066d10fbcabc1a16` |
| `673979156` | root import of SBPrB | built in sj7b-g96 | |
| `e8718a489` | `JRunSoundClosure/SBChB.lean` | sj7b-g96 PASSED (2,343; AXIOMS OK 2,259 / 65,442; NONVACUITY OK 1,526) | `23720b078d85862d80f55f9e26c877ccd46a4e942697c6ea4f4195a2976392c3` |
| `12c5f5137` | root import of SBChB | builds in the next gate (sj7b-g97) | |

## Plan for the next session (block later, continued)

Goal unchanged: `hF : ∀ k, SBKlP.BlkFactsSG .. (SBKr block reader params) (RedK11.gBKS .. A) k`, then `SBKlP.ksJ7WPL`
without `hF`, then post "BLOCK LATER READY" (remaining for the reduction lane: `hcMF hcScF hcRelF hcLkF`). Item 1
(`first`) needs parts 3 to 5 below; then items 2 to 4 of session 41's plan (unchanged: `LaterChainFactsG` twin of
`SBLc.lcfC`, `roots` by `SBRqB.rootsP`, `hF`).

3. **The three chains at S on every trace** (new file, twin of `BatTmS.termW_S`'s body with NO heads; keep the config
   abstract, state at `Pr`, instantiate later at `aProj s0 A`): from `BatMsP.rec0_SubT .. T k` (`fr scR tM opsK q1..q5`),
   `TwHead.jcTermOCHT_hd` at `firstOCTHS` (the nil case: contradiction with a NONEMPTY record, e.g. a premise
   `hne : ((vOCSE2 ..).run G).2.getD k [] ≠ []`, discharged from `SBPnB.pinB_rec`'s record `stpsOps (towStps ..) ++ ..`),
   `cap_of_rec`, `RungLogJ.jcTermOCHT_sub` (`hB`, `hC`), `RungLogJ.sub_trans .. q5`, the gate
   `BatGtS.gate_SE2 .. (kR := cfg.key)` (conjuncts `hg1`, `hg4`, `hg5` as in `termW_S`), `RungGJ.runChain_of_fa` at
   `cfg.key = some kR` (`cfg.hkeys.key`), then `SBChB.chains_of_bind` with `B := Pr.bind (vOCS ..)` (Sub of `vOCS` into
   it by `OC.runLog_bind`: right part), `Gm := laterV2`, `hdsR := liftF .. (opItems 0 (ops ++ tw))`, `m := ops.length`,
   fits `RungFitJ.ctx_fits` / `anchor_fits`, `hpfx` as `termW_S`'s first bullet (`jTow_split`, `opItems_map_pfx`).
   Export: the three chains and links (`SBPrB.tsRead_chains`' premises at `A := bAS A k` via `SBLs.b4SSw_log`), fuel
   (`τr.length + 1 ≤ 40989` from `hg4` and `BatCvF.hiGS3_le`), the record head `= .absorb "b6b-native-rung-parent"
   (lastD plan).toList :: rest` (`q3`, `hrec`), `hdsR`'s items `= (opItems 0 (ops ++ tw)).map (NIt.std (some kR))`.
4. **The run chain's statement** (new file): `ops ++ tw` IS the trace's: `BatGtS.passRep_S` (`opsK = preOpsG T k`,
   `fr = T.fr` from `q1`), `q2` against `passRep_S`'s second conjunct (cancel the prefix, `jTow_split`) for the bind's
   arguments; then the reading of `hdsR.take (|ops| + 4 + n)` is the keyed trace of `vSJ pr o.jo ++ bindAb o ++ [.sq
   156]` (`SBTc.forest_trace`), `BatTwA.hcx_forest` / `hx_forest` (or the trace forms `BindRdJ.hcx_J` / `hx_J`) give
   `JkS.childX` = `(xOf (take i0J), bdTh U 156 ws)` with the accumulator `acc`, and `LaterHrd.tsOfJ_eq` (`hsrc` as
   `BatST`'s `hsrc'` via `BatSP.jPkR_lsc`, `hnw`, `hθ` from `bdTh`, `hcb` at `ws`) gives `ts`. `ws` here = `pinB_hand`'s
   bind draws (same transcript `tM`, same bind ops). Check `G0S.a.rows = 36` (`tsOfJ`'s fixed second group) first.
5. **`first` at the block** (new file): `SBFvB.lfv_fbR (J0B ..) (G0S ..) rfl rfl rfl hm G lrV2 tags kOpen 21 true o.src
   (cxJ ..) ws o.aRoot o.hRoot o.rung b2 hacc (tsLB A k (log ++ Rl)) (τ.take 9, 0) hR m0 w2 mb` with `hacc` from
   `SBAcB.acc_pinB`, `hR` from `SBPrB.blockTs_chains` (parts 3 and 4; `h0` from the window chain's head =
   `cxJ` = the record head's digest, `List.Vector.toList_injective`), `hm` by `decide` on `G0S`; then determinism
   against `pinB_rec`'s `TowVR` (as `SBLc.lcfC`'s `htg` .. `et5'`).

## Session 43 (2026-12-15)

Merged `claude/seal-red` @ `269bfa627` (fast-forward of `21383b0a7`; adds `RedK12`, `FinSl12`); `lake build ZK60Formal`
clean (5,693 jobs). Checked `G0S.a.rows = 36` (`shpAV2` = A's 36 rows; `BatXIn`'s acceptance conjunct already carries
`(PSk k).G.a.rows = 36`): `tsOfJ`'s fixed second group `(36, src.h)` matches `firstBlock`'s `(G.a.rows, src.h)`. No
finding.

### Part 3 gated: the three chains at S on every trace (`SBTrB`, gate sj7b-g97)

* **`logS_bind`**: a query of `vOCS ..`'s run is one of `Pr.bind (vOCS ..)`'s (`OC.runLog_bind`);
* **`chainsS`** (at S, config abstract, every `Pr`, every trace `T : BatGtS.TrGS`, every `k`; forest generic in `Ks`,
  `off`, `st` with roots `hcR` (run key `kR`, `hkey : cfg.key = some kR`), `hcP`, `hcA` (block key)): given **`hne`**
  (block `k`'s record at `vOCSE2` is nonempty), there are `fr sc tM opsK ops tw r rest τp τa qsp qsa qsr` with the pass
  state `= ((opsK ++ jStageOps .., fr.2), fr.1)`, `ops = opsK ++ (jStageOps .. ++ jcPreOps ..)`, `tw = jTowerOps
  fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS ..).run H).1`, the snapshot `= ops ++ tw`, the record `= .absorb
  "b6b-native-rung-parent" ((jcContextOC blockKey laterV2 r.2.1).run H).toList :: rest`, the bind `(jcBindBlockOC
  blockKey tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 true).run H = some r`, `tM.key = some kR`, the plan / anchor / run
  chains (`Chain cP τp qsp`, `Chain cA τa qsa`, `Chain cR (chainFrom [] ((liftF .. (some kR) .. (opItems 0 (ops ++
  tw))).take (ops.length + (4 + n)))) qsr`, `n = sc.2.1.length + sc.2.2.length`), all three logged in `(Pr.bind (vOCS
  ..)).runLog` (= the block prover's log, `SBLs.b4SSw_log`), `absAtR τp 0 = anchor lastD`, `SBRdB.anchorAt blockKey τa
  = run lastD`, `plan lastD = (jcContextOC ..).run H`, `τp.length = τa.length = 3`, `r.1.state = run lastD`, fuel
  `τr.length + 1 ≤ 40989` (`BatCvF.hiGS3_le`). These are `SBPrB.tsRead_chains`' chain premises. `hne` is discharged at
  the final instance either by `SBPnB.pinB_rec`'s record (`stpsOps (towStps ..) ++ ..`, nonempty) or, as `BatMsP.msgPass_S`
  does, from `BatHdV.towHd_SXV` + `towHd_ne` + the gate.

### Part 4a gated: the bind rung on a keyed trace (`SBCxB`, gate sj7b-g99)

* **`hcx_trB`** (generic): for ANY reading `τ` with `τ.take (i0J pr o + P.wT) = (opTrace (liftH G) (newKeyed domain
  P.key) (stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off)`, at a whole-step parse `Z`
  (`hZ : stpsOps Z = stpsOps (vSJ pr o.jo)`, `h1ok : StpOK (W (· + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT]))`) and
  the accepting draws `hws`: `(jfJ .. W (i0J pr o) a₂ ..).childX τ = some (xOf (τ.take (i0J pr o)), bdTh U P.wT ws)`;
* **`hx_trB`** (generic, `JAccWG LC`): `(xOfJP .. (clJC pr P.key domain off hdrLen) (τ.take (i0J pr o))).2.2 = acc`.

Audit note: a first draft took `h1ok` at the UNIT-step form `vSJ pr o.jo ++ ..`, which FAILS at the shared rule for
blocks `k ≥ 1` (FINDING J7-24, `WinSWf.h1ok_false`; `BatSD`'s header). It passed gate sj7b-g98 but was NOT committed;
the committed form takes the parse `Z` as a parameter (`BatZB.hcx_forestZ`'s form), so at S it is satisfiable with
`Z := parseR hdr ++ ownStps` (`BatSZ.zJT_ok`).

No finding; no premise carries a conclusion; the constant does not move. Every "at S" object is S's (`vOCSE2`,
`firstOCTHS`/`firstOCTA` at `lrV2OC`, `jCfgV2`, `laterV2`); no v1 object.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `8835dc9db` | `JRunSoundClosure/SBTrB.lean` | sj7b-g97 PASSED (2,346 source modules; AXIOMS OK 2,262 / 65,454; NONVACUITY OK 1,529; also built root `12c5f5137` (SBChB)) | `b883ff5ba854f97cc3c7a9300e0f00ae63b9f3cd3472a58a3b62722c6b54b8d6` |
| `6382a3051` | root import of SBTrB | built in sj7b-g98 / g99 | |
| (none) | unit-step draft of `SBCxB` | sj7b-g98 PASSED (2,347; NONVACUITY OK 1,530), superseded, not committed | `3e411742d41a897d51e3768019c67ac457ee19fd3c1148e67710871f8eac6355` |
| `ec31a1ddc` | `JRunSoundClosure/SBCxB.lean` | sj7b-g99 PASSED (2,347; AXIOMS OK 2,263 / 65,458; NONVACUITY OK 1,530) | `47e29791188edeaeee033b12d56dd588b0120457961abbef9e6afa9ece09dfee` |
| `3eb0df53d` | root import of SBCxB | builds in the next gate (sj7b-g100) | |

## Plan for the next session (block later, continued)

Goal unchanged: `hF : ∀ qa A k, SBKlP.BlkFactsSG .. (RedK11.gBKS .. A) k`, then `SBFin13.lean` instantiating
`FinSl12.sealSUV12` with it, then post "BLOCK LATER READY" (remaining binders: `W` and the public premises; the
reduction lane's `hcMF hcLkF hcScF hcRelF` are DONE in `RedK12`). Next gate: sj7b-g100 (also builds root `3eb0df53d`).

4b. **The run chain's reading at S** (new file, at S, config abstract, at `Pr`; inputs: `chainsS`'s outputs and the
   accepted block run `hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS .. } ..` as in
   `BatMsP.msgPass_S`):
   * `ops = stpsOps (vSJ pr jo)` with `jo := (BW k).A.run H` (`SBLs.b4SSw_run`: `= fOutT o0 k ((vOCS ..).run H)`),
     `pr := SBHs2.prMS cfg sJ k hk (BW k).jp hP` (`hP := RDJp.hP_SSwF`): `chainsS`'s pass state (`q1`, at `vOCSE2`;
     move to `vOCS` with `vOCSE2_run`, `vOCSE_run` as `BatMsP.rec0_SubT` does, or `BatXOt.opBk_vOCSE2` for the
     snapshot) then `BatOp.vSJ_recS` (`hS : pr.S = 23` by `rfl`, `hP`, `RDJp.hsA_SSwF`, `hsH_SSwF`);
   * `n = 156`: `BatOp.vOCS_ops` (`va.length + vh.length = 156`) against `chainsS`'s snapshot: same pass state, so the
     prefixes cancel (`List.append_cancel_left`), then `jTowerOps_length` both sides;
   * `o : JHd := ⟨jo, fr.1.aRoot, fr.1.hRoot, sc.2.1, sc.2.2, ..⟩` (the remaining fields are not read by
     `bindAb`/`i0J`); `stpsOps (bindAb o ++ [.sq 156]) = bindOps .. ++ replicate 156 squeeze` (unfold, `rfl` lemma);
   * the reading: `τr.map (toTE (toTFK ..)) = (opTrace (liftH H) (newKeyed cfg.domain (some kR)) (stpsOps (vSJ pr jo ++
     (bindAb o ++ [.sq 156])))).map (keyE (some kR) off)` by `SBTc.forest_trace` (`hits`: `liftF_full`, `List.map_take`,
     `opItems` of `ops ++ tw` cut at `|ops| + 160` = `opItems 0 (ops ++ (bindOps .. ++ replicate ..))`,
     `RungGJ.opItems_map_pfx`/`opItems_append`); `hτ` of `hcx_trB` is then `List.take_of_length_le`;
   * `Z`, `hZ`, `h1ok`: copy `BatBIt.bindIt_St`'s internal steps (it does NOT export them): `goodS_acc` (from `hw`),
     `hsh` (`RunHdJ.goodOJ_hsh`), `BatHd.vOCS_hdr`, `hokZ_WS`, `hWr_WS`, `hw_WS`, then `BatSZ.zJT_ok` at `ab :=
     opsStps (towAb1 ..)`, `wT := 156`, `T := []`; export them in a new lemma (`bindIt_St`'s twin);
   * `hws`: from `chainsS`'s bind `hr` (`TermPrim.jcBindBlockOC_run` = `bindBlock`, whose draws are `drawFields` on
     `tM` after the four absorbs) and `tM = runOps (newKeyed ..) ops` (`Fa`'s first conjunct via `RunFaJ.frOC_run`;
     `rec0_SubT`'s `q4`; or `BatRA.t5_vSJR`);
   * JkS's fields: `JkS.childX` IS `jfJ`'s (`BatRJ.jfJLG` is `jfJ` with fixed `datB uB gYP`); check `a₁S cfg sJ k =
     i0J pr o` (one-sided normal forms; `BatHdS.constsS`), `(PSk k).key = cfg.key`, `(PSk k).wT = 156`, `cInS cfg =
     (jIncPart (pDS cfg)).sq` and the block key `(cfg.pubAt sJ).blockKey` vs `cfg.P₀.blockKey` (both used: `SBKr`
     states the reader at `P₀`); hazard: no two-sided `rfl` across `jIk .. k` fields (s59), compare each to a normal form.
   * then `hcx_trB` gives `hcx`, `hx_trB` gives the accumulator, `LaterHrd.tsOfJ_eq` (`hsrc` via `BatSP.jPkR_lsc` as
     `BatST`'s `hsrc'`, `hnw`, `hθ` from `bdTh`, `hcb` from `claimBatch` at `ws` with `rows = 36`) gives `ts`.
5. **`first` at the block** (unchanged from session 42's item 5): `SBFvB.lfv_fbR (J0B ..) (G0S ..) rfl rfl rfl hm ..
   hacc (tsLB A k (log ++ Rl)) (τ.take 9, 0) hR ..`; `hacc` = `SBAcB.acc_pinB`; `hR` = `SBPrB.blockTs_chains` at `A :=
   bAS A k` (log via `SBLs.b4SSw_log`; chains from `chainsS` at `Pr := aProj s0 A`; `hcx`/`hts` from 4b; `h0` from the
   window chain's head = `cxJ` = the record head's digest, `List.Vector.toList_injective`); `hm` by `decide` on `G0S`;
   then determinism against `pinB_rec`'s `TowVR` (as `SBLc.lcfC`'s `htg` .. `et5'`).
6. Then session 41's items 2–4 (`LaterChainFactsG` twin of `SBLc.lcfC`, `roots` by `SBRqB.rootsP`, `hF`), then
   `SBFin13.lean` (`sealSUV12` with `hF`; no edit to `FinSl12`), post BLOCK LATER READY.

## Session 44 (2026-12-16)

Nothing to merge (`claude/seal-red` @ `269bfa627`, `claude/seal-j7` @ `44209289a` already in). Plan item 4b done in two
files; items 5 and 6 open (plan below).

### Part 4b, first half: `SBTrB.chainsS` with the outer transcript and the fits (`SBTrF`, gate sj7b-g100)

`chainsS` exports `tM.key` only; reading the bind's draws off the run chain needs `tM` itself and the lifted items'
fits, which `chainsS`'s proof has (`rec0_SubT`'s `Fa`, the gate's fifth conjunct) but does not export. `chainsS` cannot
be edited, so **`chainsFS`** is its proof copied with two more conjuncts: `tM = runOps (liftH H) (Tr.newKeyed (liftH H)
cfg.domain (some kR)) ops` (`RunFaJ.frOC_run`, `jOpsOC_run`, `Replay.jcNewOC_run`) and `∀ t ∈ opItems 0 (ops ++ tw),
(NIt.std (some kR) t).Fits (fun _ => false) Lq`. Same premises as `chainsS`. Use `chainsFS` downstream (not `chainsS`).

### Part 4b, second half: the reading at S (`SBRnB`, gate sj7b-g100)

* **`bind_draws`** (generic): an accepted keyed `jcBindBlockOC` draws `|va| + |vh|` weights from `runOps outer (bindOps
  ..)`, giving `(r.2.2, r.1)`;
* **`wd1`**, **`wd1_heads`**: a one-window family with given heads (only to instantiate `BatTk.fstHdr_SAt`, whose
  window family is universally quantified and whose `Z`/`hZ`/`h1ok`/`i0J` conjuncts do not read it);
* **`readS`** (at S, every `Pr`, final pass `vOCSE2`): inputs `chainsFS`'s outputs (`q1`, `hops`, `htw`, `hsnap`, `hr`,
  `htM`, `hfit`), the acceptance `hw` (the `BatMsP.msgPass_S` / `SBAcB.acc_pinB` form), `hkey`, `hkO : cfg.key ≠ some kO`
  (`BatWX.hkeyS` at `kO := cfg.P₀.blockKey`), the run root `hcR`; the rung's free arguments (`hn hnQ mw e kr B a₂ kk xOf
  datB uB gYP labA labH`) generic so that `JkS`'s instantiate them; `pv`, `dfl` only fill `oRC`'s unread fields.
  Conclusions: (1) `sc.2.1.length + sc.2.2.length = 156`; (2) on the run chain's reading `τ` (the exact `chainsFS`
  expression, `toTFK .. (offS kO (cInS cfg) (gOS cfg))`), `(jfJ U hbij (PSk k).G.a hn hnQ mw e kr B (PSk k).wT WS (a₁S
  cfg sJ k) a₂ kk xOf datB uB gYP).childX τ = some (xOf (τ.take (a₁S k)), bdTh U (PSk k).wT r.2.2)`; (3) `(xOfJP
  (PSk k).key labA labH (BW k).hdrLen ((BW k).hdrLen + 10) (clJC prBW (PSk k).key cfg.domain off (BW k).hdrLen)
  (τ.take (a₁S k))).2.2 = acc`; (4) the acceptance's claim values number `156`; (5) `drawFields (liftH H) (runOps ..
  (runOps .. (newKeyed .. cfg.domain cfg.key) (stpsOps (vSJ prBW jo))) (bindOps jo.aRoot jo.hRoot accA accH)) 156 true
  = some (r.2.2, r.1)` (for the determinism of item 5 against `SBPnB.pinB_hand`'s bind).
  Route: `SBLs.b4SSw_run` + `q1` give the `JOut`; `BatOp.vSJ_recS` gives `ops = stpsOps (vSJ prBW jo)`; `RDFz.recA_S`
  (at `RDJp.bi4F`, `Ar := vOCS ..`, `opB := opBk k`, `hop := rfl`) gives the snapshot with the acceptance's values; the
  tower part cancels, so `n = 156` and `bindOps fr sc = towAb1 jo acc` (`List.append_inj`); `SBTc.forest_trace` +
  `BatMsg.liftF_take` + `RungChJ.liftF_full` give `hτ`; `BatTk.fstHdr_SAt` (at `wd1`) gives `Z`, `hZ`, `h1ok`, `i0J`;
  `bind_draws` on `tM` gives `hws`; `SBCxB.hcx_trB` / `hx_trB` conclude.

Hazards met (added to the drafts' notes; worth adding to the lane rules):
* `rw [h] at e` where `h`'s left side is `stpsOps (vSJ pr ((BW k).A.run H))` and `e` also contains other `stpsOps ..`
  terms ran past 32 GiB (kabstract's defeq tries against every `stpsOps` subterm and unfolds `vSJ` at the run): build
  such equations by `Eq.trans` / `congrArg` / `congrArg₂`, and name the other blocks first with `obtain ⟨X, hX⟩ : ∃ X,
  X = .. := ⟨_, rfl⟩` so `rw` only meets free variables.
* `RDJp.prF_vSJ` (stated at `(bi4F ..).jp rfl`) against a term at `(bi4F ..).jp hPF` (hPF = `RDJp.hP_SSwF`) ran past 32
  GiB (the s52 hazard again, through proof irrelevance); use `RDJp.vSJ_congr` with both profiles explicit, and the `S`
  equation as `hSb.trans hSa.symm` of two `rfl`s at `= 23` (a bare `rfl` for `pr1.S = pr2.S` hit max recursion).
* `include hL20 in` is needed when `hL20` is used only in the proof (the error showed as unknown identifier only after
  a `sorry` cut; in the full file it surfaced as a memory kill).

No finding; no premise carries a conclusion; every premise of `readS` is an output of `chainsFS` or a fact the provider
already holds (`hw` from `evLaterG`, the key pins); the constant does not move. Every object is S's (`b4SSw`, `vOCSE2`,
`jSegS`, `WfS`, `offS`, `laterChainR lrV2`, `fHS`); no v1 object.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `b03c653db` | `JRunSoundClosure/SBTrF.lean` | sj7b-g100 PASSED (2,349 source modules; AXIOMS OK 2,265 / 65,467; NONVACUITY OK 1,532; also built root `3eb0df53d` (SBCxB)) | `04499d2f7f44da7b1675b5d39461e01e50ca240bdde39a86bdc4629c9af7a1f8` |
| `7d1852500` | `JRunSoundClosure/SBRnB.lean` | sj7b-g100 (same run) | same |
| `fee11e8a4` | root import of SBTrF, SBRnB | `lake build ZK60Formal` clean (5,697 jobs, sj7b-s44-root); gate builds it next (sj7b-g101) | |

Checks before the gate: three drafts of `readS` were killed at the 32 GiB cap (the two hazards above); the committed form
checks in about 4 s.

## Plan for the next session (block later, continued)

Goal unchanged: `hF : ∀ qa A .. k, SBKlP.BlkFactsSG .. (RedK11.gBKS .. A) k`, then `SBFin13.lean` (`FinSl12.sealSUV12`
with `hF`, no edit to `FinSl12`), then post "BLOCK LATER READY" (remaining binders: `W` and the public premises).

5. **`first` at the block** (new file; generic config, `Pr := aProj s0 A` only at the end; prove generically, then
   instantiate):
   a. `hne` from `SBPnB.pinB_rec` (the record is `stpsOps Zp ++ ..` with `(stpsOps Zp).length = 1199`, so nonempty);
      `SBTrF.chainsFS` at the run root / plan / anchor roots of `SBKr`'s forest (`stT .. cfg.P₀.blockKey`, roots as in
      `SBRqB` / session 42); `SBRnB.readS` on its outputs with `kO := cfg.P₀.blockKey`, `hkO := BatWX.hkeyS cfg sJ`.
   b. `JkS` form of `readS`'s (2): `exact` with `JkS`'s `datLogG` / `uLogG` / `gYlog` filled by unification; if that
      is slow, add a one-sided `rfl` lemma `(JkS .. k).childX = (jfJ .. ).childX` (BatTwF has `R2_S`, `kr_S` in this
      style; never a two-sided `rfl` between two `jIk .. k` fields).
   c. the bind determinism: `SBPnB.pinB_hand` gives `bindBlock (liftH G) Jp.cfg.kOpen (runOps .. (newKeyed ..
      cfg.domain cfg.key) (stpsOps (vSJ prBW jo))) jo.aRoot jo.hRoot accA accH Jp.cfg.allowZero = some (tbP, parentP,
      wsP)`; add a generic `bindBlock_draws` (`TermPrim.jcBindBlockOC_run` then `SBRnB.bind_draws`) to get the
      `drawFields` form at `|accA| + |accH|` draws; with `readS`'s (4) and (5) (and `allowZero = true`,
      `BatSG.jSegS_cfg`) `wsP = r.2.2` (`Option.some.inj`). `acc_pinB` hides `wsP`'s bind, so copy its body
      (about 25 lines) into a twin that also exports `hbdP` and `src = sc` (`runC_S`'s first conjunct
      `mapShieldClaims .. = some sc`).
   d. `hts` by `LaterHrd.tsOfJ_eq (P := (BW k).jp.P)`: `hsrc` = `runC_S`'s first conjunct, `hcb` the `hR` premise
      (`claimBatch (G0S).k (G0S).a.width true [(0, sc.a), (36, sc.h)] r.2.2`; rows `36` checked in session 43),
      `hnw` from `BatSI.towerClaims_len_shield` (= 156), `θ := bdTh U 156 r.2.2`, `hθ := fun _ => rfl` (as `BatST`),
      `hx` = `readS`'s (3) (`(BW k).hdrLen` is `hdrLenS` by `rfl`).
   e. `hR` = `SBPrB.blockTs_chains` at `A := SBKs.bAS .. A k` (its log is `(aProj s0 A).bind (vOCS ..)`'s:
      `SBLs.b4SSw_log`), chains / links / fuel from `chainsFS`, the window guards from `BlkFactsSG`'s antecedents moved
      to the block prover's log (`SBPrB.freshHitQ_pfx`, `FirstCtOrd.noColl_sub`; the window log is the block log ++
      `Rl`), `h0` (header position `0` = the plan digest's absorb: `chainsFS`'s record head and the window chain's
      first item, as `BatMsP.msgPass_S`'s `hm0`), `hcx` from b, `hts` from d.
   f. `SBFvB.lfv_fbR (J0B ..) (G0S ..) rfl rfl rfl hm ..` with `hacc` = the twin of c (`firstBlockReplayR .. src
      (cxJ ..) wsP ..`), `hR` from e, `hm` by `decide` on `G0S`; then the determinism against `pinB_rec`'s `TowVR`
      (as `SBLc.lcfC`'s `htg` .. `et5'`).
6. Then `LaterChainFactsG` at the block (twin of `SBLc.lcfC`), `roots` (`SBRqB.rootsP`), `hF`, `SBFin13.lean`, post
   BLOCK LATER READY.

## Session 45 (2026-12-16)

Nothing to merge (brief: no merges needed). Plan item 5 (`first` at the block) done in three files; item 6 open (plan
below).

### Item 5a: `pinB_rec` with the tower key, the replay and the draws (`SBPnK`, gate sj7b-g101)

`pinB_rec` returns `pk tgt pt gens` without `(PSk k).key = some pk`, the replay at `cxJ .. pk` and the bind's draws,
which its proof holds; `SBAcB.acc_pinB`'s `pk` cannot be tied to `pinB_rec`'s without the key pin. So **`pinB_recK`**
is `pinB_rec`'s proof copied (it cannot be edited) with three more conjuncts at the same `pk`: `(PSk k).key = some pk`;
`firstBlockReplayR lrV2 .. (cxJ .. pk) ws .. = some b2`; `drawFields (liftH G) (runOps (runOps (newKeyed cfg.domain
cfg.key) (stpsOps (vSJ prBW jo))) (bindOps jo.aRoot jo.hRoot accA accH)) (|accA| + |accH|) true = some (ws, tb)`. Also
**`bindBlock_draws`** (generic: `TermPrim.jcBindBlockOC_run` then `SBRnB.bind_draws`). Use `pinB_recK` downstream (not
`pinB_rec`, not `acc_pinB`). (A twin of `acc_pinB` exporting the draws checked but was dropped: not needed.)

### Item 5b: the reader fact `hR` at the block (`SBRtS`, gate sj7b-g101)

**`readB_S`** (at S, config abstract, every `Pr`): inputs the trace `T`, `hw`, `hsc`, `hkey`, the forest (`Ks`,
`hkB : Ks (some blockKey)`, `hkR`, `st hinj hst`, roots `cR cA cP` with `hcR hcP hcA`), a record of block `k` at
`vOCSE2` starting `.absorb "b6b-native-rung-parent" cx.toList :: rest'`, the provider's draws `hdw` (`pinB_recK`'s
form), the window guards `hng hnc` on `((BW k).A.runLog H).2 ++ Rl`, the rung's free arguments, `hU`, and a header
`hdr` with `hdr[0]? = some (absorb lbl cx.toList, d)`. Conclusion: `∀ tgt ts, claimBatch (PSk k).G.k (PSk k).G.a.width
(PSk k).z [(0, sc.a), ((PSk k).G.a.rows, sc.h)] ws = some (tgt, ts) → SBRdB.blockTs U hbij (jfJ .. (a₁S k) a₂ kk
(xOfJP ..) datB uB gYP) (forestJ ..) (toTFK .. (offS blockKey ..)) (BW k).A blockKey 40989 (BW k).jp.P (PSk k).G.k
(PSk k).G.a.width true (log ++ Rl) (hdr, θ) = ts` (`SBFvB.lfv_fbR`'s `hR`). Route: `chainsFS` (record nonempty),
`readS`, `ws = r.2.2` (`hdw` against `readS` (4)(5)), record head ⇒ `cx` = the plan's last digest
(`Op.absorb.inj`, `toList_injective`), `tsOfJ_eq` (`hsrc` by `rfl`: `b4SSw_srcEval`; `hnw` by
`towerClaims_len_shield`; rows `36`, `z = true` by `rfl`), `SBPrB.blockTs_chains` (logs via `SBLs.b4SSw_log`).

### Item 5c: the first rung's values at the block (`SBFbS`, gate sj7b-g101)

* `towStps_hd`, `tw_tr` (generic);
* **`firstB_S`** (at S, every `Pr`): `readB_S`'s inputs (record and draws now from `pinB_recK`: `pk tgt pt gens ws
  tb hacc hdw hT restZ hrecZ`), a reader `J0 : JFirst K μ₀ ν₀ (Fin (PSk k).wT) M₁ M₂ (List (TItem × Dig)) Q₀` with
  `hkr ht hh`, `hdr θ lbl d` with `hdr[0]? = some (absorb lbl (cxJ .. pk).toList, d)`, `m0 w2 mb`: `∃ fv :
  LaterFirstVals J0 (cfg.pubAt sJ).nttLog (PSk k).G.a (PSk k).G.uWords (SBRdB.blockTs .. (log ++ Rl)) (PSk k).G.w2 Lq b2
  H` with `fv.T = firstStartT .. (firstT0 .. (cxJ .. pk)) o.aRoot o.hRoot tgt o.rung.fold.maskSum`, `fv.rounds =
  o.rung.fold.rounds`, `fv.x0`, `fv.tw = fv.t2.absorb .. o.rung.w2Root.toList`, `fv.ptarget = pt`, `fv.gens = gens`,
  `fv.t5 = blockT3 .. fv.t3 pt gens`, label, `fv.z = true`, `fv.xθ = (hdr, θ)`, `m0 w2 mb` (`lfv_fbR` with `hm` from
  `BatSG.jSegS_geo`, then determinism against `TowVR` as `SBLc.lcfC`; `ws' = ws` via `tw_tr`, `bat_len_shield`).

Hazard met: `⟨_, rfl⟩` for `∃ rest, stpsOps (towStps ..) = .absorb .. :: rest` passed the elaborator but hit a
KERNEL deterministic timeout (about 4 min); give the tail explicitly (`(towStps ..).tail`), split the list with an
`unfold; rfl` lemma, then `Link.stpsOps_cons`. Also: `injection` on an `Op.absorb` equation hit maximum recursion;
use `(Op.absorb.inj h).2`.

No finding; no premise carries a conclusion (every new premise is an output of `pinB_recK`, `chainsFS` or the
provider's antecedents, or a public shape fact); the constant does not move. Every object is S's (`b4SSw`, `vOCSE2`,
`jSegS`, `WfS`, `offS`, `laterChainR lrV2`, `fHS`, `lrV2`); no v1 object.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `575bce6d4` | `JRunSoundClosure/SBPnK.lean` | sj7b-g101 PASSED (2,352 source modules; AXIOMS OK 2,268 / 65,479; NONVACUITY OK 1,535; also built root `fee11e8a4` (SBTrF, SBRnB)) | `22fd8fbe8d7568b317f597ac82a7bbed3808a948805d724b8fd44dbfec539ab7` |
| `5d166d112` | `JRunSoundClosure/SBRtS.lean` | sj7b-g101 (same run) | same |
| `5a05b5dc4` | `JRunSoundClosure/SBFbS.lean` | sj7b-g101 (same run) | same |
| `21945dc03` | root import of SBPnK, SBRtS, SBFbS | `lake build ZK60Formal` clean (5,700 jobs, sj7b-s45-root); the next gate (sj7b-g102) builds it | |

## Plan for the next session (block later, continued)

Goal unchanged: `hF : ∀ qa A .. k, SBKlP.BlkFactsSG .. (RedK11.gBKS .. A) k`, then `SBFin13.lean` (`FinSl12.sealSUV12`
with `hF`, no edit to `FinSl12`), then post "BLOCK LATER READY" (remaining binders: `W` and the public premises).
Item 5 is DONE (`SBPnK.pinB_recK`, `SBRtS.readB_S`, `SBFbS.firstB_S`). Prove generically in `Pr` (and the config),
instantiate at `aProj s0 A` last.

6a. **`LaterChainFactsG` at the block** (new file, twin of `SBLc.lcfC`, at S, every `Pr`): inputs `pinB_recK`'s
   outputs (`Zp := towStps (PSk k) o (cxJ .. pk) tgt pt gens`: `|Zp| = 581`, `|stpsOps Zp| = 1199`, `StpOK (WfS ..
   (c + offS kOpen ..)) 0 Zp`, `b2.tr = runOps (newKeyed firstOpeningProfile (some kOpen)) (stpsOps Zp)`, `b3.tr`, `bB.tr`,
   the record `stpsOps Zp ++ (lStps W2 .. ++ (lStps W3 .. ++ bStps ..))`) and `firstB_S`'s `fv` with its facts, called at
   `hdr := pre.take 9`, `θ := fun _ => 0`.
   * check first that `SBKw.WfL cfg` (the block reader rule, `xFB`) is the rule of `pinB_recK`'s `StpOK` at the key
     offset (`WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)` at `c + offS kOpen ..`); state the window facts at
     `SBKlP`'s objects: `off := offS cfg.P₀.blockKey (cInS) (gOS)`, `kB = kk = some cfg.P₀.blockKey` (`(cfg.pubAt
     sJ).blockKey = cfg.P₀.blockKey` is `KeyTailS.pubAt_blockKey`, `rfl`);
   * `pre := (opTrace (liftH G) (newKeyed firstOpeningProfile (some kOpen)) (stpsOps Zp)).map (keyE kk offK)`, `K2/K3/KB`
     from `b2.tr`/`b3.tr`/`bB.tr`, `ZZ := []`, `hτR` by `rfl`;
   * `hpre`: `SBStB.tRem_pre`; `hok2/hok3/hokB`: `SBStB.stpOK_blk` then `stpOK_cut4` (`t0 = newKeyed ..`, counter `0`);
     lengths `ha2 .. haP`: `pre.length = 1199`, `SBOf.rsL_cnt`, `lt3_len`, `lStps_cnt`, `unfold SBKs.b2aB ..; omega`;
     `ha2F`: `J0B.a₂ = 10`;
   * `hrd`: `SBHrB.fL_readAll_JB` with lcfC's `hrd` cut (`hd` = `towPre`'s 9 absorbs and the target absorb, `es`, `ins`,
     `bat` from `s2`/`t3Stps`/`batStps`), values from `firstB_S`'s facts (`fv.T`, `fv.rounds`, `fv.tw`, `fv.ptarget = pt`,
     `fv.gens = gens`, `fv.t5`), as lcfC's `et1 .. et5'`;
   * `hcx`: `SBXn.childXH_some 9 (SBKw.WfL cfg)` (`tRem` of `towPre`'s 9 absorbs is `some 0`), with `fv.xθ = (pre.take
     9, 0)`; `firstB_S`'s `hh0` at `pre.take 9`: the first item of `opTrace` of `stpsOps Zp` is the parent's absorb
     (`SBFbS.towStps_hd`), mapped by `keyE kk offK` (gives `lbl`, `d`);
   * `hτC`: `SBLhS.chainL_S` with `pinB_recK`'s record, then `Block.opTrace_append` at `b3.tr`, `bB.tr`; `hgd`:
     `BatGL.relE_of` with `SBLhB.items_lift`.
6b. **`roots`**: `SBRqB.rootsP laterV2 .. hfirst hw2 hlat hPin` (`hfirst`: `SBVl.firstDecodeR_w2`; `hw2`, `hlat`: `rfl`).
6c. **`hF`**: in `BlkFactsSG`: the trace `BatXIn.trGS_of`, `hw` from `evLaterG` (`obtain ⟨bga, rs, acc, hw, -⟩`;
   `jcAtH (jb4At ..)` is defeq to `{ (BWS k).jp with first := fHS .. }`, as `BatHbX`), `sc` from `RDRc.runC_S`,
   `pinB_recK` (`nttB k = 21 = (cfg.pubAt sJ0).nttLog`: `FinalCSJ2.nL_pin`, `rfl`), `firstB_S` at `J0 := SBKr.J0B .. A
   k` (`hkr ht hh` by `rfl`), the claim reader `SBKr.tsLB A k (log ++ Rl)` against `readB_S`'s `blockTs (jfJ ..)`:
   `JkS` = `jfJLG` = `jfJ` at `datLogG`/`uLogG`/`gYlog`, `a₂S`, `kk = some kOpen`, `labA labH` of `jIk`; if `exact` is
   slow, add one-sided `rfl` lemmas (no two-sided `rfl` across `jIk .. k` fields); `bAS A k` is `(BWS k).A` (abbrev);
   the forest `FS` (`stT ..`) with its run / plan / anchor indices (as `SBRqB`, session 42); the window guards from
   `BlkFactsSG`'s antecedents via `hRl` (window log = `(BWS k).A` log `++ Rl`; `runF .. (runP ..)` against `.bind`).
6d. `SBFin13.lean`, post BLOCK LATER READY.

## Session 46 (2026-12-16)

Nothing to merge (brief: no merges needed). The two checks of session 45's plan, then plan items 6a to 6d, all done in
three files. **`hF` is discharged; `FinSl12.sealSUV12` is instantiated without it (`SBFin13`).**

Checks before 6a (both pass, no finding):
1. `SBKw.WfL cfg` is the abbrev `WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)`, the rule of `pinB_recK`'s
   `StpOK` and of `SBStB.stpOK_blk`; the key offset `offS (PSk k).kOpen .. (some (PSk k).kOpen)` is `SBKlP`'s
   `offS cfg.P₀.blockKey ..` at `kk = some cfg.P₀.blockKey` (`jSegS`'s `kOpen` is `(cfg.pubAt sJ).blockKey`,
   `KeyTailS.pubAt_blockKey` by `rfl`); `towerDom` is `ascii firstOpeningProfile` (def).
2. `JkS .. k` unfolds (abbrevs `JkS`, `jIk`, def `jfJLG`) to `jfJ` at `datLogG` / `uLogG` / `gYlog`, `a₂S`, `some
   kOpen`, `Block.labA`/`labH`: `firstB_S`'s free arguments are filled by unification against an explicit expected
   type `∃ fv : LaterFirstVals (J0B .. A k) (nttB k) (sB k) (mwB k) (tsLB .. A k (log ++ Rl)) w2V Lq b2 G, _`; it
   checks in seconds (no one-sided `rfl` lemma needed).

### 6a: the later chain's facts at the block (`SBLcF`, gate sj7b-g102)

* generic: `lStps_eq`, **`fstT_eq`** (`firstStartT (firstT0 ..)` is the tower start after `towPre`, target, mask sum),
  **`s2_run`**, **`pre_hd`** / `pre_hdZ` (the keyed trace of `towStps` starts with an absorb of `cx`), `tow_vals`,
  `kr_of_n2J`, `len_flat2`, **`towStps_cnt`** (`17 + 2·|rounds| + 2·|gens|`), **`hrdB`** (`hrd` at `SBKr.jfJB` on the
  tower record's trace, via `BatTwA.towT_split` / `towCut` and `SBHrB.fL_readAll_JB`);
* at S: **`chainGd_S`** (`hgd`: on `chainL_S`'s premises every chain entry is a one-key item under the block key;
  `SBLhB.rungHdG_exact`, `items_lift`, `BatGL.relE_of`), **`lcfB`** (`LaterChainFactsG` at the block: `xF :=
  childXH 9 (WfL ..)`, reader `jfJB .. (WfL ..) 9 10 (some P₀.blockKey) ..`, S's forest/steps, offsets
  `SolLatHeadsS.a2`, `SBKs.b2aB .. aPB`, any window whose root is the tower root and whose heads are `laterHeads k`;
  inputs: `pinB_recK`'s outputs, `pin_lens`' counts, `fv` with `firstB_S`'s values). Every `hτC`/`hgd` object is
  the final pass `vOCSE2` at the window's own root and heads.

### 6b, 6c: roots and `hF` (`SBHfB`, gate sj7b-g102)

* **`hF_B`** (at S, every `A`, `k`): `SBKlP.BlkFactsSG .. (SBKr reader) (RedK11.gBKS .. A) k`. Route: trace
  `BatXIn.trGS_of`; `hw` from `evLaterG`; `sc`, `n2J` from `RDRc.runC_S`; `SBPnK.pinB_recK`; `SBOf.pin_lens`;
  `firstB_S` at `J0B` (header = the window chain's first nine entries, `θ = 0`, guards moved by `hRl`); window root
  and heads from `BatHcG.hwL_FG` at `gBKS` (`hkw := rfl`), the window passed as `wdB ..` (its root/heads are
  `wdJT`'s by defeq; `wdJT` itself does NOT unify with `BlkFactsSG`'s `wdB`); `lcfB`; roots `SBRqB.rootsP` (`hfirst`
  `SBVl.firstDecodeR_w2`, `hw2`, `hlat` by `rfl`).
* **`hF_all`**: `hF_B` in the binder form of `SBKlP.ksJ7WPL` / `FinSl12.sealSUV12` (also GPT Sol's
  `SolSealB1J.jDeployedSUV_productionReadyL12_b1`, same binder).
* Premises: `hp`, `hdom`, `hL64`, `h64`, `hU`, `hbij`, `hK`, `h0` only, all already public binders of `sealSUV12`.

### 6d: the seal without `hF` (`SBFin13`, gate sj7b-g102)

**`sealSUV13`** / **`jDeployedSUV_productionReadyL13`**: `FinSl12.sealSUV12` (unedited) with `hF :=
SBHfB.hF_all ..`. Remaining binders: the public premises (`hp`, `hL64`, `h64`, `hU`, `hbij`, `hK`, `hdom`,
`hWeights`, `hIn`, `hOut`, `dBase rJ tJ rB tB`, `hPV`, `hVV`, `hEF`, `hPv`, `hnI`, `h0`, `hio`, `hRValid`, `hPins`;
satisfiable together: `FinSl10.pubSatAdm`) and the privacy witness `W`.

No finding; no premise carries a conclusion; the constant does not move. Every object is S's (`b4SSw`, `vOCSE2`,
`aProj s0 A`, `gBKS`, `jSegS`, `WfS`, `offS`, `laterChainR lrV2`, `fHS`); no v1 object.

| Commit | Files | Gate | Gate output SHA-256 |
|---|---|---|---|
| `f6ac32f03` | `JRunSoundClosure/SBLcF.lean` | sj7b-g102 PASSED (2,355 source modules; AXIOMS OK 2,271 / 65,502; NONVACUITY OK 1,538; also built root `21945dc03` (SBPnK, SBRtS, SBFbS)) | `7b8c01c1520d3aedf71e569eba8733b6bcddc7b4b088057650e82ba9089ae323` |
| `a70b6a83f` | `JRunSoundClosure/SBHfB.lean` | sj7b-g102 (same run) | same |
| `ee65b08de` | `JRunSoundClosure/SBFin13.lean` | sj7b-g102 (same run) | same |
| `929f0d391` | root import of SBLcF, SBHfB, SBFin13 | `lake build ZK60Formal` clean (5,703 jobs, sj7b-s46-root); the next gate builds it | |

Checks before the gate: every draft checked in seconds (peak about 4.3 GiB); no memory hazard met. Note for later
lanes: a window built as `wdJT ..` does not unify with `BlkFactsSG`'s `wdB ..` at the structure level; pass the `wdB`
window and use `hwL_FG`'s `root_eq` / `heads_eq` (defeq on those fields).

## Plan for the next session

The J7b lane's plan is complete: BLOCK LATER READY. Remaining for statement 1 (outside this lane): the privacy
witness `W` (and, for the combined seal, GPT Sol's `SolSealB1J.jDeployedSUV_productionReadyL12_b1` takes `hF` by the
same binder, so `SBHfB.hF_all ..` plugs in directly). Root `929f0d391` builds in the next gate of this worktree.
