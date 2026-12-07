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
