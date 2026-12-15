/-
Route (b1), D110: honesty proofs for the deployed trace driver (`emitInJT`, `emitBlkJT`, `emitOutJT`, `driveJT`,
`pTraceT`) and step-wise trace extraction (`runTraceT_steps`) feeding the final receipt verifier honesty (`B1VerifyH`).

* `lrV2OC_colLeaf_len`, `planeTreeOC_eq_tableTreeOC`, `jointCommitOC_some`: the D109 leaf query count (`cL = 1`),
  exact OC equality between `pPlaneOC` and `tableTreeOC` on the token table, and source-tree extraction from `startT`;
* `honest_encodeInJT_four`, `honest_encodeJOutT_three`: byte-level splitting of `encStage` under
  `validateStageWireShape`, discharging `honest_groupPackT` and `honest_encodeJOutT`;
* `openMAHT_ok_meta`, `incStageT_ok_meta`, `blockStageT_ok_meta`, `outcStageT_ok_meta`: `PcsColOk` and stored-tree
  extraction from the three stage twins;
* `honest_emitInJT`, `honest_emitBlkJT`, `honest_emitOutJT`, **`honest_driveJT`**, **`honest_pTraceT`**;
* `runTraceT_steps`: when `(runTraceT stepsT ...).run G` produces a completed trace (`publicView = .ok frames`), every
  scheduled step succeeded at a prefix of the final log and recorded its `TraceI` entry.

Fixture: `lrV2OC` on a 1-word column at `L = 64` asks 1 query (`lrV2OC_colLeaf_len`); failure control: an 8-word
column (`32 + 64 = 96 > 64`) asks 0 queries at `L = 64`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1EmitH
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TopT
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledPremises
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData
import ZK60Formal.Lib.SegmentRun.JHonest.BlkEncodeRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1DriveH

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (JFrame)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role JointGeo JointCfg Shp SiteJ)
open ZK60.HonestOpen (Table MTable mTab mCol mCol_length mCol_canon ofMO ofOZ toMO_ofMO toOZ_ofOZ)
open ZK60.HonestShield (shdP_epTable)
open ZK60.ProtocolClassify (shdP_cin EpxSalt shdP_U shdP_hbij)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (sourceRowsOkWith physicalRows encodeCoeffRow)
open private vget wantMask from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible Draws)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner FinalOut)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk validate_shape)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInWireGeomOk jInWirePrefix jInStageGeom)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutWireGeomOk jOutWirePrefix jOutColumnsLimit jOutStageGeom
  shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open private nativeTake rdRecord rdPosition rdPosition_enc nativeDig nativeDig_enc
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap hq hq_queries queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC lrV2OC readRoot readPath)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitRowsWithOC commitRowsOC commitSourceOC commitJointSourceOC
  jointCommitOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC pcsProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (planeLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incHeadOps incShape tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps outShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre ejPre)
open ZK60.Lib.SegmentRun.JPrivacy.QLJInst (jIncARows jIncHRows jTokRows jOutARows jOutHRows jPinned)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (pPlaneOC pPlaneOC_eq instS sampleD topEpTable_hdr tokShape_shieldConfigR
  stageTag_shieldConfigR fromAdmissible_token jInstallFullSaltedDrawsS_token)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (MaskColOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (PcsColOk maskProveOC_cols_ok pcsProveOC_cols_ok)
open ZK60.Lib.SegmentRun.JPrivacy.B1FrontTab (tabPayB)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt leafCnt_v2)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo honest_produceJointTowerT)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (OpenMAHI pcsStoredT openMAHT)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI incStageT honest_incStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI blockStageT honest_blockStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI outcStageT honest_outcStageT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Emit (GrpInfo InEmitI BlkEmitI OutEmitI inGrpInfo outGrpInfo groupPackT writeGroupsT
  encodeInJT encodeBlockJT packOutT encodeJOutT emitJInT emitBlockT finishJointT emitJOutT
  run_reaskOnly rlog_reaskOnly rlog_groupPackT rlog_encodeInJT rlog_encodeBlockJT rlog_encodeJOutT)
open ZK60.Lib.SegmentRun.JPrivacy.B1EmitH (PosStored honest_encodeBlockJT honest_groupPackT honest_packOutT
  honest_encodeJOutT honest_emitJInT honest_emitBlockT honest_emitJOutT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Drive (TraceI schedStepT runTraceT honest_schedStepT honest_runTraceT planStepT
  driveT attachT emitInJT emitBlkJT emitOutJT driveJT startT honest_startT traceT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TopT (pTraceT pTraceT_eq)

private abbrev bG (C : NativeConfig) := TowerBackend.blockFirstGeometry C.blockKey C.nttLog

private theorem b1dh_honest_bind {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

/-! ## 1. D109 leaf counts, exact token tree equality, `jointCommitOC`, and deployed shapes -/

section Base

/-- **J v2 (D109)**: `colLeafOC lrV2OC` asks 1 query whenever the salted column bytes fit in `L`. -/
theorem lrV2OC_colLeaf_len {L : ℕ} (G : QB L → Dig) (tag : MTag) (col : List Fp) (salt : Dig)
    (hfit : 32 + 8 * col.length ≤ L) :
    (OC.queries G (colLeafOC (lrV2OC (L := L)) tag col salt)).length = 1 := by
  unfold colLeafOC lrV2OC
  dsimp only
  have hl : (salt.toList ++ colBytes col).length ≤ L := by
    rw [List.length_append, List.Vector.toList_length, colBytes_length]
    omega
  rw [hq_queries]
  simp only [hl, ↓reduceDIte, List.length_singleton]

private theorem ocMap_congr {I O α β : Type} (f g : α → OC I O β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → ocMap f xs = ocMap g xs
  | [], _ => rfl
  | x :: xs, h => by
      simp only [ocMap, h x List.mem_cons_self]
      congr 1; funext y
      rw [ocMap_congr f g xs (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- **Exact `OC` equality** between `pPlaneOC` and `tableTreeOC lrV2OC` on the deployed input plane (both `.run` and
`OC.queries` coincide at offset `0`). -/
theorem planeTreeOC_eq_tableTreeOC {Hdr : Type} (L : ℕ) (h64 : 64 ≤ L) (tag : MTag)
    (hrS : 32 + 8 * (shdP_cin Hdr tag).R ≤ L) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    pPlaneOC (shdP_cin Hdr tag) L h64 hrS x r =
      tableTreeOC (lrV2OC (L := L)) tag 11 (shdP_epTable (Hdr := Hdr) tag x r) := by
  rw [pPlaneOC_eq]
  unfold planeTreeOC tableTreeOC
  rw [QLStart.shdP_cin_depth, QLTokTree.shdP_cin_tag]
  congr 1
  refine ocMap_congr _ _ _ fun i hi => ?_
  have hi' : i < 2 ^ 11 := List.mem_range.mp hi
  unfold planeLeafOC colLeafOC lrV2OC hq ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC
  dsimp only
  rw [dite_eq_left (show i < (shdP_cin Hdr tag).N from hi')]
  have hc : (shdP_epTable (Hdr := Hdr) tag x r).cols i = ((shdP_cin Hdr tag).column x r ⟨i, hi'⟩).1 := by
    simp only [shdP_epTable, dite_eq_left hi']
  have hs : (shdP_epTable (Hdr := Hdr) tag x r).salts i = r.salts ⟨i, hi'⟩ := by
    simp only [shdP_epTable, dite_eq_left hi']
  have hl : ((r.salts ⟨i, hi'⟩).toList ++ colBytes ((shdP_cin Hdr tag).column x r ⟨i, hi'⟩).1).length ≤ L := by
    rw [ZK60.Exec.saltColBytes_length, ((shdP_cin Hdr tag).column x r ⟨i, hi'⟩).2]
    exact hrS
  rw [hc, hs, dite_eq_left hl]
  exact congrArg (fun q => OC.ask q OC.ret) (Prod.ext rfl (Subtype.ext rfl))

/-- Extract the stored source tree, row count, and exact query list from an accepting `jointCommitOC`. -/
theorem jointCommitOC_some {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (C : NativeConfig)
    (coin : TowerBackend.JointSample) (words : List Fp) (src : Committed)
    (h : (jointCommitOC lo C.towerTags C.jointKey C.nttLog coin words).run G = some src) :
    src.oracle.tree =
      (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
        (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts).run G ∧
    src.oracle.rows.length = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes ∧
    OC.queries G (jointCommitOC lo C.towerTags C.jointKey C.nttLog coin words) =
      OC.queries G (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
        (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts) := by
  have hcs := B1Suffix.commitSourceOC_some lo G C.towerTags
    (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src
    ⟨words.map Fp2.fromBase, coin.sourcePads.map Fp2.fromBase, coin.sourceU⟩ coin.sourceSalt src h
  exact ⟨hcs.2.1, hcs.2.2.2, hcs.1⟩

private theorem readPath_tableTreeOC_len {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig)
    (tag : MTag) (d : ℕ) (T : Table) (j : ℕ) :
    (readPath zeroDig ((tableTreeOC lo tag d T).run G) j).length = d := by
  rw [QLOpen.tableTreeOC_run]
  exact B1EpReask.readPath_length _ zeroDig d _ j

private theorem maskProveOC_path_len {L : ℕ} {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig) (lv : List (Array Dig))
    (M : MTable) (S d : ℕ) (fs : List Exec.MaskFunctional) (t : Tr)
    (hlv : ∀ j, (readPath zeroDig lv j).length = d) :
    ∀ y ∈ ((maskProveOC U hbij (rootFp 9) (rootFp 12) lv M S fs t).run G).1.columns, y.2.2.2.length = d := by
  intro y hy
  unfold maskProveOC at hy
  simp only [OC.run_bind, OC.run, List.mem_map] at hy
  obtain ⟨j, _, rfl⟩ := hy
  exact hlv j

/-- Convert `MaskColOk` from `maskProveOC_cols_ok` into `PcsColOk 12` for `B1EmitH`. -/
theorem maskProveOC_pcsColOk {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (G : QB L → Dig) (tag : MTag)
    (M : MTable) (S : ℕ) (fs : List Exec.MaskFunctional) (t : Tr) :
    ∀ x ∈ (ofMO ((maskProveOC U hbij (rootFp 9) (rootFp 12)
        ((tableTreeOC lo tag 12 (mTab S (cosetPt (rootFp 12)) M)).run G) M S fs t).run G).1).columns,
      PcsColOk 12 (mTab S (cosetPt (rootFp 12)) M) ((tableTreeOC lo tag 12 (mTab S (cosetPt (rootFp 12)) M)).run G)
        (x.j, x.col, x.salt, x.path) := by
  intro x hx
  have hmo := maskProveOC_cols_ok lo U hbij G tag M S fs t
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hmc := hmo y hy
  have hlen : y.2.2.2.length = 12 :=
    maskProveOC_path_len U hbij G _ M S 12 fs t
      (readPath_tableTreeOC_len lo G tag 12 (mTab S (cosetPt (rootFp 12)) M)) y hy
  exact ⟨hmc.1, hmc.2.1, hmc.2.2.1, hlen, fun u hu => hmc.2.2.2 u (hlen ▸ hu)⟩

private theorem incLay_ns (I : IncPub) (b : ℕ) : (incLay I b).ns = 4 := rfl
private theorem incLay_mRows (I : IncPub) (b : ℕ) : (incLay I b).mRows = 2 * 4 + 4 := rfl
private theorem incLay_logN (I : IncPub) (b : ℕ) : (incLay I b).logN = I.lt := rfl
private theorem outcLay_ns (O : OutcPub) (b : ℕ) : (outcLay O b).ns = 8 := rfl
private theorem outcLay_mRows (O : OutcPub) (b : ℕ) : (outcLay O b).mRows = 2 * 8 + 4 := rfl
private theorem outcLay_logN (O : OutcPub) (b : ℕ) : (outcLay O b).logN = O.lt := rfl
private theorem jInStageGeom_mRows (V : IncV) : (jInStageGeom V).g.mRows = V.lay.mRows := rfl
private theorem jInStageGeom_aRows (V : IncV) : (jInStageGeom V).g.aRows = V.lay.aRows := rfl
private theorem jInStageGeom_hRows (V : IncV) : (jInStageGeom V).g.hRows = V.lay.hRows := rfl
private theorem jInStageGeom_maskPath (V : IncV) : (jInStageGeom V).g.maskPath = 12 := rfl
private theorem jInStageGeom_blk_path (V : IncV) : (jInStageGeom V).g.blk.path = V.blk.path := rfl
private theorem jOutStageGeom_mRows (O : OutcPub) (b : ℕ) (d : Dim) :
    (jOutStageGeom O b d).g.mRows = (outcLay O b).mRows := rfl
private theorem jOutStageGeom_aRows (O : OutcPub) (b : ℕ) (d : Dim) :
    (jOutStageGeom O b d).g.aRows = (outcLay O b).aRows := rfl
private theorem jOutStageGeom_hRows (O : OutcPub) (b : ℕ) (d : Dim) :
    (jOutStageGeom O b d).g.hRows = (outcLay O b).hRows := rfl
private theorem jOutStageGeom_maskPath (O : OutcPub) (b : ℕ) (d : Dim) :
    (jOutStageGeom O b d).g.maskPath = 12 := rfl
private theorem jOutStageGeom_blk_path (O : OutcPub) (b : ℕ) (d : Dim) :
    (jOutStageGeom O b d).g.blk.path = d.path := rfl

/-- Deployed configuration constants at `shieldConfigR lrV2 P` for IN-C, blocks, OUT-C, and joint attachment. -/
theorem shield_inc_consts (P : ShieldInstance) :
    let C := shieldConfigR lrV2 P
    4 = C.input.lay.ns ∧
    (incShape C).logN = C.input.lay.logN ∧
    (incShape C).depth = C.input.lay.logN + 2 ∧
    (incShape C).checks = 256 ∧
    (tokShape C).logN = C.input.pub.epLogN ∧
    (tokShape C).depth = C.input.pub.epLogN + 3 ∧
    (tokShape C).checks = 256 ∧
    C.input.geo.epDataRows + epMaskRows = C.input.geo.epRows ∧
    (incShape C).depth = 14 ∧
    (tokShape C).depth = 11 ∧
    C.input.lay.aRows = 41 ∧
    C.input.lay.hRows = 76 ∧
    C.input.geo.epRows = 6 ∧
    (jInStageGeom C.input).g.mRows = 2 * 4 + 4 ∧
    (jInStageGeom C.input).g.maskPath = 12 ∧
    (jInStageGeom C.input).g.blk.path = 14 ∧
    (jInStageGeom C.input).g.aRows = 41 ∧
    (jInStageGeom C.input).g.hRows = 76 := by
  intro C
  have hnums := ZK60.ProtocolClassify.shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  have h1 : C.input.lay.aRows = 41 := hnums.1
  have h2 : C.input.lay.hRows = 76 := hnums.2.1
  have hns : C.input.lay.ns = 4 := incLay_ns _ _
  have hm : C.input.lay.mRows = 2 * 4 + 4 := incLay_mRows _ _
  have hln : C.input.lay.logN = 12 := incLay_logN _ _
  have htokLog : C.input.pub.epLogN = 8 := rfl
  have hblkP : C.input.blk.path = 14 := rfl
  have hedP : C.input.ed.path = 11 := rfl
  have hincL : (incShape C).logN = 12 := rfl
  have hincD : (incShape C).depth = 14 := rfl
  have htokD : (tokShape C).depth = 11 := rfl
  exact ⟨hns.symm, hincL.trans hln.symm, by rw [hincD, hln], rfl,
    rfl, by rw [htokD, htokLog], rfl, rfl, hincD, htokD, h1, h2, rfl,
    (jInStageGeom_mRows C.input).trans hm, jInStageGeom_maskPath C.input,
    (jInStageGeom_blk_path C.input).trans hblkP,
    (jInStageGeom_aRows C.input).trans h1,
    (jInStageGeom_hRows C.input).trans h2⟩

theorem shield_out_consts (P : ShieldInstance) :
    let C := shieldConfigR lrV2 P
    8 = C.output.lay.ns ∧
    (outShape C).logN = C.output.lay.logN ∧
    (outShape C).depth = C.output.lay.logN + 2 ∧
    (outShape C).checks = 256 ∧
    (outShape C).depth = 14 ∧
    C.output.lay.aRows = 76 ∧
    C.output.lay.hRows = 38 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.mRows = 2 * 8 + 4 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.maskPath = 12 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.blk.path = 14 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.aRows = 76 ∧
    (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk).g.hRows = 38 := by
  intro C
  have h1 : C.output.lay.aRows = 76 := by
    change (outcLay (ZK60.ProtocolClassify.rcVerdict (ZK60.ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).aRows = 76
    rw [ZK60.ProtocolClassify.rc_outcLay_verdict]
    exact (ZK60.ProtocolClassify.shdP_outcLay_nums P.statement P.weightsDigest).1
  have h2 : C.output.lay.hRows = 38 := by
    change (outcLay (ZK60.ProtocolClassify.rcVerdict (ZK60.ProtocolClassify.shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).hRows = 38
    rw [ZK60.ProtocolClassify.rc_outcLay_verdict]
    exact (ZK60.ProtocolClassify.shdP_outcLay_nums P.statement P.weightsDigest).2.1
  have hns : C.output.lay.ns = 8 := outcLay_ns _ _
  have hm : C.output.lay.mRows = 2 * 8 + 4 := outcLay_mRows _ _
  have hln : C.output.lay.logN = 12 := outcLay_logN _ _
  have hblkP : C.output.blk.path = 14 := rfl
  have houtL : (outShape C).logN = 12 := rfl
  have houtD : (outShape C).depth = 14 := rfl
  exact ⟨hns.symm, houtL.trans hln.symm, by rw [houtD, hln], rfl, houtD, h1, h2,
    (jOutStageGeom_mRows _ _ _).trans hm, jOutStageGeom_maskPath _ _ _,
    (jOutStageGeom_blk_path _ _ _).trans hblkP,
    (jOutStageGeom_aRows _ _ _).trans h1,
    (jOutStageGeom_hRows _ _ _).trans h2⟩

theorem shield_blk_consts (P : ShieldInstance) (k : Fin blocks) :
    let C := shieldConfigR lrV2 P
    (bG C).a.lanes ≤ 100000 ∧
    (bG C).h.lanes ≤ 100000 ∧
    (bG C).w2.lanes ≤ 100000 ∧
    (ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w3.lanes ≤ 100000 ∧
    (ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w4.lanes ≤ 100000 ∧
    ((ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w4.withRole .baseMask).lanes ≤ 100000 ∧
    (ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w2.codeLog ≤ 64 ∧
    (ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w3.codeLog ≤ 64 ∧
    (ZK60.J.Blk.jCfgV2 C.blockKey C.nttLog).later.w4.codeLog ≤ 64 ∧
    (maskColumns (C.middle k).geom).depth = 12 ∧
    (maskColumns (C.middle k).geom).rows = 2 * 23 + 4 := by
  refine ⟨show ZK60.J.Blk.shpAV2.lanes ≤ 100000 by decide,
    show ZK60.J.Blk.shpHV2.lanes ≤ 100000 by decide,
    show ZK60.J.Blk.laterV2.w2.lanes ≤ 100000 by decide,
    show ZK60.J.Blk.laterV2.w3.lanes ≤ 100000 by decide,
    show ZK60.J.Blk.laterV2.w4.lanes ≤ 100000 by decide,
    show (ZK60.J.Blk.laterV2.w4.withRole .baseMask).lanes ≤ 100000 by decide,
    show ZK60.J.Blk.laterV2.w2.codeLog ≤ 64 by decide,
    show ZK60.J.Blk.laterV2.w3.codeLog ≤ 64 by decide,
    show ZK60.J.Blk.laterV2.w4.codeLog ≤ 64 by decide, ?_, ?_⟩
  · unfold maskColumns; dsimp only [shieldConfigR]
    rw [BlkEncodeRJ.jPkR_geom]
    rfl
  · unfold maskColumns; dsimp only [shieldConfigR]
    rw [BlkEncodeRJ.jPkR_geom]
    rfl

theorem shield_joint_consts (P : ShieldInstance) :
    let C := shieldConfigR lrV2 P
    let JC := InstalledProducer.attachmentCfg C.jointKey C.nttLog
    JC.geo.src.lanes ≤ 100000 ∧
    JC.geo.later.w2.lanes ≤ 100000 ∧
    JC.geo.later.w3.lanes ≤ 100000 ∧
    JC.geo.later.w4.lanes ≤ 100000 ∧
    (JC.geo.later.w4.withRole .baseMask).lanes ≤ 100000 ∧
    JC.geo.src.codeLog ≤ 64 ∧
    JC.geo.later.w2.codeLog ≤ 64 ∧
    JC.geo.later.w3.codeLog ≤ 64 ∧
    JC.geo.later.w4.codeLog ≤ 64 :=
  ⟨show shield3bOutJointGeo.src.lanes ≤ 100000 by decide,
   show shield3bOutJointGeo.later.w2.lanes ≤ 100000 by decide,
   show shield3bOutJointGeo.later.w3.lanes ≤ 100000 by decide,
   show shield3bOutJointGeo.later.w4.lanes ≤ 100000 by decide,
   show (shield3bOutJointGeo.later.w4.withRole .baseMask).lanes ≤ 100000 by decide,
   show shield3bOutJointGeo.src.codeLog ≤ 64 by decide,
   show shield3bOutJointGeo.later.w2.codeLog ≤ 64 by decide,
   show shield3bOutJointGeo.later.w3.codeLog ≤ 64 by decide,
   show shield3bOutJointGeo.later.w4.codeLog ≤ 64 by decide⟩

end Base

/-! ## 2. Byte-level splitting of `encStage` for `encodeInJT` and `encodeJOutT` -/

section StageSplit

private theorem jTake_append_dh {n : ℕ} (l r : List UInt8) (h : l.length = n) :
    jTake n (l ++ r) = .ok (l, r) := by
  subst h; simp [jTake]

private theorem nativeTake_append_dh {n : ℕ} (l r : List UInt8) (h : l.length = n) :
    nativeTake n (l ++ r) = .ok (l, r) := by
  unfold nativeTake
  rw [Block.rdBytes_enc l r n h]

private theorem flatMap_const_len_dh {α β : Type} (f : α → List β) (k : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
      omega

private theorem encFp2s_len_dh (v : List Fp2) : (encFp2s v).length = v.length * 16 :=
  flatMap_const_len_dh Fp2.toBytes 16 v (fun x _ => Block.fp2_toBytes_length x)

private theorem encCol_len_dh (c : Block.Column) (rows depth : ℕ)
    (hr : c.col.length = rows) (hp : c.path.length = depth) :
    (encColumn c).length = 8 + (rows * 8 + 32) + 32 * depth := by
  have h1 : (c.col.flatMap Fp.toBytes).length = rows * 8 := by
    rw [← hr]
    exact flatMap_const_len_dh Fp.toBytes 8 c.col (fun x _ => by simp [Fp.toBytes, le64_length])
  have h2 : (c.path.flatMap (fun d => d.toList)).length = depth * 32 := by
    rw [← hp]
    exact flatMap_const_len_dh (fun d : Dig => d.toList) 32 c.path (fun d _ => d.2)
  have hs : c.salt.toList.length = 32 := c.salt.2
  simp only [encColumn, List.length_append, le64_length, h1, h2, hs]
  omega

private theorem encSlots_len_dh :
    ∀ (ps : List SlotProof) (ss : List (ℕ × ℕ × ℕ)) (ts : List ℕ),
      ps.length = ss.length → ss.length = ts.length →
      (∀ (i : ℕ) (p : SlotProof) (s : ℕ × ℕ × ℕ) (t : ℕ), ps[i]? = some p → ss[i]? = some s →
        ts[i]? = some t → p.rounds.length = s.1 + s.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.2.2 + 1) ∧ p.terms.length = t) →
      (ps.flatMap encSlot).length = ((ss.zip ts).map Block.slotLen).sum
  | [], [], [], _, _, _ => rfl
  | p :: ps, s :: ss, t :: ts, h1, h2, h => by
      have h0 := h 0 p s t rfl rfl rfl
      have hr : (p.rounds.flatMap encFp2s).length = (s.1 + s.2.1) * ((s.2.2 + 1) * 16) := by
        rw [← h0.1]
        exact flatMap_const_len_dh encFp2s ((s.2.2 + 1) * 16) p.rounds (fun r hr' => by rw [encFp2s_len_dh, h0.2.1 r hr'])
      have ht : (encFp2s p.terms).length = t * 16 := by rw [encFp2s_len_dh, h0.2.2]
      have hslot : (encSlot p).length = Block.slotLen (s, t) := by
        simp only [encSlot, Block.slotLen, List.length_append, Block.fp2_toBytes_length, hr, ht]; ring
      have ih := encSlots_len_dh ps ss ts (by simpa using h1) (by simpa using h2)
        (fun i p' s' t' hp hs ht' => h (i + 1) p' s' t' hp hs ht')
      simp only [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_append, hslot, ih]
  | [], _ :: _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2, _ => by cases h2

private theorem jOutColumnsLimit_val_dh (count rows depth lim : ℕ)
    (h : jOutColumnsLimit count rows depth = .ok lim) :
    lim = count * (8 + (rows * 8 + 32) + 32 * depth) ∧ 2 ^ depth ≤ 2 ^ 64 := by
  unfold jOutColumnsLimit at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  have hle : depth ≤ 30 := by omega
  have hd64 : 2 ^ depth ≤ 2 ^ 64 :=
    le_trans (Nat.pow_le_pow_right (by decide) hle) (by decide)
  exact ⟨(Except.ok.inj h).symm, hd64⟩

private theorem encHiding_clear_len (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk)
    (hs : HidingShape d groups rows o) :
    (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec).length = (groups + 1) * d.vec * 16 := by
  have hgv : (o.groupVecs.flatMap encFp2s).length = groups * (d.vec * 16) := by
    rw [← hs.1]
    exact flatMap_const_len_dh encFp2s (d.vec * 16) o.groupVecs (fun v hv => by rw [encFp2s_len_dh, hs.2.1 v hv])
  have hpv : (encFp2s o.proxVec).length = d.vec * 16 := by rw [encFp2s_len_dh, hs.2.2.1]
  rw [List.length_append, hgv, hpv]; ring

private theorem encHiding_cols_len (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk)
    (hs : HidingShape d groups rows o) :
    (o.columns.flatMap encColumn).length = d.checks * (8 + (rows * 8 + 32) + 32 * d.path) := by
  rw [← hs.2.2.2.1]
  exact flatMap_const_len_dh encColumn (8 + (rows * 8 + 32) + 32 * d.path) o.columns fun c hc =>
    encCol_len_dh c rows d.path (hs.2.2.2.2 c hc).2.1 (hs.2.2.2.2 c hc).2.2

private theorem encMask_clear_len (g : Geom) (c : Core) (hc : CoreShape g c) :
    (encFp2s c.maskOpen.q ++ encFp2s c.maskOpen.prox).length = 2 * g.maskVec * 16 := by
  rw [List.length_append, encFp2s_len_dh, encFp2s_len_dh, hc.2.2.1, hc.2.2.2.1]; ring

private theorem encMask_cols_len (g : Geom) (c : Core) (hc : CoreShape g c) :
    (c.maskOpen.columns.flatMap encColumn).length = g.maskChecks * (8 + (g.mRows * 8 + 32) + 32 * g.maskPath) := by
  rw [← hc.2.2.2.2.1]
  exact flatMap_const_len_dh encColumn (8 + (g.mRows * 8 + 32) + 32 * g.maskPath) c.maskOpen.columns fun x hx =>
    encCol_len_dh x g.mRows g.maskPath (hc.2.2.2.2.2.1 x hx).2.1 (hc.2.2.2.2.2.1 x hx).2.2

/-- Extracting `(clear, native)` and `first` from `gpPre` on `clearBytes ++ cs.flatMap encColumn`. -/
private theorem gpPre_on_cols (d : Group) (clearBytes : List UInt8) (cs : List Block.Column)
    (T : Table) (depth : ℕ) (lv : List (Array Dig))
    (hclr : clearBytes.length = d.clear) (hD : d.columns.depth = depth)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = d.columns.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T lv (x.j, x.col, x.salt, x.path))
    (p : List UInt8 × List UInt8) (first : Block.Column)
    (hgp : gpPre d (clearBytes ++ cs.flatMap encColumn) = .ok (p, first)) :
    p.2 = cs.flatMap encColumn ∧ first ∈ cs := by
  unfold gpPre at hgp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hgp
  obtain ⟨extent, hext, ⟨clr, nat⟩, htk, hgp⟩ := hgp
  rw [jTake_append_dh clearBytes (cs.flatMap encColumn) hclr] at htk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj htk)
  by_cases hne : (cs.flatMap encColumn).length ≠ extent
  · rw [ite_eq_left hne] at hgp; cases hgp
  rw [ite_eq_right hne] at hgp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hgp
  obtain ⟨⟨f0, rest⟩, hrd, hok_p⟩ := hgp
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok_p)
  cases cs with
  | nil =>
      simp only [List.flatMap_nil] at hrd
      cases hrd
  | cons c cs' =>
      obtain ⟨hj, hcol, hsalt, hpl, hpath⟩ := hok c List.mem_cons_self
      dsimp only at hj hcol hsalt hpl hpath
      have hcan_c : ColCanon c := fun w hw => by rw [hcol] at hw; exact hcan c List.mem_cons_self w hw
      have hrow_c : c.col.length = d.columns.rows := by rw [hcol]; exact hrows c List.mem_cons_self
      have hd64 := (jOutColumnsLimit_val_dh d.columns.count d.columns.rows d.columns.depth extent hext).2
      have hrd' := Block.rdColumn_enc d.columns.rows (2 ^ d.columns.depth) d.columns.depth c hcan_c
        (hD ▸ hj) hd64 hrow_c (hD ▸ hpl) (cs'.flatMap encColumn)
      rw [List.flatMap_cons, hrd'] at hrd
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hrd)
      cases h1
      exact ⟨rfl, List.mem_cons_self⟩

/-- `rdRecord` on `cs.flatMap encColumn` extracts the head column `c ∈ cs` with `tabPayB T c.j`. -/
private theorem rdRecord_on_cols (D : Columns) (cs : List Block.Column) (T : Table) (depth : ℕ)
    (lv : List (Array Dig)) (hD : D.depth = depth)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows)
    (hok : ∀ x ∈ cs, PcsColOk depth T lv (x.j, x.col, x.salt, x.path))
    (hd64 : 2 ^ D.depth ≤ 2 ^ 64)
    (i : ℕ) (raw : List UInt8) (path : List Dig) (rest : List UInt8)
    (hrd : rdRecord D (cs.flatMap encColumn) = .ok ((i, raw, path), rest)) :
    ∃ x ∈ cs, i = x.j ∧ raw = tabPayB T x.j ∧ path = x.path := by
  cases cs with
  | nil =>
      simp only [List.flatMap_nil, rdRecord] at hrd
      cases hrd
  | cons c cs' =>
      obtain ⟨hj, hcol, hsalt, hpl, hpath⟩ := hok c List.mem_cons_self
      dsimp only at hj hcol hsalt hpl hpath
      have hpay_len : (tabPayB T c.j).length = 8 * D.rows + 32 := by
        rw [B1FrontTab.tabPayB_length, hrows c List.mem_cons_self]
      have hcol_eq : encColumn c = le64 (UInt64.ofNat c.j) ++ (tabPayB T c.j ++ c.path.flatMap (·.toList)) := by
        unfold encColumn tabPayB
        rw [hcol, hsalt, List.append_assoc]
      have hrd_path : rdMany nativeDig D.depth (c.path.flatMap (·.toList) ++ cs'.flatMap encColumn) =
          .ok (c.path, cs'.flatMap encColumn) := by
        have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
          (fun d r _ => nativeDig_enc d r) c.path (cs'.flatMap encColumn) (fun _ _ => trivial)
        rwa [hpl, ← hD] at h
      have hrd' : rdRecord D (encColumn c ++ cs'.flatMap encColumn) =
          .ok ((c.j, tabPayB T c.j, c.path), cs'.flatMap encColumn) := by
        rw [hcol_eq, List.append_assoc, List.append_assoc]
        unfold rdRecord
        rw [Block.Rd.bnd_of_ok (rdPosition_enc D c.j (hD ▸ hj) hd64 _),
          Block.Rd.bnd_of_ok (nativeTake_append_dh (tabPayB T c.j) _ hpay_len),
          Block.Rd.bnd_of_ok hrd_path]
        rfl
      rw [List.flatMap_cons, hrd'] at hrd
      obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hrd)
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨c, List.mem_cons_self, rfl, rfl, rfl⟩

/-- **Honesty of `encodeInJT`** on a 4-group IN-C segment whose M/A/H/Tok openings satisfy `PcsColOk`. -/
theorem honest_encodeInJT_four {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) (cL depthAH depthTok offM offA offH offTok c : ℕ)
    (TM TA TH TT : Table) (close : Block.OpeningZk) (log : List (QB L))
    (h64 : 64 ≤ L)
    (hcls : s.closes = [close])
    (hDM : g.g.maskPath = 12) (hDAH : g.g.blk.path = depthAH)
    (hDTok : ∀ d k r, g.closes = [(d, k, r)] → d.path = depthTok)
    (hcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (TM.cols i) (TM.salts i))).length = cL)
    (hcA : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hcH : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (hcT : ∀ i < 2 ^ depthTok, (OC.queries G (colLeafOC lo tag (TT.cols i) (TT.salts i))).length = cL)
    (hlogM : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 TM))[x]? = some q → log[offM + x]? = some q)
    (hlogA : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TA))[x]? = some q → log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TH))[x]? = some q → log[offH + x]? = some q)
    (hlogT : ∀ x q, (OC.queries G (tableTreeOC lo tag depthTok TT))[x]? = some q → log[offTok + x]? = some q)
    (hrowsM : ∀ j, (TM.cols j).length = g.g.mRows) (hcanM : ∀ j, ∀ w ∈ TM.cols j, w.Canon)
    (hrowsA : ∀ j, (TA.cols j).length = g.g.aRows) (hcanA : ∀ j, ∀ w ∈ TA.cols j, w.Canon)
    (hrowsH : ∀ j, (TH.cols j).length = g.g.hRows) (hcanH : ∀ j, ∀ w ∈ TH.cols j, w.Canon)
    (hrowsT : ∀ d k r, g.closes = [(d, k, r)] → ∀ j, (TT.cols j).length = r)
    (hcanT : ∀ j, ∀ w ∈ TT.cols j, w.Canon)
    (hokM : ∀ x ∈ s.core.maskOpen.columns,
      PcsColOk 12 TM ((tableTreeOC lo tag 12 TM).run G) (x.j, x.col, x.salt, x.path))
    (hokA : ∀ x ∈ s.core.aOpen.columns,
      PcsColOk depthAH TA ((tableTreeOC lo tag depthAH TA).run G) (x.j, x.col, x.salt, x.path))
    (hokH : ∀ x ∈ s.core.hOpen.columns,
      PcsColOk depthAH TH ((tableTreeOC lo tag depthAH TH).run G) (x.j, x.col, x.salt, x.path))
    (hokT : ∀ x ∈ close.columns,
      PcsColOk depthTok TT ((tableTreeOC lo tag depthTok TT).run G) (x.j, x.col, x.salt, x.path))
    (gInfo : ℕ → GrpInfo)
    (hg0 : gInfo 0 = (12, offM, (tableTreeOC lo tag 12 TM).run G, s.core.maskOpen.columns.map (·.j)))
    (hg1 : gInfo 1 = (depthAH, offA, (tableTreeOC lo tag depthAH TA).run G, s.core.aOpen.columns.map (·.j)))
    (hg2 : gInfo 2 = (depthAH, offH, (tableTreeOC lo tag depthAH TH).run G, s.core.hOpen.columns.map (·.j)))
    (hg3 : gInfo 3 = (depthTok, offTok, (tableTreeOC lo tag depthTok TT).run G, close.columns.map (·.j))) :
    Honest G (encodeInJT lo tag g s root binding start endTag cL gInfo c) log := by
  unfold encodeInJT
  cases hei : eiPre g s binding start endTag with
  | error e => trivial
  | ok x =>
      obtain ⟨header, body, afterBody⟩ := x
      -- Extract wire geometry + validateStageWireShape from eiPre
      have hgeom : jInWireGeomOk g = true := by
        unfold eiPre at hei
        by_cases h : (!jInWireGeomOk g) = true
        · rw [ite_eq_left h] at hei; cases hei
        · simpa using h
      have hok_shape : InWire.validateStageWireShape g s = .ok () := by
        unfold eiPre at hei
        rw [hgeom] at hei; dsimp only at hei
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hei
        cases hval : InWire.validateStageWireShape g s with
        | error e => rw [hval] at hei; cases hei
        | ok u => cases u; rfl
      obtain ⟨hgt, hCS, hF2, hBR⟩ := validate_shape g s hok_shape
      have hgeom' : g.total = segments ∧ g.index = 0 ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false ∧
          g.closes.length = 1 := by
        unfold jInWireGeomOk at hgeom; exact of_decide_eq_true hgeom
      have hbNone : s.bRoot = none := by
        rw [hgeom'.2.2.2.1] at hBR; cases hb : s.bRoot <;> simp_all
      obtain ⟨⟨dT, kT, rT⟩, hgc⟩ : ∃ x, g.closes = [x] := by
        cases hc : g.closes with
        | nil => simp [hc] at hgeom'
        | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp [hc] at hgeom'
      have hHT : HidingShape dT kT rT close := by
        rw [hgc, hcls] at hF2; cases hF2 with | cons h _ => exact h
      have hHA : HidingShape g.g.blk g.g.aGroups g.g.aRows s.core.aOpen := by
        have h := hCS.2.2.2.2.2.2.1 s.core.aOpen (by simp)
        exact ⟨hCS.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
          ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.1 col hc, (h.2.2.2 col hc).2⟩⟩
      have hHH : HidingShape g.g.blk g.g.hGroups g.g.hRows s.core.hOpen := by
        have h := hCS.2.2.2.2.2.2.1 s.core.hOpen (by simp)
        exact ⟨hCS.2.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
          ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.2 col hc, (h.2.2.2 col hc).2⟩⟩
      -- Split encStage into header ++ body ++ encMask ++ encHiding a ++ encHiding h ++ encHiding close ++ endTag
      have hhdr_len : (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
          (le64 (UInt64.ofNat g.index) ++ start.toList)))).length = ZK60.J.Blk.runHeader := by
        rw [hgeom'.2.2.1]; simp [ZK60.J.Blk.jMagic, ZK60.J.Blk.runHeader, le64_length]
      have hsl_len : (s.core.slots.flatMap encSlot).length = g.g.slotsLen :=
        encSlots_len_dh s.core.slots g.g.slots g.g.terms hCS.1 hgt hCS.2.1
      have hbody_len : (s.core.aRoot.toList ++ (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++
          s.core.slots.flatMap encSlot))).length = jInWirePrefix g - ZK60.J.Blk.runHeader := by
        simp only [List.length_append, List.Vector.toList_length, hsl_len, jInWirePrefix]
        omega
      have henc_eq : encStage g binding start s endTag =
          (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++ start.toList)))) ++
          ((s.core.aRoot.toList ++ (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot))) ++
          (encMask s.core.maskOpen ++ (encHiding s.core.aOpen ++ (encHiding s.core.hOpen ++
            (encHiding close ++ endTag.toList))))) := by
        unfold encStage encCore
        rw [hbNone, hcls]
        simp only [encOpt, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc]
      have hafter : afterBody = encMask s.core.maskOpen ++ (encHiding s.core.aOpen ++
          (encHiding s.core.hOpen ++ (encHiding close ++ endTag.toList))) := by
        unfold eiPre at hei
        rw [hgeom, hok_shape] at hei
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hei
        by_cases hlen : (encStage g binding start s endTag).length ≠ g.len
        · rw [ite_eq_left hlen] at hei; cases hei
        rw [ite_eq_right hlen, henc_eq] at hei
        rw [jTake_append_dh _ _ hhdr_len] at hei
        dsimp only at hei
        rw [jTake_append_dh _ _ hbody_len] at hei
        dsimp only [pure, Except.pure] at hei
        exact (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hei)).2).2.symm
      -- Now step through writeGroupsT on [0, 1, 2, 3]
      dsimp only
      unfold B1SlotLoop.ebindC
      refine b1dh_honest_bind G _ c _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
      rw [hafter]
      -- Step 0: M
      rw [writeGroupsT]
      cases hwg0 : wgPre g 0 (encMask s.core.maskOpen ++ (encHiding s.core.aOpen ++
          (encHiding s.core.hOpen ++ (encHiding close ++ endTag.toList)))) with
      | error e => trivial
      | ok x0 =>
          obtain ⟨d0, plain0, after0⟩ := x0
          have h0 : d0 = ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩ ∧
              plain0 = encMask s.core.maskOpen ∧
              after0 = encHiding s.core.aOpen ++ (encHiding s.core.hOpen ++ (encHiding close ++ endTag.toList)) := by
            unfold wgPre at hwg0
            simp only [groupAt, Bind.bind, Except.bind] at hwg0
            cases hb0 : groupBound ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩ with
            | error e => rw [hb0] at hwg0; cases hwg0
            | ok ext0 =>
                rw [hb0] at hwg0; dsimp only at hwg0
                have hext0 := (jOutColumnsLimit_val_dh _ _ _ ext0 hb0).1
                have hm_len : (encMask s.core.maskOpen).length = 2 * g.g.maskVec * 16 + ext0 := by
                  unfold encMask
                  rw [← List.append_assoc, List.length_append, encMask_clear_len g.g s.core hCS,
                    encMask_cols_len g.g s.core hCS, hext0]
                rw [jTake_append_dh _ _ hm_len] at hwg0
                obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hwg0)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                exact ⟨rfl, rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl⟩ := h0
          dsimp only
          refine b1dh_honest_bind G _ c _ log ?_ fun r0 c1 log1 _ hc1 hlog1 => ?_
          · rw [hg0]
            refine honest_groupPackT lo G tag _ _ 12 TM cL offM c s.core.maskOpen.columns log hcM h64 hlogM hDM
              hCS.2.2.2.2.1 (fun x _ => hrowsM x.j) (fun x _ => hcanM x.j) hokM fun p first hgp => ?_
            unfold encMask at hgp
            rw [← List.append_assoc] at hgp
            exact gpPre_on_cols _ _ s.core.maskOpen.columns TM 12 _ (encMask_clear_len g.g s.core hCS) hDM
              (fun x _ => hrowsM x.j) (fun x _ => hcanM x.j) hokM p first hgp
          rw [rlog_groupPackT] at hc1 hlog1
          simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc1 hlog1
          cases r0 with
          | error e => trivial
          | ok cm =>
              dsimp only; rw [hc1, hlog1]
              -- Step 1: A
              refine b1dh_honest_bind G _ c _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
              rw [writeGroupsT]
              cases hwg1 : wgPre g 1 (encHiding s.core.aOpen ++ (encHiding s.core.hOpen ++
                  (encHiding close ++ endTag.toList))) with
              | error e => trivial
              | ok x1 =>
                  obtain ⟨d1, plain1, after1⟩ := x1
                  have h1 : d1 = ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩ ∧
                      plain1 = encHiding s.core.aOpen ∧
                      after1 = encHiding s.core.hOpen ++ (encHiding close ++ endTag.toList) := by
                    unfold wgPre at hwg1
                    simp only [groupAt, Bind.bind, Except.bind] at hwg1
                    cases hb1 : groupBound ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩ with
                    | error e => rw [hb1] at hwg1; cases hwg1
                    | ok ext1 =>
                        rw [hb1] at hwg1; dsimp only at hwg1
                        have hext1 := (jOutColumnsLimit_val_dh _ _ _ ext1 hb1).1
                        have ha_len : (encHiding s.core.aOpen).length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + ext1 := by
                          unfold encHiding
                          rw [← List.append_assoc, List.length_append, encHiding_clear_len _ _ _ _ hHA,
                            encHiding_cols_len _ _ _ _ hHA, hext1]
                        rw [jTake_append_dh _ _ ha_len] at hwg1
                        obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hwg1)
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                        exact ⟨rfl, rfl, rfl⟩
                  obtain ⟨rfl, rfl, rfl⟩ := h1
                  dsimp only
                  refine b1dh_honest_bind G _ c _ log ?_ fun r1 c2 log2 _ hc2 hlog2 => ?_
                  · rw [hg1]
                    refine honest_groupPackT lo G tag _ _ depthAH TA cL offA c s.core.aOpen.columns log hcA h64 hlogA
                      hDAH hHA.2.2.2.1 (fun x _ => hrowsA x.j) (fun x _ => hcanA x.j) hokA fun p first hgp => ?_
                    unfold encHiding at hgp
                    rw [← List.append_assoc] at hgp
                    exact gpPre_on_cols _ _ s.core.aOpen.columns TA depthAH _ (encHiding_clear_len _ _ _ _ hHA) hDAH
                      (fun x _ => hrowsA x.j) (fun x _ => hcanA x.j) hokA p first hgp
                  rw [rlog_groupPackT] at hc2 hlog2
                  simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc2 hlog2
                  cases r1 with
                  | error e => trivial
                  | ok ca =>
                      dsimp only; rw [hc2, hlog2]
                      -- Step 2: H
                      refine b1dh_honest_bind G _ c _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
                      rw [writeGroupsT]
                      cases hwg2 : wgPre g 2 (encHiding s.core.hOpen ++ (encHiding close ++ endTag.toList)) with
                      | error e => trivial
                      | ok x2 =>
                          obtain ⟨d2, plain2, after2⟩ := x2
                          have h2 : d2 = ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩ ∧
                              plain2 = encHiding s.core.hOpen ∧
                              after2 = encHiding close ++ endTag.toList := by
                            unfold wgPre at hwg2
                            simp only [groupAt, Bind.bind, Except.bind] at hwg2
                            cases hb2 : groupBound ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16,
                                ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩ with
                            | error e => rw [hb2] at hwg2; cases hwg2
                            | ok ext2 =>
                                rw [hb2] at hwg2; dsimp only at hwg2
                                have hext2 := (jOutColumnsLimit_val_dh _ _ _ ext2 hb2).1
                                have hh_len : (encHiding s.core.hOpen).length =
                                    (g.g.hGroups + 1) * g.g.blk.vec * 16 + ext2 := by
                                  unfold encHiding
                                  rw [← List.append_assoc, List.length_append, encHiding_clear_len _ _ _ _ hHH,
                                    encHiding_cols_len _ _ _ _ hHH, hext2]
                                rw [jTake_append_dh _ _ hh_len] at hwg2
                                obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hwg2)
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                                exact ⟨rfl, rfl, rfl⟩
                          obtain ⟨rfl, rfl, rfl⟩ := h2
                          dsimp only
                          refine b1dh_honest_bind G _ c _ log ?_ fun r2 c3 log3 _ hc3 hlog3 => ?_
                          · rw [hg2]
                            refine honest_groupPackT lo G tag _ _ depthAH TH cL offH c s.core.hOpen.columns log hcH h64
                              hlogH hDAH hHH.2.2.2.1 (fun x _ => hrowsH x.j) (fun x _ => hcanH x.j) hokH
                              fun p first hgp => ?_
                            unfold encHiding at hgp
                            rw [← List.append_assoc] at hgp
                            exact gpPre_on_cols _ _ s.core.hOpen.columns TH depthAH _ (encHiding_clear_len _ _ _ _ hHH)
                              hDAH (fun x _ => hrowsH x.j) (fun x _ => hcanH x.j) hokH p first hgp
                          rw [rlog_groupPackT] at hc3 hlog3
                          simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc3 hlog3
                          cases r2 with
                          | error e => trivial
                          | ok ch =>
                              dsimp only; rw [hc3, hlog3]
                              -- Step 3: Tok
                              refine b1dh_honest_bind G _ c _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
                              rw [writeGroupsT]
                              cases hwg3 : wgPre g 3 (encHiding close ++ endTag.toList) with
                              | error e => trivial
                              | ok x3 =>
                                  obtain ⟨d3, plain3, after3⟩ := x3
                                  have h3 : d3 = ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ ∧
                                      plain3 = encHiding close ∧ after3 = endTag.toList := by
                                    unfold wgPre at hwg3
                                    simp only [groupAt, hgc, Bind.bind, Except.bind] at hwg3
                                    cases hb3 : groupBound ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ with
                                    | error e => rw [hb3] at hwg3; cases hwg3
                                    | ok ext3 =>
                                        rw [hb3] at hwg3; dsimp only at hwg3
                                        have hext3 := (jOutColumnsLimit_val_dh _ _ _ ext3 hb3).1
                                        have ht_len : (encHiding close).length = (kT + 1) * dT.vec * 16 + ext3 := by
                                          unfold encHiding
                                          rw [← List.append_assoc, List.length_append, encHiding_clear_len _ _ _ _ hHT,
                                            encHiding_cols_len _ _ _ _ hHT, hext3]
                                        rw [jTake_append_dh _ _ ht_len] at hwg3
                                        obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hwg3)
                                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                                        exact ⟨rfl, rfl, rfl⟩
                                  obtain ⟨rfl, rfl, rfl⟩ := h3
                                  dsimp only
                                  refine b1dh_honest_bind G _ c _ log ?_ fun r3 _ _ _ _ _ => by
                                    cases r3 with
                                    | error e => trivial
                                    | ok _ =>
                                        dsimp only; rw [writeGroupsT]
                                        exact b1dh_honest_bind G _ _ _ _ trivial fun r _ _ _ _ _ => by cases r <;> trivial
                                  rw [hg3]
                                  refine honest_groupPackT lo G tag _ _ depthTok TT cL offTok c close.columns log hcT h64
                                    hlogT (hDTok dT kT rT hgc) hHT.2.2.2.1 (fun x _ => hrowsT dT kT rT hgc x.j)
                                    (fun x _ => hcanT x.j) hokT fun p first hgp => ?_
                                  unfold encHiding at hgp
                                  rw [← List.append_assoc] at hgp
                                  exact gpPre_on_cols _ _ close.columns TT depthTok _ (encHiding_clear_len _ _ _ _ hHT)
                                    (hDTok dT kT rT hgc) (fun x _ => hrowsT dT kT rT hgc x.j) (fun x _ => hcanT x.j)
                                    hokT p first hgp

/-- **Honesty of `encodeJOutT`** on a 3-group OUT-C segment whose M/A/H openings satisfy `PcsColOk`. -/
theorem honest_encodeJOutT_three {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag)
    (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig)
    (cL depthAH offM offA offH c : ℕ) (TM TA TH : Table) (log : List (QB L))
    (h64 : 64 ≤ L) (hval : InWire.validateStageWireShape g s = .ok ())
    (hDM : g.g.maskPath = 12) (hDAH : g.g.blk.path = depthAH)
    (hcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (TM.cols i) (TM.salts i))).length = cL)
    (hcA : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hcH : ∀ i < 2 ^ depthAH, (OC.queries G (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (hlogM : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 TM))[x]? = some q → log[offM + x]? = some q)
    (hlogA : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TA))[x]? = some q → log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries G (tableTreeOC lo tag depthAH TH))[x]? = some q → log[offH + x]? = some q)
    (hrowsM : ∀ j, (TM.cols j).length = g.g.mRows) (hcanM : ∀ j, ∀ w ∈ TM.cols j, w.Canon)
    (hrowsA : ∀ j, (TA.cols j).length = g.g.aRows) (hcanA : ∀ j, ∀ w ∈ TA.cols j, w.Canon)
    (hrowsH : ∀ j, (TH.cols j).length = g.g.hRows) (hcanH : ∀ j, ∀ w ∈ TH.cols j, w.Canon)
    (hokM : ∀ x ∈ s.core.maskOpen.columns,
      PcsColOk 12 TM ((tableTreeOC lo tag 12 TM).run G) (x.j, x.col, x.salt, x.path))
    (hokA : ∀ x ∈ s.core.aOpen.columns,
      PcsColOk depthAH TA ((tableTreeOC lo tag depthAH TA).run G) (x.j, x.col, x.salt, x.path))
    (hokH : ∀ x ∈ s.core.hOpen.columns,
      PcsColOk depthAH TH ((tableTreeOC lo tag depthAH TH).run G) (x.j, x.col, x.salt, x.path))
    (gInfo : ℕ → GrpInfo)
    (hg0 : gInfo 0 = (12, offM, (tableTreeOC lo tag 12 TM).run G, s.core.maskOpen.columns.map (·.j)))
    (hg1 : gInfo 1 = (depthAH, offA, (tableTreeOC lo tag depthAH TA).run G, s.core.aOpen.columns.map (·.j)))
    (hg2 : gInfo 2 = (depthAH, offH, (tableTreeOC lo tag depthAH TH).run G, s.core.hOpen.columns.map (·.j))) :
    Honest G (encodeJOutT lo tag g J s jointBytes binding start endTag cL gInfo c) log := by
  obtain ⟨hgt, hCS, _, hBR⟩ := validate_shape g s hval
  have hHA : HidingShape g.g.blk g.g.aGroups g.g.aRows s.core.aOpen := by
    have h := hCS.2.2.2.2.2.2.1 s.core.aOpen (by simp)
    exact ⟨hCS.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
      ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.1 col hc, (h.2.2.2 col hc).2⟩⟩
  have hHH : HidingShape g.g.blk g.g.hGroups g.g.hRows s.core.hOpen := by
    have h := hCS.2.2.2.2.2.2.1 s.core.hOpen (by simp)
    exact ⟨hCS.2.2.2.2.2.2.2.2.1, h.2.1, h.1, h.2.2.1, fun col hc =>
      ⟨(h.2.2.2 col hc).1, hCS.2.2.2.2.2.2.2.2.2.2 col hc, (h.2.2.2 col hc).2⟩⟩
  have hsplit : ∀ leading m, ejPre g J s jointBytes binding start endTag = .ok (leading, m) →
      m.1 = encMask s.core.maskOpen ∧
      m.2 = encHiding s.core.aOpen ++ (encHiding s.core.hOpen ++ endTag.toList) := by
    intro leading m hej
    unfold ejPre at hej
    by_cases h1 : (!jOutWireGeomOk g) = true
    · rw [ite_eq_left h1] at hej; cases hej
    rw [ite_eq_right h1] at hej
    by_cases h2 : (s.bRoot.isSome || !s.closes.isEmpty) = true
    · rw [ite_eq_left h2] at hej; cases hej
    rw [ite_eq_right h2] at hej
    by_cases h3 : jointBytes.length ≠ ZK60.B6b.TowerExec.jointWireLen J
    · rw [ite_eq_left h3] at hej; cases hej
    rw [ite_eq_right h3] at hej
    by_cases h4 : (encStage g binding start s endTag).length ≠ g.len
    · rw [ite_eq_left h4] at hej; cases hej
    rw [ite_eq_right h4] at hej
    have hgeom : jOutWireGeomOk g = true := by simpa using h1
    have hgeom' : g.total = segments ∧ g.index = outIndex ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false := by
      unfold jOutWireGeomOk at hgeom
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgeom
      exact hgeom.1
    have hbNone : s.bRoot = none := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h2
      cases hb : s.bRoot <;> simp_all
    have hclsNil : s.closes = [] := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h2
      cases hc : s.closes <;> simp_all
    have hsl_len : (s.core.slots.flatMap encSlot).length = g.g.slotsLen :=
      encSlots_len_dh s.core.slots g.g.slots g.g.terms hCS.1 hgt hCS.2.1
    have hlead_len : (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++
        (start.toList ++ (s.core.aRoot.toList ++ (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++
          s.core.slots.flatMap encSlot)))))))).length = jOutWirePrefix g := by
      rw [hgeom'.2.2.1]
      simp only [ZK60.J.Blk.jMagic, ZK60.J.Blk.runHeader, jOutWirePrefix, List.length_append, List.length_cons,
        List.length_nil, List.Vector.toList_length, le64_length, hsl_len]
      omega
    have henc_eq : encStage g binding start s endTag =
        (g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++ (le64 (UInt64.ofNat g.index) ++
          (start.toList ++ (s.core.aRoot.toList ++ (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++
            s.core.slots.flatMap encSlot)))))))) ++
        (encMask s.core.maskOpen ++ (encHiding s.core.aOpen ++ (encHiding s.core.hOpen ++ endTag.toList))) := by
      unfold encStage encCore
      rw [hbNone, hclsNil]
      simp only [encOpt, List.flatMap_nil, List.nil_append, List.append_assoc]
    have hmlen : (encMask s.core.maskOpen).length = g.g.maskLen := by
      unfold encMask Geom.maskLen
      rw [← List.append_assoc, List.length_append, encMask_clear_len g.g s.core hCS, encMask_cols_len g.g s.core hCS]
      ring
    simp only [Bind.bind, Except.bind, pure, Except.pure] at hej
    rw [henc_eq, jTake_append_dh _ _ hlead_len] at hej
    dsimp only at hej
    rw [jTake_append_dh _ _ hmlen] at hej
    obtain ⟨_, hm⟩ := Prod.mk.inj (Except.ok.inj hej)
    rw [← hm]
    exact ⟨rfl, rfl⟩
  have halen : (encHiding s.core.aOpen).length = g.g.blk.openingLen g.g.aGroups g.g.aRows := by
    unfold encHiding Dim.openingLen
    rw [← List.append_assoc, List.length_append, encHiding_clear_len _ _ _ _ hHA, encHiding_cols_len _ _ _ _ hHA]
    ring
  have hhlen : (encHiding s.core.hOpen).length = g.g.blk.openingLen g.g.hGroups g.g.hRows := by
    unfold encHiding Dim.openingLen
    rw [← List.append_assoc, List.length_append, encHiding_clear_len _ _ _ _ hHH, encHiding_cols_len _ _ _ _ hHH]
    ring
  refine honest_encodeJOutT lo G tag g J s jointBytes binding start endTag cL gInfo c log ?_ ?_ ?_
  · intro leading m hej
    obtain ⟨hm1, _⟩ := hsplit leading m hej
    rw [hm1, hg0]
    refine honest_packOutT lo G tag g 0 _ 12 TM cL offM c s.core.maskOpen.columns log hcM h64 hlogM ?_
    intro d head native hpo
    unfold poPre at hpo
    simp only [outColumns, Bind.bind, Except.bind] at hpo
    cases hlim : jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath with
    | error e => rw [hlim] at hpo; cases hpo
    | ok ext =>
        rw [hlim] at hpo; dsimp only at hpo
        unfold encMask at hpo
        rw [← List.append_assoc, nativeTake_append_dh _ _ (encMask_clear_len g.g s.core hCS)] at hpo
        dsimp only at hpo
        by_cases hne : (s.core.maskOpen.columns.flatMap encColumn).length ≠ ext
        · rw [ite_eq_left hne] at hpo; cases hpo
        rw [ite_eq_right hne] at hpo
        obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hpo)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨hDM, hCS.2.2.2.2.1, fun x _ => hrowsM x.j, fun x _ => hcanM x.j, hokM, rfl,
          rdRecord_on_cols _ _ TM 12 _ hDM (fun x _ => hrowsM x.j) hokM (jOutColumnsLimit_val_dh _ _ _ ext hlim).2⟩
  · intro leading m a hej ha
    obtain ⟨_, hm2⟩ := hsplit leading m hej
    rw [hm2, jTake_append_dh _ _ halen] at ha
    cases Except.ok.inj ha
    rw [hg1]
    refine honest_packOutT lo G tag g 1 _ depthAH TA cL offA c s.core.aOpen.columns log hcA h64 hlogA ?_
    intro d head native hpo
    unfold poPre at hpo
    simp only [outColumns, Bind.bind, Except.bind] at hpo
    cases hlim : jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path with
    | error e => rw [hlim] at hpo; cases hpo
    | ok ext =>
        rw [hlim] at hpo; dsimp only at hpo
        unfold encHiding at hpo
        rw [← List.append_assoc, nativeTake_append_dh _ _ (encHiding_clear_len _ _ _ _ hHA)] at hpo
        dsimp only at hpo
        by_cases hne : (s.core.aOpen.columns.flatMap encColumn).length ≠ ext
        · rw [ite_eq_left hne] at hpo; cases hpo
        rw [ite_eq_right hne] at hpo
        obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hpo)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨hDAH, hHA.2.2.2.1, fun x _ => hrowsA x.j, fun x _ => hcanA x.j, hokA, rfl,
          rdRecord_on_cols _ _ TA depthAH _ hDAH (fun x _ => hrowsA x.j) hokA (jOutColumnsLimit_val_dh _ _ _ ext hlim).2⟩
  · intro leading m a h hej ha hh
    obtain ⟨_, hm2⟩ := hsplit leading m hej
    rw [hm2, jTake_append_dh _ _ halen] at ha
    cases Except.ok.inj ha
    dsimp only at hh
    rw [jTake_append_dh _ _ hhlen] at hh
    cases Except.ok.inj hh
    rw [hg2]
    refine honest_packOutT lo G tag g 2 _ depthAH TH cL offH c s.core.hOpen.columns log hcH h64 hlogH ?_
    intro d head native hpo
    unfold poPre at hpo
    simp only [outColumns, Bind.bind, Except.bind] at hpo
    cases hlim : jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path with
    | error e => rw [hlim] at hpo; cases hpo
    | ok ext =>
        rw [hlim] at hpo; dsimp only at hpo
        unfold encHiding at hpo
        rw [← List.append_assoc, nativeTake_append_dh _ _ (encHiding_clear_len _ _ _ _ hHH)] at hpo
        dsimp only at hpo
        by_cases hne : (s.core.hOpen.columns.flatMap encColumn).length ≠ ext
        · rw [ite_eq_left hne] at hpo; cases hpo
        rw [ite_eq_right hne] at hpo
        obtain ⟨rfl, hp⟩ := Prod.mk.inj (Except.ok.inj hpo)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨hDAH, hHH.2.2.2.1, fun x _ => hrowsH x.j, fun x _ => hcanH x.j, hokH, rfl,
          rdRecord_on_cols _ _ TH depthAH _ hDAH (fun x _ => hrowsH x.j) hokH (jOutColumnsLimit_val_dh _ _ _ ext hlim).2⟩

end StageSplit

/-! ## 3. Stage metadata extraction (`PcsColOk`, stored trees) and emitter honesty -/

section StageMeta

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem pcsStoredT_ok_cols (G : QB L → Dig) (tag : MTag) (g : OpeningBackends.CommitShape) (T : Table)
    (root : Dig) (cl : List Block.ZClaim) (t : Tr) (cChk cEnd c : ℕ) (op : Block.OpeningZk)
    (hok : (pcsStoredT ((tableTreeOC lo tag g.depth T).run G) g T root cl t cChk cEnd c).run G = .ok op) :
    ∀ x ∈ op.columns, PcsColOk g.depth T ((tableTreeOC lo tag g.depth T).run G) (x.j, x.col, x.salt, x.path) := by
  unfold pcsStoredT at hok
  by_cases hd : g.depth < g.logN
  · rw [ite_eq_left hd] at hok; cases hok
  rw [ite_eq_right hd] at hok
  by_cases hroot : (readRoot ((tableTreeOC lo tag g.depth T).run G)).getD zeroDig ≠ root
  · rw [ite_eq_left hroot] at hok; cases hok
  rw [ite_eq_right hroot, run_bindC] at hok
  dsimp only [b1_run_ret] at hok
  cases Except.ok.inj hok
  have hnn : ({ logCols := g.logN, invRate := 2 ^ (g.depth - g.logN), nQ := g.checks, qPad := g.checks } :
      PcsPrm).nn = 2 ^ g.depth := by
    show 2 ^ g.logN * 2 ^ (g.depth - g.logN) = 2 ^ g.depth
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.not_lt.mp hd)]
  have hpcs := pcsProveOC_cols_ok lo G tag g.depth T ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ hnn
    (cl.map toZClaim) t
  intro x hx
  have hrun : (B1OpenMAH.pcsProveT ((tableTreeOC lo tag g.depth T).run G)
      ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd c).run G =
      (pcsProveOC ((tableTreeOC lo tag g.depth T).run G)
        ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t).run G := by
    rw [← toOC_run, B1OpenMAH.toOC_pcsProveT]
  rw [hrun] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hpcs y hy

theorem openMAHT_ok_cols (G : QB L → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (gA gH : OpeningBackends.CommitShape)
    (TA TH : Table) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ) (aroot hroot mroot : Dig)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : OwnedSchedule.SlotCursor) (cL offM offA offH c : ℕ)
    (opened : OwnedEndpoints.Opened) (mahI : OpenMAHI)
    (hok : (openMAHT lo U hbij tag Sv ns Tm ((tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run G)
      gA gH TA TH ((tableTreeOC lo tag gA.depth TA).run G) ((tableTreeOC lo tag gH.depth TH).run G)
      oA oH logN lr' q rowsA rowsH aroot hroot mroot nF outStage logup st cL offM offA offH c).run G =
      .ok (opened, mahI)) :
    (∀ x ∈ opened.maskProof.columns, PcsColOk 12 (mTab ns (cosetPt (rootFp 12)) Tm)
      ((tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run G) (x.j, x.col, x.salt, x.path)) ∧
    (∀ x ∈ opened.aProof.columns, PcsColOk gA.depth TA
      ((tableTreeOC lo tag gA.depth TA).run G) (x.j, x.col, x.salt, x.path)) ∧
    (∀ x ∈ opened.hProof.columns, PcsColOk gH.depth TH
      ((tableTreeOC lo tag gH.depth TH).run G) (x.j, x.col, x.salt, x.path)) := by
  unfold openMAHT at hok
  by_cases hnf : (st.acc.fs ++ st.acc.hostFs).length ≠ nF
  · rw [ite_eq_left hnf] at hok; cases hok
  rw [ite_eq_right hnf, run_bindC, run_ofOC, run_bindC] at hok
  split at hok
  · cases hok
  · rename_i afterM hfm
    by_cases hout : (outStage && !st.acc.claims.out.isEmpty) = true
    · rw [ite_eq_left hout] at hok; cases hok
    rw [ite_eq_right hout, run_bindC, run_ofOC] at hok
    split at hok
    · cases hok
    · rename_i _ hckA
      rw [run_bindC] at hok
      split at hok
      · cases hok
      · rename_i a hfa
        rw [run_bindC] at hok
        split at hok
        · cases hok
        · rename_i afterA hfA
          rw [run_bindC, run_ofOC] at hok
          split at hok
          · cases hok
          · rename_i _ hckH
            rw [run_bindC] at hok
            split at hok
            · cases hok
            · rename_i h hfh
              rw [run_bindC] at hok
              split at hok
              · cases hok
              · rename_i afterH hfH
                dsimp only [b1_run_ret] at hok
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hok)
                exact ⟨maskProveOC_pcsColOk lo U hbij G tag Tm ns _ st.tr,
                  pcsStoredT_ok_cols lo G tag gA TA aroot _ afterM _ _ _ a hfa,
                  pcsStoredT_ok_cols lo G tag gH TH hroot _ afterA _ _ _ h hfh⟩

theorem incStageT_ok_meta (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (lr' q elr eq : ℕ)
    (before : WireRun.RunState Committed) (cL offTok c : ℕ) (log : List (QB L))
    (hc : log.length = c) (r : (StageSeg × LivePairs × Census × Tr) × InCI)
    (hok : (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
      lr' q elr eq before cL offTok c).run G = .ok r) :
    ∃ (ch : List Fp2) (close : Block.OpeningZk),
      r.1.1.closes = [close] ∧
      r.2.lvA = (tableTreeOC lo C.stageTag (incShape C).depth s.input.a).run G ∧
      r.2.lvM = (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)).run G ∧
      r.2.lvH = (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h ch)).run G ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag (incShape C).depth s.input.a))[x]? = some qv →
        (log ++ rlog G (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
          lr' q elr eq before cL offTok c))[r.2.offA + x]? = some qv) ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag 12
          (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)))[x]? = some qv →
        (log ++ rlog G (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
          lr' q elr eq before cL offTok c))[r.2.offM + x]? = some qv) ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h ch)))[x]? = some qv →
        (log ++ rlog G (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G)
          lr' q elr eq before cL offTok c))[r.2.offH + x]? = some qv) ∧
      (∀ x ∈ r.1.1.core.maskOpen.columns,
        PcsColOk 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m) r.2.lvM (x.j, x.col, x.salt, x.path)) ∧
      (∀ x ∈ r.1.1.core.aOpen.columns, PcsColOk (incShape C).depth s.input.a r.2.lvA (x.j, x.col, x.salt, x.path)) ∧
      (∀ x ∈ r.1.1.core.hOpen.columns, PcsColOk (incShape C).depth (s.input.h ch) r.2.lvH (x.j, x.col, x.salt, x.path)) ∧
      (∀ x ∈ close.columns, PcsColOk (tokShape C).depth s.token
        ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run G) (x.j, x.col, x.salt, x.path)) := by
  unfold incStageT at hok ⊢
  rw [run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
  set lvA := (tableTreeOC lo C.stageTag (incShape C).depth s.input.a).run G
  generalize hlvM_eq : (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)).run G = lvM at hok ⊢
  set cA := c + (rlog G (ofOC (tableTreeOC lo C.stageTag (incShape C).depth s.input.a))).length
  set cM := cA + (rlog G (ofOC (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)))).length
  set t1 := (jOpsOC before.transcript (incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).run G
  set c1 := cM + (rlog G (ofOC (jOpsOC before.transcript (incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))))).length
  set p := (jcChVecOC t1 (incHeadDraws C.input.pub)).run G
  set c2 := c1 + (rlog G (ofOC (jcChVecOC t1 (incHeadDraws C.input.pub)))).length
  by_cases hb : incAlphaBad (incCtx C.input.pub p.1) = true
  · rw [ite_eq_left hb] at hok; cases hok
  rw [ite_eq_right hb] at hok
  rw [run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
  set lvH := (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h p.1)).run G
  set cH := c2 + (rlog G (ofOC (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h p.1)))).length
  unfold B1SlotLoop.ebindC at hok
  rw [run_bindC] at hok
  split at hok
  · cases hok
  · rename_i sr hsr
    rw [run_bindC] at hok
    split at hok
    · cases hok
    · rename_i native hnat
      split at hok
      · cases hok
      · rename_i stC hrd
        rw [run_bindC] at hok
        split at hok
        · cases hok
        · rename_i opened mahI hfop
          rw [run_bindC, run_ofOC] at hok
          split at hok
          · cases hok
          · rename_i _ hfck
            rw [run_bindC] at hok
            split at hok
            · cases hok
            · rename_i close hfcl
              rw [run_bindC] at hok
              split at hok
              · cases hok
              · rename_i afterToken hfat
                dsimp only [b1_run_ret] at hok
                by_cases hout : (!stC.acc.claims.out.isEmpty) = true
                · rw [ite_eq_left hout] at hok; cases hok
                rw [ite_eq_right hout] at hok
                cases Except.ok.inj hok
                rw [← hlvM_eq] at hfop
                obtain ⟨hM, hA, hH⟩ := openMAHT_ok_cols lo U hbij G C.stageTag 4 C.input.lay.ns s.input.m
                  (incShape C) (incShape C) s.input.a (s.input.h p.1) (QLInC.geoA C.input) (QLInC.geoH C.input)
                  C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows _ _ _ C.input.lay.nFunctionals
                  false C.input.lay.logupSumClaim stC cL cA c c2 _ opened mahI hfop
                rw [hlvM_eq] at hM
                have hT := pcsStoredT_ok_cols lo G C.stageTag (tokShape C) s.token C.tokenRoot
                  stC.acc.claims.inp opened.afterH _ _ _ close hfcl
                refine ⟨p.1, close, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hM, hA, hH, hT⟩
                · intro x qv hq
                  rw [rlog_bindC, rlog_ofOC, ← List.append_assoc, ← hc]
                  exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off log _ _ x rfl]; exact hq)
                · intro x qv hq
                  rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC]
                  have hcA' : (log ++ OC.queries G (tableTreeOC lo C.stageTag (incShape C).depth s.input.a)).length = cA := by
                    simp only [cA, List.length_append, hc, rlog_ofOC]
                  rw [← List.append_assoc log, ← List.append_assoc (log ++ _), ← hcA']
                  exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off _ _ _ x rfl]; exact hq)
                · intro x qv hq
                  rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC, run_ofOC,
                    rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC, run_ofOC,
                    hlvM_eq, ite_eq_right hb, rlog_bindC, rlog_ofOC]
                  have hc2' : (log ++ OC.queries G (tableTreeOC lo C.stageTag (incShape C).depth s.input.a) ++
                      OC.queries G (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)) ++
                      OC.queries G (jOpsOC before.transcript (QLInC.incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))) ++
                      OC.queries G (ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcChVecOC t1 (incHeadDraws C.input.pub))).length = c2 := by
                    simp only [List.length_append, hc, c2, c1, cM, cA, rlog_ofOC]
                  rw [← List.append_assoc log, ← List.append_assoc (log ++ _),
                    ← List.append_assoc (log ++ _ ++ _), ← List.append_assoc (log ++ _ ++ _ ++ _),
                    ← List.append_assoc (log ++ _ ++ _ ++ _ ++ _), ← hc2']
                  exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off _ _ _ x rfl]; exact hq)

theorem blockStageT_ok_meta (G : QB L → Dig) (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) (cL c : ℕ) (log : List (QB L))
    (hc : log.length = c) (r : (JFrame × LivePairs × Census × Tr) × BlkI)
    (hok : (blockStageT lo U hbij C bad s k before cL c).run G = .ok r) :
    r.2.lvM = (tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).run G ∧
    (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)))[x]? = some qv →
      (log ++ rlog G (blockStageT lo U hbij C bad s k before cL c))[r.2.offM + x]? = some qv) ∧
    (∀ x ∈ r.1.1.maskOpen.columns,
      PcsColOk 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) r.2.lvM (x.j, x.col, x.salt, x.path)) := by
  unfold blockStageT at hok ⊢
  cases hpre : (C.middle k).preChecks with
  | error e => rw [hpre] at hok; cases hok
  | ok _ =>
      rw [hpre] at hok; dsimp only at hok
      rw [run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC,
        run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
      set cA := c + (rlog G (ofOC (QLBlock.nwCommitAOC lo C (s.middle k)))).length
      generalize hlvM_eq : (tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).run G = lvM at hok ⊢
      split_ifs at hok with hbad
      · cases hok
      rw [run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
      unfold B1SlotLoop.ebindC at hok
      rw [run_bindC] at hok
      split at hok
      · cases hok
      · rename_i ss hss
        rw [run_bindC] at hok
        split at hok
        · cases hok
        · rename_i native hnat
          split at hok
          · cases hok
          · rename_i state hrd
            by_cases hnf : (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals
            · rw [ite_eq_left hnf] at hok; cases hok
            rw [ite_eq_right hnf, run_bindC, run_ofOC] at hok
            split at hok
            · cases hok
            · rw [run_bindC] at hok
              split at hok
              · cases hok
              · split at hok
                · cases hok
                · rw [run_bindC] at hok
                  split at hok
                  · cases hok
                  · rw [run_bindC] at hok
                    dsimp only [b1_run_ret] at hok
                    split at hok
                    · cases hok
                    · by_cases hbd : (!state.acc.claims.inp.isEmpty || !state.acc.claims.out.isEmpty) = true
                      · rw [ite_eq_left hbd] at hok; cases hok
                      rw [ite_eq_right hbd] at hok
                      cases Except.ok.inj hok
                      refine ⟨rfl, ?_, ?_⟩
                      · intro x qv hq
                        rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC]
                        have hcA' : (log ++ OC.queries G (QLBlock.nwCommitAOC lo C (s.middle k))).length = cA := by
                          simp only [cA, List.length_append, hc, rlog_ofOC]
                        rw [← List.append_assoc log, ← List.append_assoc (log ++ _), ← hcA']
                        exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off _ _ _ x rfl]; exact hq)
                      · have hM := maskProveOC_pcsColOk lo U hbij G C.stageTag (s.middle k).mask 23
                          ((state.acc.fs ++ state.acc.hostFs).map toMF) state.tr
                        rw [hlvM_eq] at hM
                        exact hM

theorem outcStageT_ok_meta (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (before : WireRun.RunState Committed) (cL c : ℕ) (log : List (QB L))
    (hc : log.length = c) (r : (StageSeg × LivePairs × Census × Tr) × OutCI)
    (hok : (outcStageT lo U hbij C s lr' q before cL c).run G = .ok r) :
    ∃ ch : List Fp2,
      r.1.1.closes = [] ∧
      r.2.lvA = (tableTreeOC lo C.stageTag (outShape C).depth s.output.a).run G ∧
      r.2.lvM = (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)).run G ∧
      r.2.lvH = (tableTreeOC lo C.stageTag (outShape C).depth (s.output.h ch)).run G ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag (outShape C).depth s.output.a))[x]? = some qv →
        (log ++ rlog G (outcStageT lo U hbij C s lr' q before cL c))[r.2.offA + x]? = some qv) ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag 12
          (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)))[x]? = some qv →
        (log ++ rlog G (outcStageT lo U hbij C s lr' q before cL c))[r.2.offM + x]? = some qv) ∧
      (∀ x qv, (OC.queries G (tableTreeOC lo C.stageTag (outShape C).depth (s.output.h ch)))[x]? = some qv →
        (log ++ rlog G (outcStageT lo U hbij C s lr' q before cL c))[r.2.offH + x]? = some qv) ∧
      (∀ x ∈ r.1.1.core.maskOpen.columns,
        PcsColOk 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m) r.2.lvM (x.j, x.col, x.salt, x.path)) ∧
      (∀ x ∈ r.1.1.core.aOpen.columns, PcsColOk (outShape C).depth s.output.a r.2.lvA (x.j, x.col, x.salt, x.path)) ∧
      (∀ x ∈ r.1.1.core.hOpen.columns, PcsColOk (outShape C).depth (s.output.h ch) r.2.lvH (x.j, x.col, x.salt, x.path)) := by
  unfold outcStageT at hok ⊢
  rw [run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
  set lvA := (tableTreeOC lo C.stageTag (outShape C).depth s.output.a).run G
  generalize hlvM_eq : (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)).run G = lvM at hok ⊢
  set cA := c + (rlog G (ofOC (tableTreeOC lo C.stageTag (outShape C).depth s.output.a))).length
  set cM := cA + (rlog G (ofOC (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)))).length
  set t1 := (jOpsOC before.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).run G
  set c1 := cM + (rlog G (ofOC (jOpsOC before.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))))).length
  set p := (jcChVecOC t1 2).run G
  set c2 := c1 + (rlog G (ofOC (jcChVecOC t1 2))).length
  by_cases hb : outcAlphaBad p.1 = true
  · rw [ite_eq_left hb] at hok; cases hok
  rw [ite_eq_right hb] at hok
  rw [run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
  set lvH := (tableTreeOC lo C.stageTag (outShape C).depth (s.output.h p.1)).run G
  unfold B1SlotLoop.ebindC at hok
  rw [run_bindC] at hok
  split at hok
  · cases hok
  · rename_i sr hsr
    rw [run_bindC] at hok
    split at hok
    · cases hok
    · rename_i native hnat
      split at hok
      · cases hok
      · rename_i stC hrd
        rw [run_bindC] at hok
        split at hok
        · cases hok
        · rename_i opened mahI hfop
          dsimp only [b1_run_ret] at hok
          by_cases hout : (!stC.acc.claims.inp.isEmpty) = true
          · rw [ite_eq_left hout] at hok; cases hok
          rw [ite_eq_right hout] at hok
          cases Except.ok.inj hok
          rw [← hlvM_eq] at hfop
          obtain ⟨hM, hA, hH⟩ := openMAHT_ok_cols lo U hbij G C.stageTag 8 C.output.lay.ns s.output.m
            (outShape C) (outShape C) s.output.a (s.output.h p.1) (QLOutC.geoA C.output) (QLOutC.geoH C.output)
            C.output.lay.logN lr' q C.output.lay.aRows C.output.lay.hRows _ _ _ C.output.lay.nFunctionals
            true C.output.lay.logupSumClaim stC cL cA c c2 _ opened mahI hfop
          rw [hlvM_eq] at hM
          refine ⟨p.1, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hM, hA, hH⟩
          · intro x qv hq
            rw [rlog_bindC, rlog_ofOC, ← List.append_assoc, ← hc]
            exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off log _ _ x rfl]; exact hq)
          · intro x qv hq
            rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC]
            have hcA' : (log ++ OC.queries G (tableTreeOC lo C.stageTag (outShape C).depth s.output.a)).length = cA := by
              simp only [cA, List.length_append, hc, rlog_ofOC]
            rw [← List.append_assoc log, ← List.append_assoc (log ++ _), ← hcA']
            exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off _ _ _ x rfl]; exact hq)
          · intro x qv hq
            rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC, run_ofOC,
              rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC, run_ofOC,
              hlvM_eq, ite_eq_right hb, rlog_bindC, rlog_ofOC]
            have hc2' : (log ++ OC.queries G (tableTreeOC lo C.stageTag (outShape C).depth s.output.a) ++
                OC.queries G (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)) ++
                OC.queries G (jOpsOC before.transcript (QLOutC.outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))) ++
                OC.queries G (ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcChVecOC t1 2)).length = c2 := by
              simp only [List.length_append, hc, c2, c1, cM, cA, rlog_ofOC]
            rw [← List.append_assoc log, ← List.append_assoc (log ++ _),
              ← List.append_assoc (log ++ _ ++ _), ← List.append_assoc (log ++ _ ++ _ ++ _),
              ← List.append_assoc (log ++ _ ++ _ ++ _ ++ _), ← hc2']
            exact b1_get_pfx (List.prefix_append _ _) (by rw [b1_getElem?_off _ _ _ x rfl]; exact hq)

end StageMeta

/-! ## 4. Deployed emitter honesty, `honest_driveJT`, `honest_pTraceT`, and `runTraceT_steps` -/

section DeployedDrive

variable {Lq : ℕ} (P : ShieldInstance)
  (hR : ShieldU1Run P.statement) (hW : ∀ b ∈ P.statement.blks, b.pub.Valid)
  (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)

theorem honest_emitInJT (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (before : State (Owner Committed)) (c : ℕ) (log : List (QB Lq))
    (hc : log.length = c)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 P).stageTag
      (tokShape (shieldConfigR lrV2 P)).depth (fromAdmissible P hR hW hIn hOut tok hv d).token))[x]? = some qv →
      log[x]? = some qv) :
    Honest G (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 P)
      ((tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 P).stageTag
        (tokShape (shieldConfigR lrV2 P)).depth (fromAdmissible P hR hW hIn hOut tok hv d).token).run G)
      2 256 3 256 1 0 (fromAdmissible P hR hW hIn hOut tok hv d) before c) log := by
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have hT := InstalledPremises.fromAdmissible_tables P hR hW hIn hOut tok hv d
  have hC := shield_inc_consts P
  dsimp only at hC
  have hrA0 := jIncARows P hR hW hIn hOut tok hv d
  have hrH0 := jIncHRows P hR hW hIn hOut tok hv d
  have hrT0 := jTokRows P hR hW hIn hOut tok hv d
  set s := fromAdmissible P hR hW hIn hOut tok hv d
  generalize hCeq : shieldConfigR lrV2 P = C at hC ⊢
  have hrA : s.input.a.rows.length = C.input.lay.aRows := hrA0.trans hC.2.2.2.2.2.2.2.2.2.2.1.symm
  have hrH : ∀ ch, (s.input.h ch).rows.length = C.input.lay.hRows := fun ch =>
    (hrH0 ch).trans hC.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hrT : s.token.rows.length = C.input.geo.epRows := hrT0.trans hC.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hlogTok' : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag
      (tokShape C).depth s.token))[x]? = some qv → log[x]? = some qv := by
    rw [← hCeq]; exact hlogTok
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).cols i)
      ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length, ← hC.1]; omega)
  have hlcA : ∀ i < 2 ^ (incShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.input.a.cols i) (s.input.a.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.1.2 i, hrA, hC.2.2.2.2.2.2.2.2.2.2.1]; omega)
  have hlcH : ∀ ch, ∀ i < 2 ^ (incShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((s.input.h ch).cols i) ((s.input.h ch).salts i))).length = 1 := fun ch i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [(hT.2.1 ch).2 i, hrH ch, hC.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
  have hlcT : ∀ i < 2 ^ (tokShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.token.cols i) (s.token.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.2.2.1.2 i, hrT, hC.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
  unfold emitInJT
  refine honest_emitJInT (lrV2OC (L := Lq)) G _ _ _ _ _ _ _ _ _ before c log fun w t c2 log2 hw ht hc2 hlog2 => ?_
  have hlog2_len : log2.length = c2 := by rw [hlog2, List.length_append, List.length_append, hc, hc2]
  have hpfx02 : log <+: log2 := by rw [hlog2, List.append_assoc]; exact List.prefix_append _ _
  have hlogTok2 : ∀ x qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
      log2[0 + x]? = some qv := fun x qv hq => by rw [Nat.zero_add]; exact b1_get_pfx hpfx02 (hlogTok' x qv hq)
  refine ⟨honest_incStageT (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 3 256 _ 1 0 c2 log2 hlog2_len
      hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hrA hrH hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.1 hrT
      hlcM hlcA hlcH hlcT h64 hlogTok2, ?_⟩
  intro rv endTag c4 log4 hok hend hc4 hlog4
  obtain ⟨ch, close, hcls, hlvA, hlvM, hlvH, hlA, hlM, hlH, hokM, hokA, hokH, hokT⟩ :=
    incStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 3 256 _ 1 0 c2 log2 hlog2_len rv hok
  have hpfx34 : log2 ++ rlog G (incStageT (lrV2OC (L := Lq)) shdP_U shdP_hbij C s
      ((tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token).run G) 2 256 3 256
      ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ 1 0 c2) <+: log4 := by
    rw [hlog4]; exact List.prefix_append _ _
  have hpfx24 : log2 <+: log4 := (List.prefix_append _ _).trans hpfx34
  refine honest_encodeInJT_four (lrV2OC (L := Lq)) G C.stageTag (jInStageGeom C.input) rv.1.1 _ _ _ _ 1
    (incShape C).depth (tokShape C).depth rv.2.offM rv.2.offA rv.2.offH 0 c4
    (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m) s.input.a (s.input.h ch) s.token close log4 h64 hcls
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1])
    (fun d k r hg => by
      have : (jInStageGeom C.input).closes = [(C.input.ed, 1, C.input.geo.epRows)] := rfl
      rw [this] at hg; have heq := (List.cons.inj hg).1; cases heq; rfl)
    hlcM hlcA (hlcH ch) hlcT
    (fun x qv hq => b1_get_pfx hpfx34 (hlM x qv hq))
    (fun x qv hq => b1_get_pfx hpfx34 (hlA x qv hq))
    (fun x qv hq => b1_get_pfx hpfx34 (hlH x qv hq))
    (fun x qv hq => b1_get_pfx hpfx24 (hlogTok2 x qv hq))
    (fun j => by rw [mTab, mCol_length, ← hC.1]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
    (fun j => mCol_canon _ _ _ j)
    (fun j => by rw [hT.1.2 j, hrA, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun j => hT.1.1 j)
    (fun j => by rw [(hT.2.1 ch).2 j, hrH ch, hC.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    (fun j => (hT.2.1 ch).1 j)
    (fun d k r hg j => by
      have : (jInStageGeom C.input).closes = [(C.input.ed, 1, C.input.geo.epRows)] := rfl
      rw [this] at hg
      have heq := (List.cons.inj hg).1
      cases heq
      rw [hT.2.2.1.2 j, hrT])
    (fun j => hT.2.2.1.1 j)
    (hlvM ▸ hokM) (hlvA ▸ hokA) (hlvH ▸ hokH) hokT
    (inGrpInfo (incShape C).depth (tokShape C).depth 0
      ((tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token).run G) rv.2 rv.1.1)
    (by simp only [inGrpInfo, hlvM]) (by simp only [inGrpInfo, hlvA]) (by simp only [inGrpInfo, hlvH])
    (by simp only [inGrpInfo, hcls, List.headD_cons])

theorem honest_emitBlkJT (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (k : Fin blocks) (before : WireRun.RunState Committed)
    (prevPos c : ℕ) (log : List (QB Lq)) (hc : log.length = c) (hpos : PosStored G before.transcript prevPos log) :
    Honest G (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 P) (shieldBad P) 1
      (fromAdmissible P hR hW hIn hOut tok hv d) k before prevPos c) log := by
  set C := shieldConfigR lrV2 P
  set s := fromAdmissible P hR hW hIn hOut tok hv d
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have hC := shield_blk_consts P k
  have hLC : LeafCnt (lrV2OC (L := Lq)) G 1 100000 := leafCnt_v2 G 100000 (by omega)
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).cols i)
      ((mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length]; omega)
  unfold emitBlkJT
  refine honest_emitBlockT (lrV2OC (L := Lq)) G _ _ _ _ _ _ k before prevPos c log hpos fun t c2 log2 ht hc2 hlog2 => ?_
  have hlog2_len : log2.length = c2 := by rw [hlog2, List.length_append, hc, hc2]
  refine ⟨honest_blockStageT (lrV2OC (L := Lq)) shdP_U shdP_hbij G C (shieldBad P) s k _ 1 100000 c2 log2 hlog2_len
      hlcM hLC hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2.1 h64
      ⟨hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1⟩, ?_⟩
  intro rv endTag c4 log4 hok hend hc4 hlog4
  obtain ⟨hlvM, hlM, hokM⟩ := blockStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C (shieldBad P) s k _ 1 c2
    log2 hlog2_len rv hok
  have hpfx34 : log2 ++ rlog G (blockStageT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) s k
      { before with transcript := t } 1 c2) <+: log4 := by
    rw [hlog4]; exact List.prefix_append _ _
  rw [hlvM]
  by_cases hjv : ZK60.J.Blk.jValidates (C.middle k).geom BlockWire.blockTowerCap rv.1.1 = true
  · have hlen : rv.1.1.maskOpen.columns.length = (maskColumns (C.middle k).geom).count := by
      unfold ZK60.J.Blk.jValidates at hjv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hjv
      exact hjv.1.1.1.2
    exact honest_encodeBlockJT (lrV2OC (L := Lq)) G C.stageTag (C.middle k).geom true k rv.1.1 before.binding _ endTag
      (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) 1 rv.2.offM c4 log4 hlcM h64
      (fun x qv hq => b1_get_pfx hpfx34 (hlM x qv hq)) hC.2.2.2.2.2.2.2.2.2.1 hlen
      (fun x _ => by rw [mTab, mCol_length, hC.2.2.2.2.2.2.2.2.2.2]) (fun x _ => mCol_canon _ _ _ x.j) (hlvM ▸ hokM)
  · unfold encodeBlockJT
    cases ZK60.J.Blk.jLimit (C.middle k).geom blocks (k.val + 1) true BlockWire.blockTowerCap with
    | error e => trivial
    | ok lim =>
        dsimp only
        have hbad : ((C.middle k).geom.slots.length ≠ (C.middle k).geom.terms.length ||
            !ZK60.J.Blk.jValidates (C.middle k).geom BlockWire.blockTowerCap rv.1.1) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff.mpr hjv, or_true]
        rw [ite_eq_left hbad]; trivial

theorem honest_emitOutJT (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (C : NativeConfig) (hCeq : shieldConfigR lrV2 P = C)
    (src : Committed) (offSrc : ℕ) (before : WireRun.RunState Committed)
    (prevPos c : ℕ) (log : List (QB Lq)) (hc : log.length = c)
    (hpos : PosStored G before.transcript prevPos log)
    (hsrc : before.owner.sourceSeal.source = src)
    (hdS : src.oracle.tree = (treeOC (lrV2OC (L := Lq))
      (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src
      src.oracle.rows src.oracle.salts).run G)
    (hrS : src.oracle.rows.length = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes)
    (hlogS : ∀ x qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
      (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src
      src.oracle.rows src.oracle.salts))[x]? = some qv → log[offSrc + x]? = some qv) :
    Honest G (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1
      (fromAdmissible P hR hW hIn hOut tok hv d) before prevPos c) log := by
  have h64 : 64 ≤ Lq := le64_of_le20S hL20
  have hT := InstalledPremises.fromAdmissible_tables P hR hW hIn hOut tok hv d
  have hC := shield_out_consts P
  have hJ := shield_joint_consts P
  dsimp only at hC hJ
  rw [hCeq] at hC hJ
  have hrA0 := jOutARows P hR hW hIn hOut tok hv d
  have hrH0 := jOutHRows P hR hW hIn hOut tok hv d
  set s := fromAdmissible P hR hW hIn hOut tok hv d
  have hLC : LeafCnt (lrV2OC (L := Lq)) G 1 100000 := leafCnt_v2 G 100000 (by omega)
  have hrA : s.output.a.rows.length = C.output.lay.aRows := hrA0.trans hC.2.2.2.2.2.1.symm
  have hrH : ∀ ch, (s.output.h ch).rows.length = C.output.lay.hRows := fun ch =>
    (hrH0 ch).trans hC.2.2.2.2.2.2.1.symm
  have hlcM : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).cols i)
      ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [mTab, mCol_length, ← hC.1]; omega)
  have hlcA : ∀ i < 2 ^ (outShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      (s.output.a.cols i) (s.output.a.salts i))).length = 1 := fun i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [hT.2.2.2.1.2 i, hrA, hC.2.2.2.2.2.1]; omega)
  have hlcH : ∀ ch, ∀ i < 2 ^ (outShape C).depth, (OC.queries G (colLeafOC (lrV2OC (L := Lq)) C.stageTag
      ((s.output.h ch).cols i) ((s.output.h ch).salts i))).length = 1 := fun ch i _ =>
    lrV2OC_colLeaf_len G _ _ _ (by rw [(hT.2.2.2.2 ch).2 i, hrH ch, hC.2.2.2.2.2.2.1]; omega)
  unfold emitOutJT emitJOutT B1SlotLoop.ebindC
  dsimp only
  have hst := honest_outcStageT (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 before 1 c log hc
    hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hrA hrH hlcM hlcA hlcH h64
  refine b1dh_honest_bind G _ c _ log hst fun r c1 log1 hr hc1 hlog1 => ?_
  cases r with
  | error e => trivial
  | ok rv =>
      dsimp only
      by_cases hcur : before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root
      · rw [ite_eq_left hcur]; trivial
      rw [ite_eq_right hcur]
      cases hval : InWire.validateStageWireShape (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) rv.1.1 with
      | error e => trivial
      | ok _ =>
          dsimp only
          have hlog1_len : log1.length = c1 := by rw [hlog1, List.length_append, hc, hc1]
          have hpfx01 : log <+: log1 := by rw [hlog1]; exact List.prefix_append _ _
          have hfj : Honest G (finishJointT WideExec.projectWide (attachT (lrV2OC (L := Lq)) C s offSrc 1)
              before.owner.sourceSeal.source rv.1.2.1 rv.1.2.2.1 rv.1.2.2.2 c1) log1 := by
            unfold finishJointT
            cases finishCensusProjection ⟨rv.1.2.1.next, rv.1.2.2.1⟩ with
            | none => trivial
            | some cn =>
                dsimp only
                cases WideExec.projectWide cn with
                | none => trivial
                | some w =>
                    dsimp only
                    refine b1dh_honest_bind G _ c1 _ log1 ?_ fun _ _ _ _ _ _ => trivial
                    unfold attachT; rw [hsrc]
                    exact honest_produceJointTowerT (lrV2OC (L := Lq)) G C.towerTags
                      (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w rv.1.2.2.2 s.joint.switch offSrc 1
                      100000 c1 log1 hlog1_len hdS hrS (fun x qv hq => b1_get_pfx hpfx01 (hlogS x qv hq)) hLC
                      hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 h64
                      ⟨hJ.2.2.2.2.2.1, hJ.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.2⟩
          refine b1dh_honest_bind G _ c1 _ log1 hfj fun fo c2 log2 hfo hc2 hlog2 => ?_
          cases fo with
          | none => trivial
          | some fj =>
              obtain ⟨finished, jInfo⟩ := fj
              dsimp only
              have hpfx02 : log <+: log2 := hpfx01.trans (hlog2 ▸ List.prefix_append _ _)
              have hpos2 : PosStored G before.transcript prevPos log2 := fun i hi => by
                have h1 := hpos i hi
                rw [List.getElem?_eq_getElem hi] at h1 ⊢
                exact b1_get_pfx hpfx02 h1
              refine b1dh_honest_bind G _ c2 _ log2 (B1EmitH.honest_reaskOnly_posOC G before.transcript prevPos log2 hpos2)
                fun st c3 log3 hst hc3 hlog3 => ?_
              rw [rlog_reaskOnly] at hc3 hlog3
              simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc3 hlog3
              rw [hc3, hlog3]
              refine B1Slot.honest_bindC_ofOC G _ c2 _ log2 fun et c4 log4 het hc4 hlog4 => ?_
              obtain ⟨ch, _, hlvA, hlvM, hlvH, hlA, hlM, hlH, hokM, hokA, hokH⟩ :=
                outcStageT_ok_meta (lrV2OC (L := Lq)) shdP_U shdP_hbij G C s 2 256 before 1 c log hc rv hr.symm
              have hpfx14 : log1 <+: log4 :=
                (hlog2 ▸ List.prefix_append _ _).trans (hlog4 ▸ List.prefix_append _ _)
              refine b1dh_honest_bind G _ c4 _ log4 ?_ fun r2 _ _ _ _ _ => by cases r2 <;> trivial
              exact honest_encodeJOutT_three (lrV2OC (L := Lq)) G C.stageTag
                (jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) shield3bOutJointGeo rv.1.1 finished.proof
                before.binding st et 1 (outShape C).depth rv.2.offM rv.2.offA rv.2.offH c4
                (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m) s.output.a (s.output.h ch) log4 h64 hval
                hC.2.2.2.2.2.2.2.2.1 (by rw [hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.1])
                hlcM hlcA (hlcH ch)
                (fun x qv hq => b1_get_pfx hpfx14 (hlog1 ▸ hlM x qv hq))
                (fun x qv hq => b1_get_pfx hpfx14 (hlog1 ▸ hlA x qv hq))
                (fun x qv hq => b1_get_pfx hpfx14 (hlog1 ▸ hlH x qv hq))
                (fun j => by rw [mTab, mCol_length, ← hC.1]; exact hC.2.2.2.2.2.2.2.1.symm)
                (fun j => mCol_canon _ _ _ j)
                (fun j => by rw [hT.2.2.2.1.2 j, hrA, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1])
                (fun j => hT.2.2.2.1.1 j)
                (fun j => by rw [(hT.2.2.2.2 ch).2 j, hrH ch, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2])
                (fun j => (hT.2.2.2.2 ch).1 j)
                (hlvM ▸ hokM) (hlvA ▸ hokA) (hlvH ▸ hokH)
                (outGrpInfo (outShape C).depth rv.2 rv.1.1)
                (by simp only [outGrpInfo, hlvM]) (by simp only [outGrpInfo, hlvA]) (by simp only [outGrpInfo, hlvH])

/-! ### Postconditions of `emitJInT`, `emitBlockT`, `emitJOutT` on `PosStored` and `sourceSeal` -/

theorem emitJInT_ok_pos {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source : Type} (G : QB L → Dig)
    (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom) (depthAH depthTok offTok : ℕ) (lvTok : List (Array Dig))
    (cL : ℕ) (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × InCI)))
    (before st' : State (Owner Source)) (f : Frame) (inE : InEmitI) (c : ℕ) (log : List (QB L))
    (hc : log.length = c)
    (hok : (emitJInT lo stmtD tag g depthAH depthTok offTok lvTok cL proveT before c).run G = .ok ((st', f), inE)) :
    st'.owner.sourceSeal = before.owner.sourceSeal ∧
    PosStored G st'.transcript inE.cPosEnd
      (log ++ rlog G (emitJInT lo stmtD tag g depthAH depthTok offTok lvTok cL proveT before c)) := by
  unfold emitJInT at hok ⊢
  by_cases hpre : before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true
  swap
  · rw [ite_eq_right hpre] at hok; cases hok
  rw [ite_eq_left hpre] at hok ⊢
  rw [run_bindC, run_ofOC, run_bindC, run_ofOC] at hok
  unfold B1SlotLoop.ebindC at hok ⊢
  rw [run_bindC] at hok
  cases hpr : (proveT _ _).run G with
  | error e => rw [hpr] at hok; cases hok
  | ok rv =>
      rw [hpr] at hok; dsimp only at hok
      rw [run_bindC, run_ofOC, run_bindC] at hok
      cases hfr : (encodeInJT lo tag g rv.1.1 _ _ _ _ cL _ _).run G with
      | error e => rw [hfr] at hok; cases hok
      | ok frame =>
          rw [hfr] at hok; dsimp only [b1_run_ret] at hok
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok)
          obtain ⟨rfl, _⟩ := Prod.mk.inj h1
          refine ⟨rfl, fun i hi => ?_⟩
          rw [rlog_ofOC, rlog_ofOC] at hpr
          rw [rlog_ofOC, rlog_ofOC, rlog_ofOC] at hfr
          rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, hpr]
          dsimp only
          rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, hfr, rlog_encodeInJT]
          dsimp only
          rw [b1_rlog_ret, List.append_nil, List.append_nil]
          rw [← List.append_assoc log, ← List.append_assoc (log ++ _), ← List.append_assoc (log ++ _ ++ _),
            b1_getElem?_off _ _ _ i (by simp only [List.length_append, hc])]
          rfl

theorem emitBlockT_ok_pos {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source : Type} (G : QB L → Dig)
    (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (cL : ℕ)
    (proveT : Fin blocks → WireRun.RunState Source → ℕ →
      TOC (QB L) Dig (Except String ((JFrame × LivePairs × Census × Tr) × BlkI)))
    (k : Fin blocks) (before st' : WireRun.RunState Source) (f : Frame) (blkE : BlkEmitI)
    (prevPos c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hok : (emitBlockT lo tag bdig geom rev2 cL proveT k before prevPos c).run G = .ok ((st', f), blkE)) :
    st'.owner.sourceSeal = before.owner.sourceSeal ∧
    PosStored G st'.transcript blkE.cPosEnd
      (log ++ rlog G (emitBlockT lo tag bdig geom rev2 cL proveT k before prevPos c)) := by
  unfold emitBlockT at hok ⊢
  by_cases hpre : before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root
  · rw [ite_eq_left hpre] at hok; cases hok
  rw [ite_eq_right hpre] at hok ⊢
  rw [run_bindC, run_reaskOnly, run_bindC, run_ofOC] at hok
  unfold B1SlotLoop.ebindC at hok ⊢
  rw [run_bindC] at hok
  cases hpr : (proveT k _ _).run G with
  | error e => rw [hpr] at hok; cases hok
  | ok rv =>
      rw [hpr] at hok; dsimp only at hok
      rw [run_bindC, run_ofOC, run_bindC] at hok
      cases hfr : (encodeBlockJT lo tag (geom k) (rev2 k) k rv.1.1 _ _ _ cL _ _ _).run G with
      | error e => rw [hfr] at hok; cases hok
      | ok frame =>
          rw [hfr] at hok; dsimp only [b1_run_ret] at hok
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Except.ok.inj hok)
          obtain ⟨rfl, _⟩ := Prod.mk.inj h1
          refine ⟨rfl, fun i hi => ?_⟩
          rw [rlog_reaskOnly, List.length_nil, Nat.add_zero, rlog_ofOC] at hpr
          rw [rlog_reaskOnly, List.length_nil, Nat.add_zero, rlog_ofOC, rlog_ofOC] at hfr
          rw [rlog_bindC, rlog_reaskOnly, run_reaskOnly, List.nil_append, List.length_nil, Nat.add_zero]
          rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, hpr]
          dsimp only
          rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, hfr, rlog_encodeBlockJT]
          dsimp only
          rw [b1_rlog_ret, List.append_nil, List.append_nil]
          rw [← List.append_assoc log, ← List.append_assoc (log ++ _),
            b1_getElem?_off _ _ _ i (by simp only [List.length_append, hc])]

theorem emitJOutT_ok_pos {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source Wide : Type} (G : QB L → Dig)
    (tag : MTag) (g : StageGeom) (J : JointGeo) (depthAH cL : ℕ)
    (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × OutCI)))
    (before : State (Owner Source)) (fin : FinalOut Source Wide) (outE : OutEmitI) (prevPos c : ℕ) (log : List (QB L))
    (hc : log.length = c)
    (hok : (emitJOutT lo tag g J depthAH cL evalClaims attachT proveT before prevPos c).run G = .ok (fin, outE)) :
    fin.state.owner.sourceSeal = before.owner.sourceSeal ∧
    PosStored G fin.state.transcript outE.cPosEnd
      (log ++ rlog G (emitJOutT lo tag g J depthAH cL evalClaims attachT proveT before prevPos c)) := by
  unfold emitJOutT B1SlotLoop.ebindC at hok ⊢
  rw [run_bindC] at hok
  cases hpr : (proveT before c).run G with
  | error e => rw [hpr] at hok; cases hok
  | ok rv =>
      rw [hpr] at hok; dsimp only at hok
      by_cases hcur : before.cursor ≠ .outC ∨ before.root ≠ some before.owner.sourceSeal.root
      · rw [ite_eq_left hcur] at hok; cases hok
      rw [ite_eq_right hcur] at hok
      cases hval : InWire.validateStageWireShape g rv.1.1 with
      | error e => rw [hval] at hok; cases hok
      | ok _ =>
          rw [hval] at hok; dsimp only at hok
          rw [run_bindC] at hok
          cases hfj : (finishJointT evalClaims attachT before.owner.sourceSeal.source rv.1.2.1 rv.1.2.2.1 rv.1.2.2.2 _).run G with
          | none => rw [hfj] at hok; cases hok
          | some fj =>
              obtain ⟨finished, jInfo⟩ := fj
              rw [hfj] at hok; dsimp only at hok
              rw [run_bindC, run_reaskOnly, run_bindC, run_ofOC, run_bindC] at hok
              cases hfr : (encodeJOutT lo tag g J rv.1.1 finished.proof _ _ _ cL _ _).run G with
              | error e => rw [hfr] at hok; cases hok
              | ok frame =>
                  rw [hfr] at hok; dsimp only [b1_run_ret] at hok
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hok)
                  refine ⟨rfl, fun i hi => ?_⟩
                  rw [rlog_bindC, hpr]
                  dsimp only
                  rw [ite_eq_right hcur, hval]
                  dsimp only
                  rw [rlog_bindC, hfj]
                  dsimp only
                  rw [rlog_reaskOnly, List.length_nil, Nat.add_zero, rlog_ofOC] at hfr
                  rw [rlog_bindC, rlog_reaskOnly, run_reaskOnly, List.nil_append, List.length_nil, Nat.add_zero]
                  rw [rlog_bindC, rlog_ofOC, run_ofOC, rlog_bindC, hfr, rlog_encodeJOutT]
                  dsimp only
                  rw [b1_rlog_ret, List.append_nil, List.append_nil]
                  rw [← List.append_assoc log, ← List.append_assoc (log ++ _),
                    b1_getElem?_off _ _ _ i (by simp only [List.length_append, hc])]
                  rfl

/-- Invariant threaded across the 28 scheduled steps of `driveJT`. -/
def StepInv (G : QB Lq → Dig) (C : NativeConfig) (s : NativeSample) (src : Committed) (offSrc : ℕ)
    (st : WireRun.RunState Committed) (_info : TraceI) (prevPos : ℕ) (log : List (QB Lq)) : Prop :=
  (∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) C.stageTag (tokShape C).depth s.token))[x]? = some qv →
    log[x]? = some qv) ∧
  (∀ (x : ℕ) qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
      (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts))[x]? = some qv →
    log[offSrc + x]? = some qv) ∧
  st.owner.sourceSeal.source = src ∧
  (st.cursor ≠ .inC → PosStored G st.transcript prevPos log)

/-- **Honesty of `driveJT`** for every admissible input, draw, and oracle. -/
theorem honest_driveJT (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (src : Committed) (offSrc : ℕ) (start : WireRun.RunState Committed)
    (info : TraceI) (prevPos c : ℕ) (log : List (QB Lq))
    (hc : log.length = c)
    (hdS : src.oracle.tree = (treeOC (lrV2OC (L := Lq))
      ((shieldConfigR lrV2 P).towerTags (InstalledProducer.attachmentCfg (shieldConfigR lrV2 P).jointKey
        (shieldConfigR lrV2 P).nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg (shieldConfigR lrV2 P).jointKey (shieldConfigR lrV2 P).nttLog).geo.src
      src.oracle.rows src.oracle.salts).run G)
    (hrS : src.oracle.rows.length = (InstalledProducer.attachmentCfg (shieldConfigR lrV2 P).jointKey
      (shieldConfigR lrV2 P).nttLog).geo.src.lanes)
    (hinv : StepInv G (shieldConfigR lrV2 P) (fromAdmissible P hR hW hIn hOut tok hv d) src offSrc start info prevPos log) :
    Honest G (driveJT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 P) (shieldBad P)
      ((tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 P).stageTag
        (tokShape (shieldConfigR lrV2 P)).depth (fromAdmissible P hR hW hIn hOut tok hv d).token).run G)
      2 256 3 256 2 256 offSrc 1 0 (fromAdmissible P hR hW hIn hOut tok hv d) start info prevPos c) log := by
  generalize hCeq : shieldConfigR lrV2 P = C at hdS hrS hinv ⊢
  generalize hseq : fromAdmissible P hR hW hIn hOut tok hv d = s at hinv ⊢
  unfold driveJT driveT
  refine honest_runTraceT G (StepInv G C s src offSrc) _ ?_ start info prevPos c log hc hinv
  intro a ha st info' prevPos' c' log' hc' hinv'
  obtain ⟨cur, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hTok, hSrcLog, hSrcEq, hPos⟩ := hinv'
  refine ⟨honest_schedStepT G cur _ st info' prevPos' c' log' fun hcur => ?_, ?_⟩
  · cases cur with
    | inC =>
        unfold planStepT
        refine b1dh_honest_bind G _ c' _ log' ?_ fun _ _ _ _ _ _ => trivial
        subst hCeq hseq
        exact honest_emitInJT P hR hW hIn hOut tok hv d hL20 G st c' log' hc' hTok
    | block k =>
        unfold planStepT
        have hne : st.cursor ≠ .inC := by rw [hcur]; intro h; cases h
        refine b1dh_honest_bind G _ c' _ log' ?_ fun _ _ _ _ _ _ => trivial
        subst hCeq hseq
        exact honest_emitBlkJT P hR hW hIn hOut tok hv d hL20 G k st prevPos' c' log' hc' (hPos hne)
    | outC =>
        unfold planStepT
        have hne : st.cursor ≠ .inC := by rw [hcur]; intro h; cases h
        refine b1dh_honest_bind G _ c' _ log' ?_ fun _ _ _ _ _ _ => trivial
        subst hseq
        exact honest_emitOutJT P hR hW hIn hOut tok hv d hL20 G C hCeq src offSrc st prevPos' c' log' hc' (hPos hne)
          hSrcEq hdS hrS hSrcLog
    | done => trivial
  · intro st' f info'' prevPos'' hok
    unfold schedStepT at hok ⊢
    by_cases hcur : st.cursor = cur
    swap
    · rw [ite_eq_right hcur] at hok; cases hok
    rw [ite_eq_left hcur] at hok ⊢
    rw [run_bindC, b1_run_ret] at hok
    rw [rlog_bindC, b1_rlog_ret, List.append_nil]
    cases cur with
    | inC =>
        unfold planStepT at hok ⊢
        rw [run_bindC, b1_run_ret] at hok
        rw [rlog_bindC, b1_rlog_ret, List.append_nil]
        cases hem : (emitInJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C _ 2 256 3 256 1 0 s st c').run G with
        | error e => rw [hem] at hok; cases hok
        | ok x =>
            rw [hem] at hok; dsimp only [Except.map, Except.mapError] at hok
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hok)
            obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            obtain ⟨hsEq, hposEnd⟩ := emitJInT_ok_pos (lrV2OC (L := Lq)) G _ _ _ _ _ _ _ _ _ st x.1.1 x.1.2 x.2 c' log' hc' hem
            exact ⟨fun i q hq => b1_get_pfx (List.prefix_append _ _) (hTok i q hq),
              fun i q hq => b1_get_pfx (List.prefix_append _ _) (hSrcLog i q hq),
              by dsimp only; rw [hsEq, hSrcEq], fun _ => hposEnd⟩
    | block k =>
        unfold planStepT at hok ⊢
        rw [run_bindC, b1_run_ret] at hok
        rw [rlog_bindC, b1_rlog_ret, List.append_nil]
        cases hem : (emitBlkJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C (shieldBad P) 1 s k st prevPos' c').run G with
        | error e => rw [hem] at hok; cases hok
        | ok x =>
            rw [hem] at hok; dsimp only [Except.map, Except.mapError] at hok
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hok)
            obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            obtain ⟨hsEq, hposEnd⟩ := emitBlockT_ok_pos (lrV2OC (L := Lq)) G _ _ _ _ _ _ k st x.1.1 x.1.2 x.2 prevPos' c' log' hc' hem
            exact ⟨fun i q hq => b1_get_pfx (List.prefix_append _ _) (hTok i q hq),
              fun i q hq => b1_get_pfx (List.prefix_append _ _) (hSrcLog i q hq),
              by dsimp only; rw [hsEq, hSrcEq], fun _ => hposEnd⟩
    | outC =>
        unfold planStepT at hok ⊢
        rw [run_bindC, b1_run_ret] at hok
        rw [rlog_bindC, b1_rlog_ret, List.append_nil]
        cases hem : (emitOutJT (lrV2OC (L := Lq)) shdP_U shdP_hbij C 2 256 offSrc 1 s st prevPos' c').run G with
        | error e => rw [hem] at hok; cases hok
        | ok x =>
            rw [hem] at hok; dsimp only [Except.map, Except.mapError] at hok
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hok)
            obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            obtain ⟨hsEq, hposEnd⟩ := emitJOutT_ok_pos (lrV2OC (L := Lq)) G _ _ _ _ _ _ _ _ st x.1 x.2 prevPos' c' log' hc' hem
            exact ⟨fun i q hq => b1_get_pfx (List.prefix_append _ _) (hTok i q hq),
              fun i q hq => b1_get_pfx (List.prefix_append _ _) (hSrcLog i q hq),
              by dsimp only; rw [hsEq, hSrcEq], fun _ => hposEnd⟩
    | done =>
        unfold planStepT at hok; cases hok

/-- **Honesty of `pTraceT`** for every deployed instance, admissible input, draw, and oracle. -/
theorem honest_pTraceT (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (statementStart : Tr) (c : ℕ) (log : List (QB Lq))
    (hc : log.length = c)
    (hlogTok : ∀ (x : ℕ) qv, (OC.queries G (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 P).stageTag
      (tokShape (shieldConfigR lrV2 P)).depth (fromAdmissible P hR hW hIn hOut tok hv d).token))[x]? = some qv →
      log[x]? = some qv) :
    Honest G (pTraceT (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 P) (shieldBad P)
      ((tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 P).stageTag
        (tokShape (shieldConfigR lrV2 P)).depth (fromAdmissible P hR hW hIn hOut tok hv d).token).run G)
      2 256 3 256 2 256 1 0 (fromAdmissible P hR hW hIn hOut tok hv d) statementStart c) log := by
  generalize hCeq : shieldConfigR lrV2 P = C at hlogTok ⊢
  generalize hseq : fromAdmissible P hR hW hIn hOut tok hv d = s at hlogTok ⊢
  rw [pTraceT_eq]
  unfold traceT
  refine b1dh_honest_bind G _ c _ log (honest_startT (lrV2OC (L := Lq)) G C s statementStart.state statementStart
    s.prepared s.unusedJoint c log) fun o c1 log1 ho hc1 hlog1 => ?_
  cases o with
  | none => trivial
  | some p =>
      obtain ⟨st, offSrc⟩ := p
      dsimp only
      have hstart : (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
          (s.prepared.filled s.unusedJoint)).run G = some st.owner.sourceSeal.source ∧
          st = Bookends.freshJState statementStart.state statementStart
            ⟨st.owner.sourceSeal.source, st.owner.sourceSeal.source.oracle.root, s.prepared, s.unusedJoint⟩ ∧
          offSrc = c := by
        unfold startT at ho
        rw [run_bindC, run_ofOC, b1_run_ret] at ho
        cases hjc : (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
            (s.prepared.filled s.unusedJoint)).run G with
        | none => rw [hjc] at ho; cases ho
        | some src =>
            rw [hjc] at ho
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho.symm)
            exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hjc, hst_eq, hoff_eq⟩ := hstart
      obtain ⟨hdS, hrS, hqS⟩ := jointCommitOC_some (lrV2OC (L := Lq)) G C s.joint (s.prepared.filled s.unusedJoint)
        st.owner.sourceSeal.source hjc
      have hlog1_len : log1.length = c1 := by rw [hlog1, List.length_append, hc, hc1]
      have hpfx : log <+: log1 := hlog1 ▸ List.prefix_append _ _
      have hlogS : ∀ x qv, (OC.queries G (treeOC (lrV2OC (L := Lq))
          (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
          (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src
          st.owner.sourceSeal.source.oracle.rows st.owner.sourceSeal.source.oracle.salts))[x]? = some qv →
          log1[offSrc + x]? = some qv := fun x qv hq => by
        rw [hoff_eq, hlog1]
        have hrlog : rlog G (startT (lrV2OC (L := Lq)) C s statementStart.state statementStart s.prepared s.unusedJoint c) =
            OC.queries G (jointCommitOC (lrV2OC (L := Lq)) C.towerTags C.jointKey C.nttLog s.joint
              (s.prepared.filled s.unusedJoint)) := by
          unfold startT; rw [rlog_bindC, rlog_ofOC, b1_rlog_ret, List.append_nil]
        rw [hrlog, hqS, b1_getElem?_off log _ _ x hc]
        exact hq
      have hcur : st.cursor = .inC := by rw [hst_eq]; rfl
      refine b1dh_honest_bind G _ c1 _ log1 ?_ fun _ _ _ _ _ _ => trivial
      subst hCeq hseq
      exact honest_driveJT P hR hW hIn hOut tok hv d hL20 G st.owner.sourceSeal.source offSrc st _ 0 c1 log1 hlog1_len
        hdS hrS ⟨fun x qv hq => b1_get_pfx hpfx (hlogTok x qv hq), hlogS, rfl, fun hne => absurd hcur hne⟩

end DeployedDrive

/-! ## 5. Generic step-wise extraction from a completed `runTraceT` (for `B1VerifyH`) -/

section TraceSteps

variable {L : ℕ} {Owner : Type}

/-- **Step-wise extraction from a completed `runTraceT`**: if `tr.publicView = .ok frames`, then `frames.length =
stepsT.length`, and there exist intermediate `(st, info, prevPos, c, log)` snapshots at every step `0..stepsT.length`
connecting each step's `.ok` result and fresh-log slice into `log ++ rlog G (runTraceT ...)`. -/
theorem runTraceT_steps (G : QB L → Dig) :
    ∀ (stepsT : List (State Owner → TraceI → ℕ → ℕ →
        TOC (QB L) Dig (Except Unit ((State Owner × Frame) × TraceI × ℕ))))
      (s : State Owner) (info : TraceI) (prevPos c : ℕ) (log : List (QB L)) (frames : List Frame),
      log.length = c →
      ((runTraceT stepsT s info prevPos c).run G).1.publicView = .ok frames →
      ∃ (hfl : frames.length = stepsT.length)
        (st : ℕ → State Owner) (inf : ℕ → TraceI) (pp : ℕ → ℕ) (cnt : ℕ → ℕ) (lg : ℕ → List (QB L)),
        st 0 = s ∧ inf 0 = info ∧ pp 0 = prevPos ∧ cnt 0 = c ∧ lg 0 = log ∧
        inf stepsT.length = ((runTraceT stepsT s info prevPos c).run G).2 ∧
        lg stepsT.length = log ++ rlog G (runTraceT stepsT s info prevPos c) ∧
        ∀ i (hi : i < stepsT.length),
          (lg i).length = cnt i ∧
          (stepsT[i] (st i) (inf i) (pp i) (cnt i)).run G =
            .ok ((st (i + 1), frames[i]'(by omega)), inf (i + 1), pp (i + 1)) ∧
          cnt (i + 1) = cnt i + (rlog G (stepsT[i] (st i) (inf i) (pp i) (cnt i))).length ∧
          lg (i + 1) = lg i ++ rlog G (stepsT[i] (st i) (inf i) (pp i) (cnt i))
  | [], s, info, prevPos, c, log, frames, hc, hpub => by
      simp only [runTraceT, b1_run_ret, Trace.publicView, Trace.outcome, Except.map, b1_rlog_ret, List.append_nil] at hpub ⊢
      cases Except.ok.inj hpub
      exact ⟨rfl, fun _ => s, fun _ => info, fun _ => prevPos, fun _ => c, fun _ => log,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | a :: as, s, info, prevPos, c, log, frames, hc, hpub => by
      rw [runTraceT, run_bindC] at hpub
      cases hr : (a s info prevPos c).run G with
      | error e =>
          rw [hr, b1_run_ret] at hpub
          simp [Trace.publicView, Trace.outcome, Except.map] at hpub
      | ok res =>
          obtain ⟨⟨t, f⟩, info', prevPos'⟩ := res
          rw [hr, run_bindC, b1_run_ret] at hpub
          cases ho : ((runTraceT as t info' prevPos' (c + (rlog G (a s info prevPos c)).length)).run G).1.outcome with
          | error e =>
              simp [Trace.publicView, Trace.outcome, ho, Except.map] at hpub
          | ok p =>
              obtain ⟨fs, sEnd⟩ := p
              have hfeq : frames = f :: fs := by
                simpa [Trace.publicView, Trace.outcome, ho, Except.map] using hpub.symm
              subst hfeq
              have hrest : ((runTraceT as t info' prevPos' (c + (rlog G (a s info prevPos c)).length)).run G).1.publicView = .ok fs := by
                simp [Trace.publicView, ho, Except.map]
              have hlen1 : (log ++ rlog G (a s info prevPos c)).length = c + (rlog G (a s info prevPos c)).length := by
                rw [List.length_append, hc]
              obtain ⟨hflen, st, inf, pp, cnt, lg, hst0, hinf0, hpp0, hcnt0, hlg0, hinfE, hlgE, hsteps⟩ :=
                runTraceT_steps G as t info' prevPos' (c + (rlog G (a s info prevPos c)).length)
                  (log ++ rlog G (a s info prevPos c)) fs hlen1 hrest
              refine ⟨by simp only [List.length_cons, hflen],
                fun i => match i with | 0 => s | i + 1 => st i,
                fun i => match i with | 0 => info | i + 1 => inf i,
                fun i => match i with | 0 => prevPos | i + 1 => pp i,
                fun i => match i with | 0 => c | i + 1 => cnt i,
                fun i => match i with | 0 => log | i + 1 => lg i,
                rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
              · rw [runTraceT, run_bindC, hr, run_bindC, b1_run_ret]; exact hinfE
              · rw [runTraceT, rlog_bindC, hr, rlog_bindC, b1_rlog_ret, List.append_nil, ← List.append_assoc]
                exact hlgE
              · intro i hi
                cases i with
                | zero =>
                    exact ⟨hc, by dsimp only; rw [hst0, hinf0, hpp0]; exact hr, hcnt0, hlg0⟩
                | succ j =>
                    exact hsteps j (Nat.lt_of_succ_lt_succ hi)

end TraceSteps

/-! ## 6. Non-vacuity: `lrV2OC_colLeaf_len` positive fixture and oversized-column failure control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp
  premises col := col = [Fp.zero]
  honestAccepts col :=
    ∀ G : QB 64 → Dig,
      (OC.queries G (colLeafOC (lrV2OC (L := 64)) ⟨none, none, none⟩ col zeroDig)).length = 1 ∧
      (OC.queries G (colLeafOC (lrV2OC (L := 64)) ⟨none, none, none⟩ (List.replicate 8 Fp.zero) zeroDig)).length = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[Fp.zero], rfl, fun G => ⟨lrV2OC_colLeaf_len G _ _ _ (by decide), ?_⟩⟩
  unfold colLeafOC lrV2OC
  dsimp only
  rw [hq_queries]
  have hgt : ¬ (zeroDig.toList ++ colBytes (List.replicate 8 Fp.zero)).length ≤ 64 := by
    rw [List.length_append, List.Vector.toList_length, colBytes_length, List.length_replicate]
    decide
  simp only [hgt, ↓reduceDIte, List.length_nil]

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1DriveH
