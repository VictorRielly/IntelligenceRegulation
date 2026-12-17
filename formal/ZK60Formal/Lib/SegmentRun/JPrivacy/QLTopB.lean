/-
The shared query-log model of the honest prover, part 45: exact numeric query count of `pOC` and `pOC_bounded`
against `Schedule.jZKShape.qp` (`365,332,542`).

* Concrete geometry witnesses (`cIncPub`, `cOutcPub`, `cIncV`, `cOutcV`, `cBlkGeom`, `cBlkP`, `cCfg`, `cPub`) that
  agree on every shape/draw/layout field with `shieldConfigR lrV2 P`, `pubS R cfg s t`, and `pbOf lrV2 P`, independent
  of the run statement `R`, configuration `cfg`, statement `s`, and start transcript `t`;
* `topBlk_cov`, `topBlk_geom`, `topBlk_draws`, `topBlk_endpointLogN`: every block's `jPkR` shares the same constant `Geom`,
  `draws`, and `endpointLogN`;
* `topIncLay_eq`, `topIncDraws_eq`, `topOutcLay_eq`, `topOutcDraws_eq`: IN-C and OUT-C layouts and draw counts match
  `cIncV` and `cOutcV` (derived via `shdP_incPub_logs` / `shdP_outcPub_logs`, without unfolding `clog2`);
* `startB_shield`, `inJB_shield`, `blkJB_shield`, `outJB_shield`, `driveJB_shield`, `acceptB_shield`, **`tailB_eq`**:
  `tailB R cfg s t` equals a single closed constant `tailBConst = 247,812,577`;
* **`total_const_eq`**: `(2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) = 247,816,682` (headroom `117,515,860` under
  `jZKShape.qp = 365,332,542`);
* **`pOC_bounded`**: `(pOC … W tok cs).Bounded jZKShape.qp` (the final `hbd` premise for Profile J v2 privacy).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the exact total query budget equals `247,816,682`, is strictly positive
and below `jZKShape.qp`, and `jZKShape.qp + 1` exceeds the cap (the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTop
import ZK60Formal.Lib.SegmentRun.JPrivacy.Schedule

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTopB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Exec.Block.Join.W16U1.Cover (covParamsW16 covDimW16)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData Layout)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 incVAtR outcVAtR covParamsW16R shdU1_Pk0R jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR shieldPublicR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape jZKShape_counts)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (stSlotsB)
open ZK60.Lib.SegmentRun.JPrivacy.QLStageB (loopB_congr stSlotsB_congr jcSlotB_congr incSB outcSB)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockC (blockSB)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (curB inJB blkJB outJB driveJB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startB startB_eq)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (Costs blockB accTailB acceptB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStageB (outcVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC (nSlotsG vCosts)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS pbOf pubS pOC tailB pOC_bounded_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsB)

/-! ## 1. Constant block parameters of `jPkR` -/

section BlkConst

/-- The constant frame geometry of every deployed W16R2 Shieldstral block (independent of layer and public data). -/
def cBlkGeom : Block.Geom :=
  { ZK60.Exec.Block.R13.geom ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldTerms 50 36 2504 9 2606 with
    blk := ⟨0, 0, 2 ^ 15, 15⟩, aGroups := 0, hGroups := 0 }

/-- A computable `BlockParams` record sharing `cBlkGeom`, `shieldDraws`, and `endpointLogN = 14`. -/
def cBlkP : Block.BlockParams where
  geom := cBlkGeom
  logCols := 14
  endpointLogN := 14
  aRows := 2504
  hRows := 2606
  aPath := 15
  hPath := 15
  maskPath := 12
  preChecks := .ok ()
  kind := fun _ => .standalone
  name := fun _ => ""
  draws := ZK60.Exec.Block.W16R2.shieldDraws
  define := fun _ _ _ => .error ""
  nFunctionals := 34
  logupSumClaim := ⟨[], Fp2.zero⟩
  maskVerify := fun _ _ _ _ _ => .error ""
  checkOpening := fun _ _ _ _ => .error ""
  pcsVerify := fun _ _ _ _ _ _ => .error ""

theorem topBlk_cov (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    ∃ (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)),
      jPkR lr tag ioIn ioOut co Rp k = jNoLeg (covParamsW16R lr tag ioIn ioOut co Ly Pb) := by
  unfold jPkR shdU1_Pk0R
  cases h1 : shieldExportU1[min k 25]? with
  | none =>
    exact ⟨⟨7, 7, 16, 8, 20, 848, 1716, 3⟩, zeroPub (shieldShape ⟨7, 7, 16, 8, 20, 848, 1716, 3⟩), rfl⟩
  | some Ly =>
    cases h2 : Rp.blks[min k 25]? with
    | none =>
      exact ⟨⟨7, 7, 16, 8, 20, 848, 1716, 3⟩, zeroPub (shieldShape ⟨7, 7, 16, 8, 20, 848, 1716, 3⟩), rfl⟩
    | some b =>
      by_cases hcal : b.cal = shieldCal Ly
      · exact ⟨Ly, cast (congrArg (fun cal => ZK60.Block.BlockPublic (cal.over shieldS0)) hcal) b.pub, by simp [hcal]⟩
      · exact ⟨Ly, zeroPub (shieldShape Ly), by simp [hcal]⟩

theorem topBlk_geom (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).geom = cBlkGeom := by
  obtain ⟨Ly, Pb, h⟩ := topBlk_cov lr tag ioIn ioOut co Rp k
  rw [h]
  rfl

theorem topBlk_draws (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  obtain ⟨Ly, Pb, h⟩ := topBlk_cov lr tag ioIn ioOut co Rp k
  rw [h]
  rfl

theorem topBlk_endpointLogN (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
    (co : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).endpointLogN = 14 := by
  obtain ⟨Ly, Pb, h⟩ := topBlk_cov lr tag ioIn ioOut co Rp k
  rw [h]
  rfl

theorem topJcSlotsB_congr (P P' : BlockParams) (hd : P.draws = P'.draws) (hg : P.geom = P'.geom) :
    ∀ s n, jcSlotsB P s n = jcSlotsB P' s n
  | _, 0 => rfl
  | s, n + 1 => by
    rw [jcSlotsB, jcSlotsB, jcSlotB_congr P P' hd hg s, topJcSlotsB_congr P P' hd hg (s + 1) n]

end BlkConst

/-! ## 2. Computable reference configuration and budget congruence -/

section RefCfg

/-- Computable IN-C public record with Shieldstral's fixed dimensions. -/
def cIncPub : IncPub :=
  ⟨128, 128, 4096, 131072, 0, 0, fun _ => false, fun _ => 0, 12, 8, zeroDig, fun _ => []⟩

/-- Computable OUT-C public record with Shieldstral's fixed dimensions. -/
def cOutcPub : OutcPub :=
  ⟨3072, 4096, 128, 12, 3, 0, 0, 0, 0, 0, [], zeroDig, 0, 0⟩

/-- Computable reference IN-C verifier. -/
def cIncV : IncV := incVAtR lrV2 MTag.legacy cIncPub (shdP_incGeo 0) shdP_stgDim shdP_epDim 2 3 256 256

/-- Computable reference OUT-C verifier. -/
def cOutcV : OutcV :=
  outcVAtR lrV2 MTag.legacy cOutcPub (shdP_outcGeo 0) shdP_stgDim Exec.Block.R13.blkDim 27 2 2 256 256

/-- Computable reference `NativeConfig`. -/
def cCfg : NativeConfig where
  input := cIncV
  output := cOutcV
  middle _ := cBlkP
  H _ := zeroDig
  stageTag := MTag.legacy
  towerTags _ := MTag.legacy
  blockKey := zeroDig
  jointKey := zeroDig
  nttLog := 21
  tokenRoot := zeroDig
  statementDigest _ := zeroDig
  blockDigest _ := zeroDig

/-- Computable reference `PublicInstance Unit`. -/
def cPub : PublicInstance Unit where
  entry := ⟨false, false, 0, 0, 0, false, false, false, none, false⟩
  input := cIncV
  output := cOutcV
  blocksAt _ := TowerBackend.blockVerifier (fun _ => zeroDig) (fun _ => MTag.legacy) zeroDig 21 cBlkP
    BlockSources.mapShieldClaims
  tokenRoot := zeroDig
  load _ := none
  passed _ := false
  stageOk _ _ := false
  layoutOk _ := false
  inputLayoutOk := false
  outputLayoutOk := false
  stmtDigest _ := zeroDig
  blockDigest _ := zeroDig
  maskTag := MTag.legacy
  tags _ := MTag.legacy
  blockKey := zeroDig
  jointKey := zeroDig
  nttLog := 21

private theorem cIncPub_logs :
    cIncPub.tiLog = 12 ∧ cIncPub.vocLog = 17 ∧ cIncPub.inEpWords = 256 ∧ incHeadDraws cIncPub = 15 := by
  decide

private theorem cOutcPub_logs :
    cOutcPub.llo = 12 ∧ cOutcPub.ldo = 12 ∧ cOutcPub.ltab = 12 ∧ cOutcPub.dBits = 12 := by
  decide

theorem topIncLay_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) :
    incLay (shdP_incPub Rp embDigest embFold) 14 = incLay cIncPub 14 := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs Rp embDigest embFold
  obtain ⟨cti, cvoc, cep, -⟩ := cIncPub_logs
  have hlt : (shdP_incPub Rp embDigest embFold).lt = cIncPub.lt := rfl
  have hepl : (shdP_incPub Rp embDigest embFold).epLogN = cIncPub.epLogN := rfl
  unfold incLay incSched
  rw [hti, hvoc, hep, hlt, hepl, cti, cvoc, cep]

theorem topIncDraws_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) :
    incDraws (shdP_incPub Rp embDigest embFold) = incDraws cIncPub := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs Rp embDigest embFold
  obtain ⟨cti, cvoc, cep, -⟩ := cIncPub_logs
  funext s
  rcases s with _ | _ | _ | s
  · simp only [incDraws, hep, cep]
  · simp only [incDraws, hti, cti]
  · simp only [incDraws, hvoc, cvoc]
  · rfl

theorem topIncHeadDraws_eq (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) :
    incHeadDraws (shdP_incPub Rp embDigest embFold) = incHeadDraws cIncPub :=
  (shdP_incPub_logs Rp embDigest embFold).2.2.2.2.trans cIncPub_logs.2.2.2.symm

theorem topOutcLay_eq (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (v : ℕ) :
    outcLay (rcVerdict (shdP_outcPub Rp wDigest) v) 14 = outcLay cOutcPub 14 := by
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs Rp wDigest
  obtain ⟨cllo, cldo, cltab, cdb⟩ := cOutcPub_logs
  have hlt : (rcVerdict (shdP_outcPub Rp wDigest) v).lt = cOutcPub.lt := rfl
  have rllo : (rcVerdict (shdP_outcPub Rp wDigest) v).llo = 12 := hllo
  have rldo : (rcVerdict (shdP_outcPub Rp wDigest) v).ldo = 12 := hldo
  have rltab : (rcVerdict (shdP_outcPub Rp wDigest) v).ltab = 12 := hltab
  have rdb : (rcVerdict (shdP_outcPub Rp wDigest) v).dBits = 12 := hdb
  unfold outcLay outcSched
  rw [rllo, rldo, rltab, rdb, hlt, cllo, cldo, cltab, cdb]

theorem topOutcDraws_eq (Rp : ClassifyRunPublicP shieldS0) (wDigest : Dig) (v : ℕ) :
    outcDraws (rcVerdict (shdP_outcPub Rp wDigest) v) = outcDraws cOutcPub := by
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs Rp wDigest
  obtain ⟨cllo, cldo, cltab, cdb⟩ := cOutcPub_logs
  have rllo : (rcVerdict (shdP_outcPub Rp wDigest) v).llo = 12 := hllo
  have rldo : (rcVerdict (shdP_outcPub Rp wDigest) v).ldo = 12 := hldo
  have rltab : (rcVerdict (shdP_outcPub Rp wDigest) v).ltab = 12 := hltab
  have rdb : (rcVerdict (shdP_outcPub Rp wDigest) v).dBits = 12 := hdb
  funext s
  rcases s with _ | _ | _ | _ | _ | _ | _ | s
  · simp only [outcDraws, rdb, cdb]
  · rfl
  · rfl
  · rfl
  · simp only [outcDraws, rllo, cllo]
  · simp only [outcDraws, rldo, cldo]
  · simp only [outcDraws, rltab, cltab]
  · rfl

private theorem incV_lay_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).input.lay = cCfg.input.lay :=
  topIncLay_eq P.statement P.embeddingDigest P.embeddingFold

private theorem incV_geom_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).input.geom = cCfg.input.geom := by
  unfold IncV.geom
  rw [incV_lay_eq P]
  rfl

private theorem incV_bp_draws_eq (P : ShieldInstance) (cx1 cx2 : IncCtx) :
    ((shieldConfigR lrV2 P).input.bp cx1).draws = (cCfg.input.bp cx2).draws :=
  topIncDraws_eq P.statement P.embeddingDigest P.embeddingFold

private theorem incV_bp_geom_eq (P : ShieldInstance) (cx1 cx2 : IncCtx) :
    ((shieldConfigR lrV2 P).input.bp cx1).geom = (cCfg.input.bp cx2).geom :=
  incV_geom_eq P

private theorem outcV_lay_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.lay = cCfg.output.lay :=
  topOutcLay_eq P.statement P.weightsDigest P.verdict

private theorem outcV_geom_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.geom = cCfg.output.geom := by
  unfold OutcV.geom
  rw [outcV_lay_eq P]
  rfl

private theorem outcV_bp_draws_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.bp.draws = cCfg.output.bp.draws :=
  topOutcDraws_eq P.statement P.weightsDigest P.verdict

private theorem outcV_bp_geom_eq (P : ShieldInstance) :
    (shieldConfigR lrV2 P).output.bp.geom = cCfg.output.bp.geom :=
  outcV_geom_eq P

theorem startB_shield (P : ShieldInstance) : startB 1 (shieldConfigR lrV2 P) = startB 1 cCfg := by
  rw [startB_eq, startB_eq]

theorem inJB_shield (P : ShieldInstance) :
    inJB 1 (shieldConfigR lrV2 P) 41 76 6 2 256 3 256 = inJB 1 cCfg 41 76 6 2 256 3 256 := by
  have hlay : (shieldConfigR lrV2 P).input.lay = cCfg.input.lay := incV_lay_eq P
  have hhd : incHeadDraws (shieldConfigR lrV2 P).input.pub = incHeadDraws cCfg.input.pub :=
    topIncHeadDraws_eq P.statement P.embeddingDigest P.embeddingFold
  have hga : QLInC.geoA (shieldConfigR lrV2 P).input = QLInC.geoA cCfg.input := by
    unfold QLInC.geoA; rw [hlay]
  have hgh : QLInC.geoH (shieldConfigR lrV2 P).input = QLInC.geoH cCfg.input := by
    unfold QLInC.geoH; rw [hlay]
  have hl : loopB ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub []))
      (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN)
      (shieldConfigR lrV2 P).input.lay.ns 0
      = loopB (cCfg.input.bp (incCtx cCfg.input.pub [])) (incElog cCfg.input.pub cCfg.input.geo.bLogN)
          cCfg.input.lay.ns 0 := by
    rw [hlay]
    exact loopB_congr _ _ _ (incV_bp_draws_eq P _ _) (incV_bp_geom_eq P _ _) _ _
  have hs : stSlotsB ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub []))
      (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN) 0
      (shieldConfigR lrV2 P).input.lay.ns
      = stSlotsB (cCfg.input.bp (incCtx cCfg.input.pub [])) (incElog cCfg.input.pub cCfg.input.geo.bLogN) 0
          cCfg.input.lay.ns := by
    rw [hlay]
    exact stSlotsB_congr _ _ _ (incV_bp_draws_eq P _ _) (incV_bp_geom_eq P _ _) _ _
  unfold inJB incSB
  rw [hl, hs, hga, hgh, hlay, hhd]
  rfl

theorem blkJB_shield (P : ShieldInstance) (k : Fin blocks) :
    blkJB 1 (shieldConfigR lrV2 P) k = blkJB 1 cCfg k := by
  have hg : ((shieldConfigR lrV2 P).middle k).geom = cBlkP.geom := topBlk_geom lrV2 _ _ _ _ _ k.val
  have hd : ((shieldConfigR lrV2 P).middle k).draws = cBlkP.draws := topBlk_draws lrV2 _ _ _ _ _ k.val
  have he : ((shieldConfigR lrV2 P).middle k).endpointLogN = cBlkP.endpointLogN :=
    topBlk_endpointLogN lrV2 _ _ _ _ _ k.val
  unfold blkJB blockSB
  have hl : loopB ((shieldConfigR lrV2 P).middle k) (fun _ => ((shieldConfigR lrV2 P).middle k).endpointLogN)
      ((shieldConfigR lrV2 P).middle k).geom.slots.length 0
      = loopB cBlkP (fun _ => cBlkP.endpointLogN) cBlkP.geom.slots.length 0 := by
    rw [he, hg]
    exact loopB_congr _ _ _ hd hg _ _
  have hs : jcSlotsB ((shieldConfigR lrV2 P).middle k) 0 ((shieldConfigR lrV2 P).middle k).geom.slots.length
      = jcSlotsB cBlkP 0 cBlkP.geom.slots.length := by
    rw [hg]
    exact topJcSlotsB_congr _ _ hd hg _ _
  rw [hl, hs, hg]
  rfl

theorem outJB_shield (P : ShieldInstance) :
    outJB 1 (shieldConfigR lrV2 P) 76 38 2 256 = outJB 1 cCfg 76 38 2 256 := by
  have hlay : (shieldConfigR lrV2 P).output.lay = cCfg.output.lay := outcV_lay_eq P
  have hga : QLOutC.geoA (shieldConfigR lrV2 P).output = QLOutC.geoA cCfg.output := by
    unfold QLOutC.geoA; rw [hlay]
  have hgh : QLOutC.geoH (shieldConfigR lrV2 P).output = QLOutC.geoH cCfg.output := by
    unfold QLOutC.geoH; rw [hlay]
  have hl : loopB (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN)
      (shieldConfigR lrV2 P).output.lay.ns 0
      = loopB cCfg.output.bp (fun _ => cCfg.output.bp.endpointLogN) cCfg.output.lay.ns 0 := by
    rw [hlay]
    exact loopB_congr _ _ _ (outcV_bp_draws_eq P) (outcV_bp_geom_eq P) _ _
  have hs : stSlotsB (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN) 0
      (shieldConfigR lrV2 P).output.lay.ns
      = stSlotsB cCfg.output.bp (fun _ => cCfg.output.bp.endpointLogN) 0 cCfg.output.lay.ns := by
    rw [hlay]
    exact stSlotsB_congr _ _ _ (outcV_bp_draws_eq P) (outcV_bp_geom_eq P) _ _
  unfold outJB outcSB
  rw [hl, hs, hga, hgh, hlay]
  rfl

theorem driveJB_shield (P : ShieldInstance) :
    driveJB 1 (shieldConfigR lrV2 P) 41 76 6 76 38 2 256 3 256 2 256
      = driveJB 1 cCfg 41 76 6 76 38 2 256 3 256 2 256 := by
  unfold driveJB
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  cases c with
  | inC => unfold curB; dsimp only; rw [inJB_shield]
  | block k => unfold curB; dsimp only; rw [blkJB_shield]
  | outC => unfold curB; dsimp only; rw [outJB_shield]
  | done => unfold curB; rfl

theorem acceptB_shield {PB : Type} (P : ShieldInstance) (Rd : PublicRunData PB) :
    acceptB (vCosts 1 (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) 2 256 3 256 2 256)
      = acceptB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) := by
  have hInLay : (shieldPublicR lrV2 P Rd).input.lay = cPub.input.lay := incV_lay_eq P
  have hInGeom : (shieldPublicR lrV2 P Rd).input.geom = cPub.input.geom := incV_geom_eq P
  have hInStg : InWire.jInStageGeom (shieldPublicR lrV2 P Rd).input = InWire.jInStageGeom cPub.input := by
    unfold InWire.jInStageGeom; rw [hInGeom]; rfl
  have hInHd : incHeadDraws (shieldPublicR lrV2 P Rd).input.pub = incHeadDraws cPub.input.pub :=
    topIncHeadDraws_eq P.statement P.embeddingDigest P.embeddingFold
  have hInGA : QLInC.geoA (shieldPublicR lrV2 P Rd).input = QLInC.geoA cPub.input := by
    unfold QLInC.geoA; rw [hInLay]
  have hInGH : QLInC.geoH (shieldPublicR lrV2 P Rd).input = QLInC.geoH cPub.input := by
    unfold QLInC.geoH; rw [hInLay]
  have hIn : incVB 1 (shieldPublicR lrV2 P Rd).input (nSlotsG (InWire.jInStageGeom (shieldPublicR lrV2 P Rd).input))
      2 256 3 256 = incVB 1 cPub.input (nSlotsG (InWire.jInStageGeom cPub.input)) 2 256 3 256 := by
    have hs : stSlotsB ((shieldPublicR lrV2 P Rd).input.bp (incCtx (shieldPublicR lrV2 P Rd).input.pub []))
        (incElog (shieldPublicR lrV2 P Rd).input.pub (shieldPublicR lrV2 P Rd).input.geo.bLogN) 0
        (nSlotsG (InWire.jInStageGeom (shieldPublicR lrV2 P Rd).input))
        = stSlotsB (cPub.input.bp (incCtx cPub.input.pub [])) (incElog cPub.input.pub cPub.input.geo.bLogN) 0
            (nSlotsG (InWire.jInStageGeom cPub.input)) := by
      rw [hInStg]
      exact stSlotsB_congr _ _ _ (incV_bp_draws_eq P _ _) (incV_bp_geom_eq P _ _) _ _
    unfold incVB
    rw [hs, hInHd, hInGA, hInGH, hInLay]
    rfl
  have hOutLay : (shieldPublicR lrV2 P Rd).output.lay = cPub.output.lay := outcV_lay_eq P
  have hOutStg : OutWire.jOutStageGeom (shieldPublicR lrV2 P Rd).output.pub
      (shieldPublicR lrV2 P Rd).output.geo.bLogN (shieldPublicR lrV2 P Rd).output.blk
      = OutWire.jOutStageGeom cPub.output.pub cPub.output.geo.bLogN cPub.output.blk := by
    unfold OutWire.jOutStageGeom
    have hL : outcLay (shieldPublicR lrV2 P Rd).output.pub (shieldPublicR lrV2 P Rd).output.geo.bLogN
        = outcLay cPub.output.pub cPub.output.geo.bLogN := hOutLay
    rw [hL]
    rfl
  have hOutGA : QLVStage.ogeoA (shieldPublicR lrV2 P Rd).output = QLVStage.ogeoA cPub.output := by
    unfold QLVStage.ogeoA; rw [hOutLay]
  have hOutGH : QLVStage.ogeoH (shieldPublicR lrV2 P Rd).output = QLVStage.ogeoH cPub.output := by
    unfold QLVStage.ogeoH; rw [hOutLay]
  have hOut : outcVB 1 (shieldPublicR lrV2 P Rd).output
      (nSlotsG (OutWire.jOutStageGeom (shieldPublicR lrV2 P Rd).output.pub (shieldPublicR lrV2 P Rd).output.geo.bLogN
        (shieldPublicR lrV2 P Rd).output.blk)) 2 256
      = outcVB 1 cPub.output
          (nSlotsG (OutWire.jOutStageGeom cPub.output.pub cPub.output.geo.bLogN cPub.output.blk)) 2 256 := by
    have hs : stSlotsB (shieldPublicR lrV2 P Rd).output.bp (fun _ => (shieldPublicR lrV2 P Rd).output.bp.endpointLogN) 0
        (nSlotsG (OutWire.jOutStageGeom (shieldPublicR lrV2 P Rd).output.pub (shieldPublicR lrV2 P Rd).output.geo.bLogN
          (shieldPublicR lrV2 P Rd).output.blk))
        = stSlotsB cPub.output.bp (fun _ => cPub.output.bp.endpointLogN) 0
            (nSlotsG (OutWire.jOutStageGeom cPub.output.pub cPub.output.geo.bLogN cPub.output.blk)) := by
      rw [hOutStg]
      exact stSlotsB_congr _ _ _ (outcV_bp_draws_eq P) (outcV_bp_geom_eq P) _ _
    unfold outcVB
    rw [hs, hOutGA, hOutGH, hOutLay]
  have hBlk : ∀ k : ℕ,
      blockB (vCosts 1 (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) 2 256 3 256 2 256) k
        = blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) k := by
    intro k
    have hg : (pbOf lrV2 P k).geom = cBlkP.geom := topBlk_geom lrV2 _ _ _ _ _ k
    have hd : (pbOf lrV2 P k).draws = cBlkP.draws := topBlk_draws lrV2 _ _ _ _ _ k
    unfold blockB vCosts
    dsimp only
    have hs : jcSlotsB (pbOf lrV2 P k) 0 (pbOf lrV2 P k).geom.slots.length
        = jcSlotsB cBlkP 0 cBlkP.geom.slots.length := by
      rw [hg]
      exact topJcSlotsB_congr _ _ hd hg _ _
    rw [hs, hg]
    rfl
  unfold acceptB accTailB
  have hmap : ((List.range blocks).map (blockB (vCosts 1 (shieldPublicR lrV2 P Rd) (pbOf lrV2 P) 2 256 3 256 2 256))).sum
      = ((List.range blocks).map (blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256))).sum :=
    congrArg List.sum (List.map_congr_left fun k _ => hBlk k)
  rw [hmap]
  unfold vCosts
  dsimp only
  rw [hIn, hOut]
  rfl

/-- **The closed constant tail budget** of `pOC`. -/
def tailBConst : ℕ :=
  (startB 1 cCfg + (driveJB 1 cCfg 41 76 6 76 38 2 256 3 256 2 256 + 0))
    + (acceptB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) + 0 + 0)

theorem tailB_eq {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
    (s : ClsStmt Hdr) (t : Tr) :
    tailB R cfg s t = tailBConst := by
  unfold tailB tailBConst pubS
  rw [startB_shield, driveJB_shield, acceptB_shield]

end RefCfg

/-! ## 3. Exact numeric evaluation and `pOC_bounded` -/

section Bound

theorem startB_const_eq : startB 1 cCfg = 2097152 := by decide

theorem inJB_const_eq : inJB 1 cCfg 41 76 6 2 256 3 256 = 104952 := by decide

theorem blkJB_const_eq (k : Fin blocks) : blkJB 1 cCfg k = 9368081 := by
  change blkJB 1 cCfg ⟨0, by decide⟩ = 9368081
  decide

theorem outJB_const_eq : outJB 1 cCfg 76 38 2 256 = 822928 := by decide

private theorem driveB_sum (inB outB b : ℕ) (blkB : Fin blocks → ℕ) (hb : ∀ k, blkB k = b) :
    (orderedCursors.map (fun c => curB inB blkB outB c + 0)).sum = inB + 26 * b + outB := by
  have hblks : ((List.finRange blocks).map (fun k => curB inB blkB outB (.block k) + 0)).sum = 26 * b := by
    have hconst : ∀ k ∈ List.finRange blocks, curB inB blkB outB (.block k) + 0 = b := fun k _ => by
      simp [curB, hb k]
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_finRange]
    simp [blocks]
  unfold orderedCursors
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    List.map_map]
  change curB inB blkB outB .inC + 0 + 0
      + ((List.finRange blocks).map (fun k => curB inB blkB outB (.block k) + 0)).sum
      + (curB inB blkB outB .outC + 0 + (curB inB blkB outB .done + 0 + 0))
    = inB + 26 * b + outB
  rw [hblks]
  simp only [curB]
  omega

theorem driveJB_const_eq : driveJB 1 cCfg 41 76 6 76 38 2 256 3 256 2 256 = 244497986 := by
  unfold driveJB
  rw [driveB_sum _ _ 9368081 _ blkJB_const_eq, inJB_const_eq, outJB_const_eq]

theorem blockB_const_eq (k : ℕ) : blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) k = 44102 := by
  change blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) 0 = 44102
  decide

theorem acceptB_const_eq : acceptB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) = 1217439 := by
  have hpre : (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256).pos
      + ((vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256).decIn
      + ((vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256).bindRoot
      + ((vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256).inC
      + (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256).pos))) = 29670 := by decide
  have htail : accTailB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) = 41117 := by decide
  have hb := blockB_const_eq 0
  have hsum : ((List.range blocks).map (blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256))).sum
      = 26 * blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) 0 := by
    have : ∀ k ∈ List.range blocks, blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) k
        = blockB (vCosts 1 cPub (fun _ => cBlkP) 2 256 3 256 2 256) 0 := fun _ _ => rfl
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, List.length_range]
    rfl
  unfold acceptB
  omega

theorem tailBConst_eq : tailBConst = 247812577 := by
  have h1 := startB_const_eq
  have h2 := driveJB_const_eq
  have h3 := acceptB_const_eq
  unfold tailBConst
  omega

/-- **The exact total query budget of `pOC` is `247,816,682`.** -/
theorem total_const_eq : (2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) = 247816682 := by
  rw [tailBConst_eq]
  decide

/-- **The closed total fits `jZKShape.qp` (`365,332,542`) with `117,515,860` queries of headroom.** -/
theorem total_const_le : (2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) ≤ jZKShape.qp := by
  have hqp : jZKShape.qp = 365332542 := jZKShape_counts.2.2.2.2
  rw [total_const_eq, hqp]
  decide

/-- **`hbd` at Profile J v2**: `pOC` asks at most `jZKShape.qp = 365,332,542` queries on every input, witness, coins,
and oracle. -/
theorem pOC_bounded {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (W : Unit) (tok : shieldS0.Tok → ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (pOC Lq hL20 R hR hWeights hIn hOut cfg dBase W tok cs).Bounded jZKShape.qp :=
  pOC_bounded_of Lq hL20 R hR hWeights hIn hOut cfg dBase jZKShape.qp
    (fun s t => by rw [tailB_eq]; exact total_const_le) W tok cs

end Bound

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Fixture**: the exact total budget is strictly positive and fits `jZKShape.qp`. -/
theorem ncTotal_pos : 0 < (2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst) := by
  rw [total_const_eq]
  decide

/-- **Failure control**: `jZKShape.qp + 1` exceeds `jZKShape.qp`. -/
theorem ncExceeds_cap : ¬ (jZKShape.qp + 1 ≤ jZKShape.qp) := by
  omega

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = (2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst)
  honestAccepts q := q = 247816682 ∧ 0 < q ∧ q ≤ jZKShape.qp ∧ ¬ (jZKShape.qp + 1 ≤ jZKShape.qp)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 11 + 2 ^ 11) + ((1 + 8) + tailBConst), rfl, total_const_eq, ncTotal_pos, total_const_le, ncExceeds_cap⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTopB
