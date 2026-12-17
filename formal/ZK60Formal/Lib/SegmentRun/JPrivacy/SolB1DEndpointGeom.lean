/-
One-sided deployed endpoint geometry and native data constructors from
actual fixed-answer opening phases. The layouts are normalized directly.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DStageCuts
import ZK60Formal.HonestShieldU1RunProg

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndpointGeom

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShieldU1
open ZK60.ProtocolClassify
open ZK60.HonestOpen (Table MTable)
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance NativeSample)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws
  (inputAGeom inputHGeom outputAGeom outputHGeom)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (inputSum outputSum)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)
open private shdU1_incLay_audit_nums from ZK60Formal.HonestShieldU1RunProg

/-- Input geometry's numeric fields, at the public layout itself. -/
theorem input_lay_nums (R : ClassifyRunPublicP shieldS0) (emb : Dig) (embF : List Fp2 → List Fp2) :
    let L := incLay (shdP_incPub R emb embF) 14
    L.aRows = 41 ∧ L.aProx = 39 ∧ L.aSiteRows = List.range' 33 6 ∧
    L.hRows = 76 ∧ L.hProx = 74 ∧ L.hSiteRows = List.range' 68 6 ∧ L.hURows = (66, 67) := by
  obtain ⟨ha, hap, has, hh, hhp, hhs, hu, -⟩ := shdU1_incLay_audit_nums R emb embF
  exact ⟨ha, hap, has, hh, hhp, hhs, hu⟩

/-- Updating the public verdict does not affect the layout geometry. -/
theorem output_lay_verdict (O : OutcPub) (verdict bLog : ℕ) :
    outcLay (rcVerdict O verdict) bLog = outcLay O bLog := rfl

theorem output_lay_nums (R : ClassifyRunPublicP shieldS0) (wd : Dig) :
    let L := outcLay (shdP_outcPub R wd) 14
    L.aRows = 76 ∧ L.aProx = 74 ∧ L.aSiteRows = List.range' 16 58 ∧
    L.hRows = 38 ∧ L.hProx = 36 ∧ L.hSiteRows = List.range' 18 18 ∧ L.hURows = (16, 17) := by
  intro L
  have hn := shdP_outcLay_nums R wd
  have hlog : L.logN = 12 := rfl
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs R wd
  have haL : L.aLog = [1, 1] ++ List.replicate 14 12 := by
    change [OutcPub.toLog, OutcPub.toLog, (shdP_outcPub R wd).llo] ++
      List.replicate 12 (shdP_outcPub R wd).ldo ++ [(shdP_outcPub R wd).ltab] = _
    rw [hllo, hldo, hltab]
    rfl
  have hhL : L.hLog = List.replicate 9 12 := by
    change [(shdP_outcPub R wd).llo] ++ List.replicate 6 (shdP_outcPub R wd).ldo ++
      [(shdP_outcPub R wd).ltab, 12] = _
    rw [hllo, hldo, hltab]
    rfl
  have haR : L.aRowsL = List.replicate 16 1 := by unfold Lay.aRowsL; rw [haL, hlog]; decide
  have hhR : L.hRowsL = List.replicate 9 1 := by unfold Lay.hRowsL; rw [hhL, hlog]; decide
  have haM : L.aMaskBase = 16 := by unfold Lay.aMaskBase Lay.aDataRows; rw [haR]; rfl
  have hhM : L.hMaskBase = 18 := by unfold Lay.hMaskBase Lay.hDataRows; rw [hhR]; rfl
  have haP : L.aProx = 74 := by have h := hn.1; change L.aProx + 2 = 76 at h; omega
  have hhP : L.hProx = 36 := by have h := hn.2.1; change L.hProx + 2 = 38 at h; omega
  have hOff : L.hOff 8 = (65536, 69632) := by unfold Lay.hOff Lay.n; rw [hhR, hlog]; rfl
  refine ⟨hn.1, haP, ?_, hn.2.1, hhP, ?_, ?_⟩
  · unfold Lay.aSiteRows; rw [haM, haP]
  · unfold Lay.hSiteRows; rw [hhM, hhP]
  · unfold Lay.hURows Lay.n
    rw [show L.hU = 8 from rfl, hOff, hlog]
    rfl

/-- One deployed record projection at a time; no legacy record comparison. -/
theorem input_lay_actual (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).input.lay = incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14 := rfl

theorem output_lay_actual (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).output.lay =
      outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14 := rfl

theorem input_geoA (lr : LeafRule) (P : ShieldInstance) :
    QLInC.geoA (shieldConfigR lr P).input = inputAGeom 3 := by
  unfold QLInC.geoA
  rw [input_lay_actual]
  obtain ⟨ha, hap, has, hh, hhp, hhs, hu⟩ := input_lay_nums P.statement P.embeddingDigest P.embeddingFold
  rw [ha, has, hap]
  rfl

theorem input_geoH (lr : LeafRule) (P : ShieldInstance) :
    QLInC.geoH (shieldConfigR lr P).input = inputHGeom 4 := by
  unfold QLInC.geoH
  rw [input_lay_actual]
  obtain ⟨ha, hap, has, hh, hhp, hhs, hu⟩ := input_lay_nums P.statement P.embeddingDigest P.embeddingFold
  rw [hh, hhs, hu, hhp]
  rfl

theorem output_geoA (lr : LeafRule) (P : ShieldInstance) :
    QLOutC.geoA (shieldConfigR lr P).output = outputAGeom 16 := by
  unfold QLOutC.geoA
  rw [output_lay_actual, output_lay_verdict]
  obtain ⟨ha, hap, has, hh, hhp, hhs, hu⟩ := output_lay_nums P.statement P.weightsDigest
  rw [ha, has, hap]
  rfl

theorem output_geoH (lr : LeafRule) (P : ShieldInstance) :
    QLOutC.geoH (shieldConfigR lr P).output = outputHGeom 5 := by
  unfold QLOutC.geoH
  rw [output_lay_actual, output_lay_verdict]
  obtain ⟨ha, hap, has, hh, hhp, hhs, hu⟩ := output_lay_nums P.statement P.weightsDigest
  rw [hh, hhs, hu, hhp]
  rfl

theorem input_sum_deployed (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).input.lay.logupSumClaim = inputSum := by
  rw [input_lay_actual]
  exact SolB1DAHData.input_public_sum P.statement P.embeddingDigest P.embeddingFold 14

theorem output_sum_deployed (lr : LeafRule) (P : ShieldInstance) :
    (shieldConfigR lr P).output.lay.logupSumClaim = outputSum := by
  rw [output_lay_actual]
  exact SolB1DAHData.output_public_sum P.statement P.weightsDigest P.verdict 14

/-- Native input data from the deployed phase. Geometry, sum-claim metadata,
audits, coefficient guards and H length are derived rather than supplied. -/
noncomputable def inputDataDeployedPhase {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (ch : List Fp2) (hV : P.statement.inp.V = 131072)
    (verdict : ℕ) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig)
    (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      s.input.m s.input.a (s.input.h ch) treeM treeA treeH
      (shieldConfigR lrV2 P).input.lay.nFunctionals false
      (shieldConfigR lrV2 P).input.lay.logupSumClaim active st).res H v base).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor P.statement verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 := by
  have hpH' : claimParts (st.acc.claims.h ++ [(shieldConfigR lrV2 P).input.lay.logupSumClaim]) =
      claimParts (refH ++ [inputSum]) := by
    rw [input_sum_deployed lrV2 P]
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [inputSum.parts]) hpH
  have hphase := hok
  rw [input_geoA lrV2 P, input_geoH lrV2 P] at hphase
  exact SolB1DOpenProg.inputDataFromPhase hL P.stageTag P.statement P.embeddingDigest P.inRow ch hV
    verdict 4 3 4 (shieldConfigR lrV2 P).input.lay.nFunctionals
    s.input.m s.input.a (s.input.h ch) treeM treeA treeH false
    (shieldConfigR lrV2 P).input.lay.logupSumClaim active st H v base o refA refH hpA hpH' hphase

/-- The output factory also fixes gamma and alpha to their actual head draws. -/
noncomputable def outputDataDeployedPhase {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (ch : List Fp2) (hout : P.statement.out.Valid)
    (verdict : ℕ) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig)
    (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      s.output.m s.output.a (s.output.h ch) treeM treeA treeH
      (shieldConfigR lrV2 P).output.lay.nFunctionals true
      (shieldConfigR lrV2 P).output.lay.logupSumClaim active st).res H v base).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor P.statement verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 := by
  have hpH' : claimParts (st.acc.claims.h ++ [(shieldConfigR lrV2 P).output.lay.logupSumClaim]) =
      claimParts (refH ++ [outputSum]) := by
    rw [output_sum_deployed lrV2 P]
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [outputSum.parts]) hpH
  have hphase := hok
  rw [output_geoA lrV2 P, output_geoH lrV2 P] at hphase
  exact SolB1DOpenProg.outputDataFromPhase hL P.stageTag P.statement hout P.weightsDigest P.outRow
    verdict (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 16 5 (shieldConfigR lrV2 P).output.lay.nFunctionals
    s.output.m s.output.a (s.output.h ch) treeM treeA treeH true
    (shieldConfigR lrV2 P).output.lay.logupSumClaim active st H v base o refA refH hpA hpH' hphase

/-- The fixture uses the actual deployed configuration at a nonempty admitted
domain; only the geometry and audit are tested here, not a production run. -/
@[irreducible] def fixtureP : ShieldInstance :=
  (DeployedV2Inst.jDeployedConfigS AdmTokSJ.admRunS).P₀

theorem fixture_statement : fixtureP.statement = AdmTokSJ.admRunS := by
  unfold fixtureP
  exact (DeployedV2Inst.jDeployedConfigS AdmTokSJ.admRunS).hStmt₀

theorem fixture_geometry :
    QLInC.geoA (shieldConfigR lrV2 fixtureP).input = inputAGeom 3 ∧
    QLInC.geoH (shieldConfigR lrV2 fixtureP).input = inputHGeom 4 ∧
    QLOutC.geoA (shieldConfigR lrV2 fixtureP).output = outputAGeom 16 ∧
    QLOutC.geoH (shieldConfigR lrV2 fixtureP).output = outputHGeom 5 :=
  ⟨input_geoA lrV2 fixtureP, input_geoH lrV2 fixtureP,
    output_geoA lrV2 fixtureP, output_geoH lrV2 fixtureP⟩

theorem fixture_sums :
    (shieldConfigR lrV2 fixtureP).input.lay.logupSumClaim = inputSum ∧
    (shieldConfigR lrV2 fixtureP).output.lay.logupSumClaim = outputSum :=
  ⟨input_sum_deployed lrV2 fixtureP, output_sum_deployed lrV2 fixtureP⟩

theorem fixture_input_audit :
    auditClaims (SolB1DAHData.fixtureClaims 33 3) (2 ^ 12)
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).rows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).siteRows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).sumRows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).prox = .ok () := by
  rw [input_geoA lrV2 fixtureP]
  exact SolB1DAHData.fixture_input_auditA

set_option maxRecDepth 12000 in
/-- The same audited three claims have only one group, so the deployed
three-group precheck refuses; audit acceptance alone is insufficient. -/
theorem fixture_group_refuses :
    (SolB1DCheckDraws.openingPrecheck (QLInC.geoA (shieldConfigR lrV2 fixtureP).input) 12
      (SolB1DAHData.fixtureClaims 33 3)).isOk = false := by
  rw [input_geoA lrV2 fixtureP]
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fixtureP.statement = AdmTokSJ.admRunS ∧
    classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧ AdmTokSJ.admRunS.inp.V = 131072
  honestAccepts _ :=
    (QLInC.geoA (shieldConfigR lrV2 fixtureP).input = inputAGeom 3 ∧
      QLInC.geoH (shieldConfigR lrV2 fixtureP).input = inputHGeom 4 ∧
      QLOutC.geoA (shieldConfigR lrV2 fixtureP).output = outputAGeom 16 ∧
      QLOutC.geoH (shieldConfigR lrV2 fixtureP).output = outputHGeom 5) ∧
    ((shieldConfigR lrV2 fixtureP).input.lay.logupSumClaim = inputSum ∧
      (shieldConfigR lrV2 fixtureP).output.lay.logupSumClaim = outputSum) ∧
    auditClaims (SolB1DAHData.fixtureClaims 33 3) (2 ^ 12)
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).rows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).siteRows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).sumRows
      (QLInC.geoA (shieldConfigR lrV2 fixtureP).input).prox = .ok () ∧
    (SolB1DCheckDraws.openingPrecheck (QLInC.geoA (shieldConfigR lrV2 fixtureP).input) 12
      (SolB1DAHData.fixtureClaims 33 3)).isOk = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_statement, AdmTokSJ.admTokS_admissible, AdmTokSJ.admRunS_V⟩,
    fixture_geometry, fixture_sums, fixture_input_audit, fixture_group_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndpointGeom
