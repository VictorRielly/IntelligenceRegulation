/-
Complete native endpoint openings from the actual fixed-answer MAH phase.
The original sampled order and repetitions are retained.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShieldU1 ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestOpen (Table MTable)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance NativeSample)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins jInstallFullSaltedDraws jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (AHDraws inputSum outputSum)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (phaseDraws)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (stages_shape head_start_shape)
open private input_config output_config from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts
open private output_params_refl from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Exact native tables on the actual full salted coin installer. -/
theorem full_input_tables (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
    let rnd := jIncCoinsToRand d.input cs.1.1.1.2.1 (cs.1.2 ⟨0, by decide⟩)
    s.input.a = shdP_incTA tok rnd.toR13 ∧ s.input.h = shdP_incTH P.statement P.embeddingDigest tok rnd.toR13 := by
  have h := jComplete_input_tables_exact P hR hw hi ho tok hv (jInstallTowerSalts d cs.2) cs.1
  exact ⟨h.1, h.2.1⟩

theorem full_output_tables (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
    let rnd := jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27, by decide⟩)
    let wit := outcWitness_of_adm P.statement ho tok ⟨P.verdict, hv⟩
    s.output.a = shdP_outcTA P.statement wit rnd ∧
    s.output.h = (fun ch => shdP_outcTH P.statement wit rnd (ch.getD 0 Fp2.zero) (ch.getD 1 Fp2.zero)) := by
  have h := jComplete_output_tables_exact P hR hw hi ho tok hv (jInstallTowerSalts d cs.2) cs.1
  exact ⟨h.1, h.2.1⟩

/-- Proved reference audits, counts and scalar guards of an input phase. -/
structure InputFacts (D : AHDraws) (a h : List Block.ZClaim) : Prop where
  lenA : a.length = 3
  lenH : (h ++ [inputSum]).length = 4
  auditA : auditClaims a (2 ^ 12) 41 (List.range' 33 6) none 39 = .ok ()
  auditH : auditClaims (h ++ [inputSum]) (2 ^ 12) 76 (List.range' 68 6) (some (66, 67)) 74 = .ok ()
  guardA : openingAuditOk D.lamsA D.proxA 41 39 = true
  guardH : openingAuditOk D.lamsH D.proxH 76 74 = true

structure OutputFacts (D : AHDraws) (a h : List Block.ZClaim) : Prop where
  lenA : a.length = 29
  lenH : (h ++ [outputSum]).length = 10
  auditA : auditClaims a (2 ^ 12) 76 (List.range' 16 58) none 74 = .ok ()
  auditH : auditClaims (h ++ [outputSum]) (2 ^ 12) 38 (List.range' 18 18) (some (16, 17)) 36 = .ok ()
  guardA : openingAuditOk D.lamsA D.proxA 76 74 = true
  guardH : openingAuditOk D.lamsH D.proxH 38 36 = true

theorem input_facts {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (M : MTable) (TA TH : Table) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (nF : ℕ) (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts (st.acc.claims.h ++ [inputSum]) = claimParts (refH ++ [inputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (SolB1DCheckDraws.inputAGeom 3) (SolB1DCheckDraws.inputHGeom 4) M TA TH treeM treeA treeH
      nF false inputSum active st).res H v base).1 = some o) :
    InputFacts (phaseDraws v base 4 3 41 3 4 76 4) refA refH := by
  have hm := SolB1DOpenProg.actual_metadata hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (SolB1DCheckDraws.inputAGeom 3) (SolB1DCheckDraws.inputHGeom 4) M TA TH treeM treeA treeH
    nF false inputSum active st H v base o hok
  have ha := hm.2.1.2.1
  have hh := hm.2.2.2.1
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpA] at ha
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpH] at hh
  exact ⟨(SolB1DClaimChecks.claimParts_length hpA).symm.trans hm.2.1.1,
    (SolB1DClaimChecks.claimParts_length hpH).symm.trans hm.2.2.1, ha, hh, hm.2.1.2.2.2, hm.2.2.2.2.2⟩

theorem output_facts {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (M : MTable) (TA TH : Table) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (nF : ℕ) (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts (st.acc.claims.h ++ [outputSum]) = claimParts (refH ++ [outputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (SolB1DCheckDraws.outputAGeom 16) (SolB1DCheckDraws.outputHGeom 5) M TA TH treeM treeA treeH
      nF true outputSum active st).res H v base).1 = some o) :
    OutputFacts (phaseDraws v base 8 29 76 16 10 38 5) refA refH := by
  have hm := SolB1DOpenProg.actual_metadata hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (SolB1DCheckDraws.outputAGeom 16) (SolB1DCheckDraws.outputHGeom 5) M TA TH treeM treeA treeH
    nF true outputSum active st H v base o hok
  have ha := hm.2.1.2.1
  have hh := hm.2.2.2.1
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpA] at ha
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpH] at hh
  exact ⟨(SolB1DClaimChecks.claimParts_length hpA).symm.trans hm.2.1.1,
    (SolB1DClaimChecks.claimParts_length hpH).symm.trans hm.2.2.1, ha, hh, hm.2.1.2.2.2, hm.2.2.2.2.2⟩

/-- The native data object reads only public draws, reference parts and
data-row functions; sample/caches/cursors affect proof fields only. -/
theorem input_data_normal {L : ℕ} (hL : 2 ^ 20 ≤ L)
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
      (shieldConfigR lrV2 P).input.lay.logupSumClaim active st).res H v base).1 = some o)
    (f : InputFacts (phaseDraws v base 4 3 41 3 4 76 4) refA refH) :
    SolB1DEndpointGeom.inputDataDeployedPhase hL P s ch hV verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok =
      SolB1DAHData.inputData P.stageTag P.statement P.embeddingDigest P.inRow ch hV verdict (phaseDraws v base 4 3 41 3 4 76 4) refA refH f.lenH f.auditA f.auditH f.guardA f.guardH := rfl

/-- The native data object reads only public draws, reference parts and
data-row functions; sample/caches/cursors affect proof fields only. -/
theorem output_data_normal {L : ℕ} (hL : 2 ^ 20 ≤ L)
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
      (shieldConfigR lrV2 P).output.lay.logupSumClaim active st).res H v base).1 = some o)
    (f : OutputFacts (phaseDraws v base 8 29 76 16 10 38 5) refA refH) :
    SolB1DEndpointGeom.outputDataDeployedPhase hL P s ch hout verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok =
      SolB1DAHData.outputData P.stageTag P.statement hout P.weightsDigest P.outRow verdict (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 (phaseDraws v base 8 29 76 16 10 38 5) refA refH f.lenH f.auditA f.auditH f.guardA f.guardH := rfl

/-- Complete input A/H wire values from successful ACTUAL MAH execution,
with no separately supplied audit/guard/length or column-equality premise. -/
theorem input_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tag : MTag) (R : ClassifyRunPublicP shieldS0) (emb : Dig) (row : ℕ) (ch : List Fp2)
    (hV : R.inp.V = 131072) (verdict : ℕ) (y : AdmissibleFor R verdict) (rnd0 : IncRandU1)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0, by decide⟩))
    (M : MTable) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (nF : ℕ) (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts (st.acc.claims.h ++ [inputSum]) = claimParts (refH ++ [inputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (SolB1DCheckDraws.inputAGeom 3) (SolB1DCheckDraws.inputHGeom 4) M (shdP_incTA y.val (jIncCoinsToRand rnd0 c l2).toR13) (shdP_incTH R emb y.val (jIncCoinsToRand rnd0 c l2).toR13 ch) treeM treeA treeH nF false inputSum active st).res H v base).1 = some o) :
    let TA := (shdP_incTA y.val (jIncCoinsToRand rnd0 c l2).toR13)
    let TH := (shdP_incTH R emb y.val (jIncCoinsToRand rnd0 c l2).toR13 ch)
    let D := phaseDraws v base 4 3 41 3 4 76 4
    let f := input_facts hL M TA TH treeM treeA treeH nF active st H v base o refA refH hpA hpH hok
    let d := SolB1DAHData.inputData tag R emb row ch hV verdict D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH
    o.aProof = SolB1DAHOpen.openA D refA f.auditA treeA (d.view y c) ∧
    o.hProof = SolB1DAHOpen.openH D (refH ++ [inputSum]) f.lenH f.auditH treeH (d.view y c) := by
  intro TA TH D f d
  have hv := SolB1DOpenProg.actual_values hL shdP_U shdP_hbij 4 3 41 3 4 76 4
    (SolB1DCheckDraws.inputAGeom 3) (SolB1DCheckDraws.inputHGeom 4) M TA TH treeM treeA treeH nF false inputSum active st H v base o hok
  have hlA : D.lamsA.length = 3 := SolB1DFixedDraws.fpVec_length v _ _
  have hlH : D.lamsH.length = 4 := SolB1DFixedDraws.fpVec_length v _ _
  have hpAlen : D.proxA.length = 41 := SolB1DFixedDraws.fpVec_length v _ _
  have hpHlen : D.proxH.length = 76 := SolB1DFixedDraws.fpVec_length v _ _
  have ha := SolB1DAHOpen.input_a_opening tag R emb row ch hV verdict D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH y rnd0 c l2 st.acc.claims.a hpA (f.lenA.trans hlA.symm) hpAlen treeA
  have hh := SolB1DAHOpen.input_h_opening tag R emb row ch hV verdict D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH y rnd0 c l2 (st.acc.claims.h ++ [inputSum]) hpH (f.lenH.trans hlH.symm) hpHlen treeH
  exact ⟨hv.1.trans ha, hv.2.trans hh⟩

/-- Complete output A/H wire values from successful ACTUAL MAH execution,
with no separately supplied audit/guard/length or column-equality premise. -/
theorem output_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (tag : MTag) (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid) (wd : Dig) (row verdict : ℕ)
    (gamma alpha : Fp2) (y : AdmissibleFor R verdict)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27, by decide⟩))
    (M : MTable) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (nF : ℕ) (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts (st.acc.claims.h ++ [outputSum]) = claimParts (refH ++ [outputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (SolB1DCheckDraws.outputAGeom 16) (SolB1DCheckDraws.outputHGeom 5) M (shdP_outcTA R (outcWitness_of_adm R hout (SolB1DAHData.admissibleInput y).val (SolB1DAHData.admissibleInput y).property) (jOutcCoinsToRand c l2)) (shdP_outcTH R (outcWitness_of_adm R hout (SolB1DAHData.admissibleInput y).val (SolB1DAHData.admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha) treeM treeA treeH nF true outputSum active st).res H v base).1 = some o) :
    let TA := (shdP_outcTA R (outcWitness_of_adm R hout (SolB1DAHData.admissibleInput y).val (SolB1DAHData.admissibleInput y).property) (jOutcCoinsToRand c l2))
    let TH := (shdP_outcTH R (outcWitness_of_adm R hout (SolB1DAHData.admissibleInput y).val (SolB1DAHData.admissibleInput y).property) (jOutcCoinsToRand c l2) gamma alpha)
    let D := phaseDraws v base 8 29 76 16 10 38 5
    let f := output_facts hL M TA TH treeM treeA treeH nF active st H v base o refA refH hpA hpH hok
    let d := SolB1DAHData.outputData tag R hout wd row verdict gamma alpha D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH
    o.aProof = SolB1DAHOpen.openA D refA f.auditA treeA (d.view y c) ∧
    o.hProof = SolB1DAHOpen.openH D (refH ++ [outputSum]) f.lenH f.auditH treeH (d.view y c) := by
  intro TA TH D f d
  have hv := SolB1DOpenProg.actual_values hL shdP_U shdP_hbij 8 29 76 16 10 38 5
    (SolB1DCheckDraws.outputAGeom 16) (SolB1DCheckDraws.outputHGeom 5) M TA TH treeM treeA treeH nF true outputSum active st H v base o hok
  have hlA : D.lamsA.length = 29 := SolB1DFixedDraws.fpVec_length v _ _
  have hlH : D.lamsH.length = 10 := SolB1DFixedDraws.fpVec_length v _ _
  have hpAlen : D.proxA.length = 76 := SolB1DFixedDraws.fpVec_length v _ _
  have hpHlen : D.proxH.length = 38 := SolB1DFixedDraws.fpVec_length v _ _
  have ha := SolB1DAHOpen.output_a_opening tag R hout wd row verdict gamma alpha D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH y c l2 st.acc.claims.a hpA (f.lenA.trans hlA.symm) hpAlen treeA
  have hh := SolB1DAHOpen.output_h_opening tag R hout wd row verdict gamma alpha D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH y c l2 (st.acc.claims.h ++ [outputSum]) hpH (f.lenH.trans hlH.symm) hpHlen treeH
  exact ⟨hv.1.trans ha, hv.2.trans hh⟩

/-- Actual full-salted native input phase, at deployed endpoint geometry.
The ordinary reference-parts equalities are supplied by global serving_parts;
all remaining opening checks and lengths are derived internally. -/
theorem full_input_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (ch : List Fp2)
    (hV : P.statement.inp.V = 131072)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
      ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
        (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
        s.input.m s.input.a (s.input.h ch) treeM treeA treeH
        (shieldConfigR lrV2 P).input.lay.nFunctionals false (shieldConfigR lrV2 P).input.lay.logupSumClaim
        active st).res H v base).1 = some o) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
    let D := phaseDraws v base 4 3 41 3 4 76 4
    let y : AdmissibleFor P.statement P.verdict := ⟨tok,hv⟩
    let data := SolB1DEndpointGeom.inputDataDeployedPhase hL P s ch hV P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok
    ∃ f : InputFacts D refA refH,
      o.aProof = SolB1DAHOpen.openA D refA f.auditA treeA (data.view y cs.1.1.1.2.1) ∧
      o.hProof = SolB1DAHOpen.openH D (refH ++ [inputSum]) f.lenH f.auditH treeH (data.view y cs.1.1.1.2.1) := by
  intro s D y data
  have hpH' : claimParts (st.acc.claims.h ++ [inputSum]) = claimParts (refH ++ [inputSum]) := by
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [inputSum.parts]) hpH
  have hraw := hok
  dsimp only at hraw
  rw [SolB1DEndpointGeom.input_geoA lrV2 P, SolB1DEndpointGeom.input_geoH lrV2 P,
    SolB1DEndpointGeom.input_sum_deployed lrV2 P] at hraw
  have ht := full_input_tables P hR hw hi ho tok hv d cs
  rw [ht.1,ht.2] at hraw
  have hval := input_values hL P.stageTag P.statement P.embeddingDigest P.inRow ch hV P.verdict y d.input cs.1.1.1.2.1 (cs.1.2 ⟨0, by decide⟩) s.input.m treeM treeA treeH
    (shieldConfigR lrV2 P).input.lay.nFunctionals active st H v base o refA refH hpA hpH' hraw
  let f := input_facts hL s.input.m (shdP_incTA tok (jIncCoinsToRand d.input cs.1.1.1.2.1 (cs.1.2 ⟨0, by decide⟩)).toR13) (shdP_incTH P.statement P.embeddingDigest tok (jIncCoinsToRand d.input cs.1.1.1.2.1 (cs.1.2 ⟨0, by decide⟩)).toR13 ch) treeM treeA treeH
    (shieldConfigR lrV2 P).input.lay.nFunctionals active st H v base o refA refH hpA hpH' hraw
  have hd : data = SolB1DAHData.inputData P.stageTag P.statement P.embeddingDigest P.inRow ch hV P.verdict D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH :=
    input_data_normal hL P s ch hV P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok f
  refine ⟨f, ?_⟩
  rw [hd]
  exact hval

/-- Actual full-salted native output phase, at deployed endpoint geometry.
The ordinary reference-parts equalities are supplied by global serving_parts;
all remaining opening checks and lengths are derived internally. -/
theorem full_output_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (ch : List Fp2)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
      ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
        s.output.m s.output.a (s.output.h ch) treeM treeA treeH
        (shieldConfigR lrV2 P).output.lay.nFunctionals true (shieldConfigR lrV2 P).output.lay.logupSumClaim
        active st).res H v base).1 = some o) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
    let D := phaseDraws v base 8 29 76 16 10 38 5
    let y : AdmissibleFor P.statement P.verdict := ⟨tok,hv⟩
    let data := SolB1DEndpointGeom.outputDataDeployedPhase hL P s ch ho P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok
    ∃ f : OutputFacts D refA refH,
      o.aProof = SolB1DAHOpen.openA D refA f.auditA treeA (data.view y cs.1.1.1.2.2) ∧
      o.hProof = SolB1DAHOpen.openH D (refH ++ [outputSum]) f.lenH f.auditH treeH (data.view y cs.1.1.1.2.2) := by
  intro s D y data
  have hpH' : claimParts (st.acc.claims.h ++ [outputSum]) = claimParts (refH ++ [outputSum]) := by
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [outputSum.parts]) hpH
  have hraw := hok
  dsimp only at hraw
  rw [SolB1DEndpointGeom.output_geoA lrV2 P, SolB1DEndpointGeom.output_geoH lrV2 P,
    SolB1DEndpointGeom.output_sum_deployed lrV2 P] at hraw
  have ht := full_output_tables P hR hw hi ho tok hv d cs
  rw [ht.1,ht.2] at hraw
  have hval := output_values hL P.stageTag P.statement ho P.weightsDigest P.outRow P.verdict (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 y cs.1.1.1.2.2 (cs.1.2 ⟨27, by decide⟩) s.output.m treeM treeA treeH
    (shieldConfigR lrV2 P).output.lay.nFunctionals active st H v base o refA refH hpA hpH' hraw
  let f := output_facts hL s.output.m (shdP_outcTA P.statement (outcWitness_of_adm P.statement ho tok ⟨P.verdict,hv⟩) (jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27, by decide⟩))) (shdP_outcTH P.statement (outcWitness_of_adm P.statement ho tok ⟨P.verdict,hv⟩) (jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27, by decide⟩)) (OutcV.bga ch).2.1 (OutcV.bga ch).2.2) treeM treeA treeH
    (shieldConfigR lrV2 P).output.lay.nFunctionals active st H v base o refA refH hpA hpH' hraw
  have hd : data = SolB1DAHData.outputData P.stageTag P.statement ho P.weightsDigest P.outRow P.verdict (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 D refA refH f.lenH f.auditA f.auditH f.guardA f.guardH :=
    output_data_normal hL P s ch ho P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok f
  refine ⟨f, ?_⟩
  rw [hd]
  exact hval

/-- Align any actual and chosen-reference endpoint records from their proved
global execution equations, including the exact H-table head challenges. -/
theorem ends_heads_parts {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig)
    (d₁ d₂ : SolB1DGlobalParts.Ends)
    (hd₁ : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v d₁)
    (hd₂ : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v d₂) :
    let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let h₁ := SolB1DRunCuts.headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
    let h₂ := SolB1DRunCuts.headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₁ := mkStartState s₁ h₁.header h₁.source
    let st₂ := mkStartState s₂ h₂.header h₂.source
    d₁.input.am.2.2.1 = d₂.input.am.2.2.1 ∧ d₁.output.am.2.2.1 = d₂.output.am.2.2.1 ∧
    SolB1DCursorParts.ClaimPartsEq
      (cursorOf st₁ d₁.input.slots.2.1 d₁.input.slots.2.2.1 d₁.input.slots.2.2.2).acc.claims
      (cursorOf st₂ d₂.input.slots.2.1 d₂.input.slots.2.2.1 d₂.input.slots.2.2.2).acc.claims ∧
    SolB1DCursorParts.ClaimPartsEq
      (cursorOf d₁.stages.block.1 d₁.output.slots.2.1 d₁.output.slots.2.2.1 d₁.output.slots.2.2.2).acc.claims
      (cursorOf d₂.stages.block.1 d₂.output.slots.2.1 d₂.output.slots.2.2.1 d₂.output.slots.2.2.2).acc.claims := by
  intro s₁ s₂ h₁ h₂ st₁ st₂
  have hs := stages_shape hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v
    d₁.stages d₂.stages hd₁.1 hd₂.1
  have hstart := head_start_shape hL cfg hdom hsh cs₁ cs₂ s₁ s₂ (verdictOf x₁) (verdictOf x₂) H v
  have hC := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hi₂ := input_config hL hC cs₂ s₂ true st₂ H v jInBase d₂.input hd₂.2.1
  have ho₂ := output_config hL hC cs₂ s₂ true d₂.stages.block.1 H v jOutBase d₂.output hd₂.2.2.1
  have hi := SolB1DCursorParts.input_prefix_shape hL (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x₁)))
    cs₁ cs₂ s₁ s₂ true hstart H v jInBase d₁.input d₂.input hd₁.2.1 hi₂
  have ho := SolB1DCursorParts.output_prefix_shape hL
    (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁))) (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (output_params_refl _) cs₁ cs₂ s₁ s₂ true hs.2 H v jOutBase d₁.output d₂.output hd₁.2.2.1 ho₂
  exact ⟨hi.1, ho.1, SolB1DCursorParts.claimParts_of_cursor hi.2.1, SolB1DCursorParts.claimParts_of_cursor ho.2.1⟩

theorem fixtureInputFacts : InputFacts SolB1DAHData.fixtureInputDraws
    (SolB1DAHData.fixtureClaims 33 3) (SolB1DAHData.fixtureClaims 68 3) :=
  ⟨by decide, SolB1DAHData.fixture_input_len, SolB1DAHData.fixture_input_auditA,
    SolB1DAHData.fixture_input_auditH, SolB1DAHData.fixture_input_openA, SolB1DAHData.fixture_input_openH⟩

theorem fixtureOutputFacts : OutputFacts SolB1DAHData.fixtureOutputDraws
    (SolB1DAHData.fixtureClaims 16 29) (SolB1DAHData.fixtureClaims 18 9) :=
  ⟨by decide, SolB1DAHData.fixture_output_len, SolB1DAHData.fixture_output_auditA,
    SolB1DAHData.fixture_output_auditH, SolB1DAHData.fixture_output_openA, SolB1DAHData.fixture_output_openH⟩

open AdmTokSJ
open SolB1DAHData
open SolB1DAHRows
open SolB1DAHRead
open SolB1DAHOpen

/-- Concrete native views retain all256 repeated sample columns; selecting
only the distinct auxiliary columns changes the actual wire opening. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧
    InputFacts SolB1DAHData.fixtureInputDraws (SolB1DAHData.fixtureClaims 33 3) (SolB1DAHData.fixtureClaims 68 3) ∧
    OutputFacts SolB1DAHData.fixtureOutputDraws (SolB1DAHData.fixtureClaims 16 29) (SolB1DAHData.fixtureClaims 18 9)
  honestAccepts _ :=
    (∀ tree : MerkleLevels 14, tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) fixtureInputDraws.lamsA fixtureInputDraws.proxA fixtureInputDraws.idxA tree =
      openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (∀ tree : MerkleLevels 14, tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) fixtureInputDraws.lamsH fixtureInputDraws.proxH fixtureInputDraws.idxH tree =
      openH fixtureInputDraws ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH tree ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (∀ tree : MerkleLevels 14, tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) fixtureOutputDraws.lamsA fixtureOutputDraws.proxA fixtureOutputDraws.idxA tree =
      openA fixtureOutputDraws (fixtureClaims 16 29) fixture_output_auditA tree ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (∀ tree : MerkleLevels 14, tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) fixtureOutputDraws.lamsH fixtureOutputDraws.proxH fixtureOutputDraws.idxH tree =
      openH fixtureOutputDraws ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH tree ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (∀ tree : MerkleLevels 14, ¬ ((openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
      (fixtureInputData.view fixtureInput fixtureCoins)).columns.map Block.Column.j).Nodup) ∧
    (∀ tree : MerkleLevels 14, openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
        (fixtureInputData.view fixtureInput fixtureCoins) ≠
      auxA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA tree
        (fixtureInputData.view fixtureInput fixtureCoins))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨AdmTokSJ.admTokS_admissible, fixtureInputFacts, fixtureOutputFacts⟩,
    SolB1DAHOpen.fixture_input_a_opening, SolB1DAHOpen.fixture_input_h_opening, SolB1DAHOpen.fixture_output_a_opening, SolB1DAHOpen.fixture_output_h_opening, SolB1DAHOpen.fixture_original_repeats, SolB1DAHOpen.fixture_auxiliary_wrong⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues
