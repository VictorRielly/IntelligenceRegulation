/-
Complete actual endpoint opening values at the exact chosen-reference views.
Native tables remain behind the existing generic phase equations.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DViewTransport
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues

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
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain JEndpointPcsSpec)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts
  (NativeAH Ends EndsOk accepted_ends)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (AHDraws)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues (InputFacts OutputFacts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

open private fromAdmissible_input_eq fromAdmissible_output_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open private input_slots_res output_slots_res from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open ProverTower (Committed)
open private commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InStageCuts OutStageCuts InPrefixOk OutPrefixOk inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewTransport hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (phaseDraws)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (inputSum outputSum)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHOpen (openA openH)

theorem canonical_input_projection (P : ShieldInstance) (hV : P.statement.inp.V = 131072) (hout : P.statement.out.Valid)
    (chI chO : List Fp2) (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi : InputFacts di ia ih) (fo : OutputFacts do_ oa oh) :
    (canonicalAH P hV hout chI chO di do_ ia ih oa oh fi fo).input =
      SolB1DAHData.inputData P.stageTag P.statement P.embeddingDigest P.inRow chI hV P.verdict
        di ia ih fi.lenH fi.auditA fi.auditH fi.guardA fi.guardH := by
  dsimp only [canonicalAH]

theorem canonical_output_projection (P : ShieldInstance) (hV : P.statement.inp.V = 131072) (hout : P.statement.out.Valid)
    (chI chO : List Fp2) (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi : InputFacts di ia ih) (fo : OutputFacts do_ oa oh) :
    (canonicalAH P hV hout chI chO di do_ ia ih oa oh fi fo).output =
      SolB1DAHData.outputData P.stageTag P.statement hout P.weightsDigest P.outRow P.verdict
        (OutcV.bga chO).2.1 (OutcV.bga chO).2.2 do_ oa oh fo.lenH fo.auditA fo.auditH fo.guardA fo.guardH := by
  dsimp only [canonicalAH]

theorem input_reference_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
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
        active st).res H v base).1 = some o)
    (Q : ShieldInstance) (hPQ : P = Q) (hVQ : Q.statement.inp.V = 131072) (hoQ : Q.statement.out.Valid)
    (chQ chOther : List Fp2) (hch : ch = chQ) (Dother : AHDraws) (otherA otherH : List Block.ZClaim)
    (fiQ : InputFacts (phaseDraws v base 4 3 41 3 4 76 4) refA refH)
    (foQ : OutputFacts Dother otherA otherH)
    (yQ : AdmissibleFor Q.statement Q.verdict) (hy : tok = yQ.val) :
    let D := phaseDraws v base 4 3 41 3 4 76 4
    let dataQ := canonicalAH Q hVQ hoQ chQ chOther D Dother refA refH otherA otherH fiQ foQ
    o.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) D refA fiQ.auditA treeA (dataQ.input.view yQ cs.1.1.1.2.1) ∧
      o.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) D (refH ++ [inputSum]) fiQ.lenH fiQ.auditH treeH (dataQ.input.view yQ cs.1.1.1.2.1) := by
  intro D dataQ
  let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
  let y : AdmissibleFor P.statement P.verdict := ⟨tok,hv⟩
  obtain ⟨f,ha,hh⟩ := SolB1DPhaseValues.full_input_values hL P hR hw hi ho tok hv d cs ch hV treeM treeA treeH active st H v base o refA refH hpA hpH hok
  have hn := SolB1DPhaseValues.input_data_normal hL P s ch hV P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok f
  have hp := canonical_input_projection P hV ho ch chOther D Dother refA refH otherA otherH f foQ
  have hn' := hn.trans hp.symm
  have he := congrArg (fun data : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict)
    ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => data.view y cs.1.1.1.2.1) hn'
  have hc := canonicalAH_input_view_congr hPQ hV hVQ ho hoQ ch chQ chOther chOther hch rfl D Dother refA refH otherA otherH f fiQ foQ foQ y yQ hy cs.1.1.1.2.1
  have hview := he.trans hc
  exact ⟨ha.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) D refA fiQ.auditA treeA z) hview),
    hh.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) D (refH ++ [inputSum]) fiQ.lenH fiQ.auditH treeH z) hview)⟩

theorem output_reference_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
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
        active st).res H v base).1 = some o)
    (Q : ShieldInstance) (hPQ : P = Q) (hVQ : Q.statement.inp.V = 131072) (hoQ : Q.statement.out.Valid)
    (chQ chOther : List Fp2) (hch : ch = chQ) (Dother : AHDraws) (otherA otherH : List Block.ZClaim)
    (hVP : P.statement.inp.V = 131072)
    (fiQ : InputFacts Dother otherA otherH)
    (foQ : OutputFacts (phaseDraws v base 8 29 76 16 10 38 5) refA refH)
    (yQ : AdmissibleFor Q.statement Q.verdict) (hy : tok = yQ.val) :
    let D := phaseDraws v base 8 29 76 16 10 38 5
    let dataQ := canonicalAH Q hVQ hoQ chOther chQ Dother D otherA otherH refA refH fiQ foQ
    o.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) D refA foQ.auditA treeA (dataQ.output.view yQ cs.1.1.1.2.2) ∧
      o.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) D (refH ++ [outputSum]) foQ.lenH foQ.auditH treeH (dataQ.output.view yQ cs.1.1.1.2.2) := by
  intro D dataQ
  let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
  let y : AdmissibleFor P.statement P.verdict := ⟨tok,hv⟩
  obtain ⟨f,ha,hh⟩ := SolB1DPhaseValues.full_output_values hL P hR hw hi ho tok hv d cs ch treeM treeA treeH active st H v base o refA refH hpA hpH hok
  have hn := SolB1DPhaseValues.output_data_normal hL P s ch ho P.verdict treeM treeA treeH active st H v base o refA refH hpA hpH hok f
  have hp := canonical_output_projection P hVP ho chOther ch Dother D otherA otherH refA refH fiQ f
  have hn' := hn.trans hp.symm
  have he := congrArg (fun data : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict)
    ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => data.view y cs.1.1.1.2.2) hn'
  have hc := canonicalAH_output_view_congr hPQ hVP hVQ ho hoQ chOther chOther ch chQ rfl hch Dother D otherA otherH refA refH fiQ fiQ f foQ y yQ hy cs.1.1.1.2.2
  have hview := he.trans hc
  exact ⟨ha.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) D refA foQ.auditA treeA z) hview),
    hh.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) D (refH ++ [outputSum]) foQ.lenH foQ.auditH treeH z) hview)⟩

theorem sample_input_draws (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d₁ d₂ : ShieldSample.Draws) (hd : d₁.input = d₂.input) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d₁).input =
      (ShieldSample.fromAdmissible P hR hw hi ho tok hv d₂).input := by
  rw [fromAdmissible_input_eq, fromAdmissible_input_eq, hd]

theorem sample_output_draws (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d₁ d₂ : ShieldSample.Draws) (hd : d₁.output = d₂.output) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv d₁).output =
      (ShieldSample.fromAdmissible P hR hw hi ho tok hv d₂).output := by
  rw [fromAdmissible_output_eq, fromAdmissible_output_eq, hd]

theorem sourcePads_input {E : JEndpointPcsSpec}
    (d : ShieldSample.Draws) (z : NativeSourceAndTrace.JNativeL1Coins E rJ tJ rB tB) :
    (DeployedV2.jInstallSourcePads d z).input = d.input := by
  dsimp only [DeployedV2.jInstallSourcePads]

theorem sourcePads_output {E : JEndpointPcsSpec}
    (d : ShieldSample.Draws) (z : NativeSourceAndTrace.JNativeL1Coins E rJ tJ rB tB) :
    (DeployedV2.jInstallSourcePads d z).output = d.output := by
  dsimp only [DeployedV2.jInstallSourcePads]

/-- Installing the deployed source pads preserves both entire endpoint samples. -/
theorem sampleS_endpoints (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)
    let t := ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)
    s.input = t.input ∧ s.output = t.output :=
  ⟨sample_input_draws P hR hw hi ho tok hv _ _ (sourcePads_input _ cs.1.1),
    sample_output_draws P hR hw hi ho tok hv _ _ (sourcePads_output _ cs.1.1)⟩

theorem inputS_reference_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (ch : List Fp2)
    (hV : P.statement.inp.V = 131072)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)
      ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
        (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
        s.input.m s.input.a (s.input.h ch) treeM treeA treeH
        (shieldConfigR lrV2 P).input.lay.nFunctionals false (shieldConfigR lrV2 P).input.lay.logupSumClaim
        active st).res H v base).1 = some o)
    (Q : ShieldInstance) (hPQ : P = Q) (hVQ : Q.statement.inp.V = 131072) (hoQ : Q.statement.out.Valid)
    (chQ chOther : List Fp2) (hch : ch = chQ) (Dother : AHDraws) (otherA otherH : List Block.ZClaim)
    (fiQ : InputFacts (phaseDraws v base 4 3 41 3 4 76 4) refA refH)
    (foQ : OutputFacts Dother otherA otherH)
    (yQ : AdmissibleFor Q.statement Q.verdict) (hy : tok = yQ.val) :
    let D := phaseDraws v base 4 3 41 3 4 76 4
    let dataQ := canonicalAH Q hVQ hoQ chQ chOther D Dother refA refH otherA otherH fiQ foQ
    o.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) D refA fiQ.auditA treeA (dataQ.input.view yQ cs.1.1.1.2.1) ∧
      o.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) D (refH ++ [inputSum]) fiQ.lenH fiQ.auditH treeH (dataQ.input.view yQ cs.1.1.1.2.1) := by
  intro D dataQ
  have ht := sampleS_endpoints P hR hw hi ho tok hv d cs
  have he := congrArg (fun I : OpeningBackends.StageTables =>
    ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      I.m I.a (I.h ch) treeM treeA treeH (shieldConfigR lrV2 P).input.lay.nFunctionals
      false (shieldConfigR lrV2 P).input.lay.logupSumClaim active st).res H v base).1) ht.1
  have hplain := he.symm.trans hok
  exact input_reference_values hL P hR hw hi ho tok hv d cs ch hV treeM treeA treeH active st H v base o refA refH hpA hpH hplain
    Q hPQ hVQ hoQ chQ chOther hch Dother otherA otherH fiQ foQ yQ hy

theorem outputS_reference_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement) (hw : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) (ch : List Fp2)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (refA refH : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts refA)
    (hpH : claimParts st.acc.claims.h = claimParts refH)
    (hok : let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)
      ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
        (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
        s.output.m s.output.a (s.output.h ch) treeM treeA treeH
        (shieldConfigR lrV2 P).output.lay.nFunctionals true (shieldConfigR lrV2 P).output.lay.logupSumClaim
        active st).res H v base).1 = some o)
    (Q : ShieldInstance) (hPQ : P = Q) (hVQ : Q.statement.inp.V = 131072) (hoQ : Q.statement.out.Valid)
    (chQ chOther : List Fp2) (hch : ch = chQ) (Dother : AHDraws) (otherA otherH : List Block.ZClaim)
    (hVP : P.statement.inp.V = 131072)
    (fiQ : InputFacts Dother otherA otherH)
    (foQ : OutputFacts (phaseDraws v base 8 29 76 16 10 38 5) refA refH)
    (yQ : AdmissibleFor Q.statement Q.verdict) (hy : tok = yQ.val) :
    let D := phaseDraws v base 8 29 76 16 10 38 5
    let dataQ := canonicalAH Q hVQ hoQ chOther chQ Dother D otherA otherH refA refH fiQ foQ
    o.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) D refA foQ.auditA treeA (dataQ.output.view yQ cs.1.1.1.2.2) ∧
      o.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) D (refH ++ [outputSum]) foQ.lenH foQ.auditH treeH (dataQ.output.view yQ cs.1.1.1.2.2) := by
  intro D dataQ
  have ht := sampleS_endpoints P hR hw hi ho tok hv d cs
  have he := congrArg (fun I : OpeningBackends.StageTables =>
    ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      I.m I.a (I.h ch) treeM treeA treeH (shieldConfigR lrV2 P).output.lay.nFunctionals
      true (shieldConfigR lrV2 P).output.lay.logupSumClaim active st).res H v base).1) ht.2
  have hplain := he.symm.trans hok
  exact output_reference_values hL P hR hw hi ho tok hv d cs ch treeM treeA treeH active st H v base o refA refH hpA hpH hplain
    Q hPQ hVQ hoQ chQ chOther hch Dother otherA otherH hVP fiQ foQ yQ hy

theorem ends_reference_values {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig)
    (d₁ d₂ : SolB1DGlobalParts.Ends)
    (hd₁ : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v d₁)
    (hd₂ : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v d₂)
    (y : AdmissibleFor (dInstStatic cfg (verdictOf x₂)).statement (verdictOf x₂))
    (hy : x₁.val = y.val) :
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let h₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₂ := mkStartState s₂ h₂.header h₂.source
    let ci₂ := cursorOf st₂ d₂.input.slots.2.1 d₂.input.slots.2.2.1 d₂.input.slots.2.2.2
    let co₂ := cursorOf d₂.stages.block.1 d₂.output.slots.2.1 d₂.output.slots.2.2.1 d₂.output.slots.2.2.2
    let Di := phaseDraws v jInOpenBase 4 3 41 3 4 76 4
    let Do := phaseDraws v jOutOpenBase 8 29 76 16 10 38 5
    let data := rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x₂ cs₂ H v d₂ hd₂
    ∃ (fi : InputFacts Di ci₂.acc.claims.a ci₂.acc.claims.h)
      (fo : OutputFacts Do co₂.acc.claims.a co₂.acc.claims.h),
      d₁.inOpen.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di ci₂.acc.claims.a fi.auditA d₁.input.am.1 (data.input.view y cs₁.1.1.1.2.1) ∧
      d₁.inOpen.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (ci₂.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH d₁.input.slots.1 (data.input.view y cs₁.1.1.1.2.1) ∧
      d₁.outOpen.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do co₂.acc.claims.a fo.auditA d₁.output.am.1 (data.output.view y cs₁.1.1.1.2.2) ∧
      d₁.outOpen.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (co₂.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH d₁.output.slots.1 (data.output.view y cs₁.1.1.1.2.2) := by
  intro s₂ h₂ st₂ ci₂ co₂ Di Do data
  let P₁ := dInstStatic cfg (verdictOf x₁)
  let P₂ := dInstStatic cfg (verdictOf x₂)
  let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
  let h₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
  let st₁ := mkStartState s₁ h₁.header h₁.source
  let ci₁ := cursorOf st₁ d₁.input.slots.2.1 d₁.input.slots.2.2.1 d₁.input.slots.2.2.2
  let co₁ := cursorOf d₁.stages.block.1 d₁.output.slots.2.1 d₁.output.slots.2.2.1 d₁.output.slots.2.2.2
  have hp := SolB1DPhaseValues.ends_heads_parts hL R hR hW hIn hOut cfg hdom hsh dBase
    x₁ x₂ hv cs₁ cs₂ H v d₁ d₂ hd₁ hd₂
  obtain ⟨fi,fo,hn⟩ := rawAH_normal hL R hR hW hIn hOut hV cfg hdom hsh dBase x₂ cs₂ H v d₂ hd₂
  have hPQ : P₁ = P₂ := congrArg (dInstStatic cfg) hv
  have hi := inputS_reference_values hL P₁ (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x₁.val (cfg.hStmt₀.symm ▸ hvOf x₁) dBase cs₁
    d₁.input.am.2.2.1 (cfg.hStmt₀.symm ▸ hV) d₁.input.am.2.1 d₁.input.am.1 d₁.input.slots.1
    d₁.input.slots.2.2.1.isSome ci₁ H v jInOpenBase d₁.inOpen ci₂.acc.claims.a ci₂.acc.claims.h
    hp.2.2.1.a hp.2.2.1.h hd₁.2.2.2.2.1 P₂ hPQ (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    d₂.input.am.2.2.1 d₂.output.am.2.2.1 hp.1 Do co₂.acc.claims.a co₂.acc.claims.h fi fo y hy
  have ho := outputS_reference_values hL P₁ (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x₁.val (cfg.hStmt₀.symm ▸ hvOf x₁) dBase cs₁
    d₁.output.am.2.2.1 d₁.output.am.2.1 d₁.output.am.1 d₁.output.slots.1
    d₁.output.slots.2.2.1.isSome co₁ H v jOutOpenBase d₁.outOpen co₂.acc.claims.a co₂.acc.claims.h
    hp.2.2.2.a hp.2.2.2.h hd₁.2.2.2.2.2.2.2 P₂ hPQ (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    d₂.output.am.2.2.1 d₂.input.am.2.2.1 hp.2.1 Di ci₂.acc.claims.a ci₂.acc.claims.h (cfg.hStmt₀.symm ▸ hV) fi fo y hy
  have hvi := congrArg (fun z : NativeAH P₂.statement P₂.verdict => z.input.view y cs₁.1.1.1.2.1) hn
  have hvo := congrArg (fun z : NativeAH P₂.statement P₂.verdict => z.output.view y cs₁.1.1.1.2.2) hn
  refine ⟨fi,fo,?_,?_,?_,?_⟩
  · exact hi.1.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 =>
      openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di ci₂.acc.claims.a fi.auditA d₁.input.am.1 z) hvi.symm)
  · exact hi.2.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 =>
      openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (ci₂.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH d₁.input.slots.1 z) hvi.symm)
  · exact ho.1.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 =>
      openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do co₂.acc.claims.a fo.auditA d₁.output.am.1 z) hvo.symm)
  · exact ho.2.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 =>
      openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (co₂.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH d₁.output.slots.1 z) hvo.symm)

theorem total_opening_values {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let x := SolB1DGlobalParts.asAdm y
    let xr := SolB1DGlobalParts.asAdm (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))
    let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
    let ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
    let dr := chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
    let sr := dSampleStatic R hR hW hIn hOut cfg dBase xr cr
    let hr := headAt hL cfg hdom hsh cr sr (verdictOf xr) (fun _ => zeroDig) (extend v)
    let str := mkStartState sr hr.header hr.source
    let cir := cursorOf str dr.input.slots.2.1 dr.input.slots.2.2.1 dr.input.slots.2.2.2
    let cor := cursorOf dr.stages.block.1 dr.output.slots.2.1 dr.output.slots.2.2.1 dr.output.slots.2.2.2
    let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
    let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
    let data := SolB1DGlobalParts.nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict
    ∃ d : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) d ∧
      ∃ (fi : InputFacts Di cir.acc.claims.a cir.acc.claims.h)
        (fo : OutputFacts Do cor.acc.claims.a cor.acc.claims.h),
      d.inOpen.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di cir.acc.claims.a fi.auditA d.input.am.1 (data.input.view y cs.1.1.1.2.1) ∧
      d.inOpen.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (cir.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH d.input.slots.1 (data.input.view y cs.1.1.1.2.1) ∧
      d.outOpen.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do cor.acc.claims.a fo.auditA d.output.am.1 (data.output.view y cs.1.1.1.2.2) ∧
      d.outOpen.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (cor.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH d.output.slots.1 (data.output.view y cs.1.1.1.2.2) := by
  intro x xr cr ar dr sr hr str cir cor Di Do data
  have ax := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x cs (fun _ => zeroDig) v).mp ha
  let d := chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) ax
  have hd := chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) ax
  have hdr := chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
  have hvr : verdictOf xr = verdict := SolB1DGlobalParts.verdict_asAdm
    (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))
  have hv : verdictOf x = verdictOf xr := (SolB1DGlobalParts.verdict_asAdm y).trans hvr.symm
  let yp : AdmissibleFor R (verdictOf xr) := admCast rfl hvr.symm y
  let yr : AdmissibleFor (dInstStatic cfg (verdictOf xr)).statement (verdictOf xr) :=
    admCast (R₁ := R) (R₂ := (dInstStatic cfg (verdictOf xr)).statement)
      (v₁ := verdictOf xr) (v₂ := verdictOf xr) cfg.hStmt₀.symm rfl yp
  have hy : x.val = yr.val := ((admCast_val cfg.hStmt₀.symm rfl yp).trans
    (admCast_val rfl hvr.symm y)).symm
  obtain ⟨fi,fo,hiA,hiH,hoA,hoH⟩ := ends_reference_values hL R hR hW hIn hOut hV cfg hdom hsh dBase
    x xr hv cs cr (fun _ => zeroDig) (extend v) d dr hd hdr yr hy
  have hti := nativeAH_total_input_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict ha y cs.1.1.1.2.1
  have hto := nativeAH_total_output_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict ha y cs.1.1.1.2.2
  have hai := accepted_input_view hL R hR hW hIn hOut hV cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar yp cs.1.1.1.2.1
  have hao := accepted_output_view hL R hR hW hIn hOut hV cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar yp cs.1.1.1.2.2
  have hvi : data.input.view y cs.1.1.1.2.1 =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) dr hdr).input.view yr cs.1.1.1.2.1 := hti.trans hai
  have hvo : data.output.view y cs.1.1.1.2.2 =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) dr hdr).output.view yr cs.1.1.1.2.2 := hto.trans hao
  refine ⟨d,hd,fi,fo,?_,?_,?_,?_⟩
  · exact hiA.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 =>
      openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di cir.acc.claims.a fi.auditA d.input.am.1 z) hvi.symm)
  · exact hiH.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 =>
      openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (cir.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH d.input.slots.1 z) hvi.symm)
  · exact hoA.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 =>
      openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do cor.acc.claims.a fo.auditA d.output.am.1 z) hvo.symm)
  · exact hoH.trans (congrArg (fun z : PcsAHView GF shdP_K ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 =>
      openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (cor.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH d.output.slots.1 z) hvo.symm)

attribute [local irreducible] jIncAMHeadProg jIncSlotsProg jOutcHeadProg jOutcSlotsProg

theorem input_head_trees {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeWiring.NativeConfig) (s : NativeSample) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((jIncAMHeadProg L hL cs tidA tidM C s t).res H v base).1 = levelsOfV v (jTreeDepth tidA) base ∧
    ((jIncAMHeadProg L hL cs tidA tidM C s t).res H v base).2.1 = levelsOfV v (jTreeDepth tidM) (base + treePtLen tidA) := by
  unfold jIncAMHeadProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidA) base (commitTableFixedProg_ptLen L hL cs tidA _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + treePtLen tidA) (commitTableFixedProg_ptLen L hL cs tidM _)]
  rw [PProg.res_andThen H v _ _ 6 (base + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen L hL .stage t _ _)]
  rw [PProg.res_andThen H v _ _ 15 (base + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen L (by omega) JTrTag.stage.key 15 _)]
  dsimp only [PProg.res]
  rw [commitTableFixedProg_res, commitTableFixedProg_res]
  exact ⟨rfl,rfl⟩

theorem output_head_trees {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM : JTreeId) (C : NativeWiring.NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((jOutcHeadProg L hL cs tidA tidM C s before).res H v base).1 = levelsOfV v (jTreeDepth tidA) base ∧
    ((jOutcHeadProg L hL cs tidA tidM C s before).res H v base).2.1 = levelsOfV v (jTreeDepth tidM) (base + treePtLen tidA) := by
  unfold jOutcHeadProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidA) base (commitTableFixedProg_ptLen L hL cs tidA _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tidM) (base + treePtLen tidA) (commitTableFixedProg_ptLen L hL cs tidM _)]
  rw [PProg.res_andThen H v _ _ 6 (base + treePtLen tidA + treePtLen tidM) (trAbsOpsFixedProg_ptLen L hL .stage before.transcript _ _)]
  rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidA + treePtLen tidM + 6) (trChallengeFp2VecKeyed_ptLen L (by omega) JTrTag.stage.key 2 _)]
  dsimp only [PProg.res]
  rw [commitTableFixedProg_res, commitTableFixedProg_res]
  exact ⟨rfl,rfl⟩

theorem input_slot_tree {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeWiring.NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig) (ch : List Fp2) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((jIncSlotsProg L hL cs tidH C s before active ar mr ch t).res H v base).1 =
      levelsOfV v (jTreeDepth tidH) base := by
  have he := congrArg Prod.fst (input_slots_res hL tidH C hStg H v base cs s before active ar mr ch t)
  change ((jIncSlotsProg L hL cs tidH C s before active ar mr ch t).res H v base).1 =
    (commitTableFixedProg L hL cs tidH (s.input.h ch)).res H v base at he
  exact he.trans (commitTableFixedProg_res L hL cs tidH _ H v base)

theorem output_slot_tree {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidH : JTreeId) (C : NativeWiring.NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig) (ch : List Fp2) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((jOutcSlotsProg L hL cs tidH C s before active ar mr ch t).res H v base).1 =
      levelsOfV v (jTreeDepth tidH) base := by
  have he := congrArg Prod.fst (output_slots_res hL tidH H v base cs C hStg s before active ar mr ch t)
  change ((jOutcSlotsProg L hL cs tidH C s before active ar mr ch t).res H v base).1 =
    (commitTableFixedProg L hL cs tidH (s.output.h ch)).res H v base at he
  exact he.trans (commitTableFixedProg_res L hL cs tidH _ H v base)

theorem input_prefix_trees {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeWiring.NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H v base c) :
    c.am.1 = levelsOfV v 14 (base + 4) ∧
    c.am.2.1 = levelsOfV v 12 (base + 4 + treePtLen (.inl .inA)) ∧
    c.slots.1 = levelsOfV v 14 (base + 4 + inputAMLen) := by
  have ha := input_head_trees hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) C s c.bind.2 H v (base + 4)
  have hs := input_slot_tree hL cs (.inl .inH) C hStg s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub c.am.2.2.1))
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2 H v (base + 4 + inputAMLen)
  exact ⟨(congrArg Prod.fst hp.2.1).trans ha.1,
    (congrArg (fun r => r.2.1) hp.2.1).trans ha.2, (congrArg Prod.fst hp.2.2).trans hs⟩

theorem output_prefix_trees {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeWiring.NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C s active before H v base c) :
    c.am.1 = levelsOfV v 14 base ∧
    c.am.2.1 = levelsOfV v 12 (base + treePtLen (.inl .outA)) ∧
    c.slots.1 = levelsOfV v 14 (base + outputAMLen) := by
  have ha := output_head_trees hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) C s before H v base
  have hs := output_slot_tree hL cs (.inl .outH) C hStg s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad c.am.2.2.1)
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2 H v (base + outputAMLen)
  exact ⟨(congrArg Prod.fst hp.1).trans ha.1,
    (congrArg (fun r => r.2.1) hp.1).trans ha.2, (congrArg Prod.fst hp.2).trans hs⟩

theorem ends_trees {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (e : Ends) (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    e.input.am.1 = levelsOfV v 14 (jInBase + 4) ∧
    e.input.slots.1 = levelsOfV v 14 (jInBase + 4 + inputAMLen) ∧
    e.output.am.1 = levelsOfV v 14 jOutBase ∧
    e.output.slots.1 = levelsOfV v 14 (jOutBase + outputAMLen) := by
  let P := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let st := mkStartState s h.header h.source
  have hi := input_prefix_trees hL cs C (B1StageRunIn.shieldConfigR_inc_stgSame P) s true st H v jInBase e.input he.2.1
  have ho := output_prefix_trees hL cs C (B1StageRunIn.shieldConfigR_outc_stgSame P) s true e.stages.block.1 H v jOutBase e.output he.2.2.1
  exact ⟨hi.1,hi.2.2,ho.1,ho.2.2⟩

theorem total_opening_values_public_trees {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let x := SolB1DGlobalParts.asAdm y
    let xr := SolB1DGlobalParts.asAdm (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))
    let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
    let ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
    let dr := chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
    let sr := dSampleStatic R hR hW hIn hOut cfg dBase xr cr
    let hr := headAt hL cfg hdom hsh cr sr (verdictOf xr) (fun _ => zeroDig) (extend v)
    let str := mkStartState sr hr.header hr.source
    let cir := cursorOf str dr.input.slots.2.1 dr.input.slots.2.2.1 dr.input.slots.2.2.2
    let cor := cursorOf dr.stages.block.1 dr.output.slots.2.1 dr.output.slots.2.2.1 dr.output.slots.2.2.2
    let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
    let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
    let data := SolB1DGlobalParts.nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict
    ∃ d : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) d ∧
      ∃ (fi : InputFacts Di cir.acc.claims.a cir.acc.claims.h)
        (fo : OutputFacts Do cor.acc.claims.a cor.acc.claims.h),
      d.inOpen.aProof = openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di cir.acc.claims.a fi.auditA (levelsOfV (extend v) 14 (jInBase + 4)) (data.input.view y cs.1.1.1.2.1) ∧
      d.inOpen.hProof = openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (cir.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH (levelsOfV (extend v) 14 (jInBase + 4 + inputAMLen)) (data.input.view y cs.1.1.1.2.1) ∧
      d.outOpen.aProof = openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do cor.acc.claims.a fo.auditA (levelsOfV (extend v) 14 jOutBase) (data.output.view y cs.1.1.1.2.2) ∧
      d.outOpen.hProof = openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (cor.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH (levelsOfV (extend v) 14 (jOutBase + outputAMLen)) (data.output.view y cs.1.1.1.2.2) := by
  intro x xr cr ar dr sr hr str cir cor Di Do data
  obtain ⟨d,hd,fi,fo,hiA,hiH,hoA,hoH⟩ := total_opening_values hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict ha y cs
  have ht := ends_trees hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) d hd
  refine ⟨d,hd,fi,fo,?_,?_,?_,?_⟩
  · exact hiA.trans (congrArg (fun tr : MerkleLevels 14 =>
      openA (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di cir.acc.claims.a fi.auditA tr (data.input.view y cs.1.1.1.2.1)) ht.1)
  · exact hiH.trans (congrArg (fun tr : MerkleLevels 14 =>
      openH (dA := 33) (gA := 3) (dH := 66) (gH := 3) Di (cir.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH tr (data.input.view y cs.1.1.1.2.1)) ht.2.1)
  · exact hoA.trans (congrArg (fun tr : MerkleLevels 14 =>
      openA (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do cor.acc.claims.a fo.auditA tr (data.output.view y cs.1.1.1.2.2)) ht.2.2.1)
  · exact hoH.trans (congrArg (fun tr : MerkleLevels 14 =>
      openH (dA := 16) (gA := 29) (dH := 16) (gH := 9) Do (cor.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH tr (data.output.view y cs.1.1.1.2.2)) ht.2.2.2)

@[irreducible] def fixtureInputATree (v : ℕ → Dig) : MerkleLevels 14 := levelsOfV v 14 (jInBase + 4)
@[irreducible] def fixtureInputHTree (v : ℕ → Dig) : MerkleLevels 14 := levelsOfV v 14 (jInBase + 4 + inputAMLen)
@[irreducible] def fixtureOutputATree (v : ℕ → Dig) : MerkleLevels 14 := levelsOfV v 14 jOutBase
@[irreducible] def fixtureOutputHTree (v : ℕ → Dig) : MerkleLevels 14 := levelsOfV v 14 (jOutBase + outputAMLen)

open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jIncCoinsToRand jOutcCoinsToRand)
open AdmTokSJ
open SolB1DAHData hiding nonVacuitySpec nonVacuity
open SolB1DAHRows hiding nonVacuitySpec nonVacuity
open SolB1DAHRead hiding nonVacuitySpec nonVacuity
open SolB1DAHOpen hiding nonVacuitySpec nonVacuity

/-- Native opening recovery at all four public fixed-answer trees, with raw
repeated samples and the wrong auxiliary reconstruction as failure control.
This is a component fixture, not a complete production serving vector. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧
    InputFacts SolB1DAHData.fixtureInputDraws (SolB1DAHData.fixtureClaims 33 3) (SolB1DAHData.fixtureClaims 68 3) ∧
    OutputFacts SolB1DAHData.fixtureOutputDraws (SolB1DAHData.fixtureClaims 16 29) (SolB1DAHData.fixtureClaims 18 9)
  honestAccepts _ := ∀ v : ℕ → Dig,
    (tableOpen 41 (shdP_incTA fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13) (fixtureClaims 33 3) fixtureInputDraws.lamsA fixtureInputDraws.proxA fixtureInputDraws.idxA (fixtureInputATree v) =
      openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureInputATree v) ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_incTH admRunS zeroDig fixtureInput.val (jIncCoinsToRand fixtureBase fixtureCoins fixtureL2).toR13 ([Block.fp2U, Fp2.one, Fp2.one] ++ List.replicate 12 Fp2.zero)) (fixtureClaims 68 3 ++ [inputSum]) fixtureInputDraws.lamsH fixtureInputDraws.proxH fixtureInputDraws.idxH (fixtureInputHTree v) =
      openH fixtureInputDraws ((fixtureClaims 68 3) ++ [inputSum]) fixture_input_len fixture_input_auditH (fixtureInputHTree v) ((fixtureInputData).view fixtureInput fixtureCoins)) ∧
    (tableOpen 76 (shdP_outcTA admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2)) (fixtureClaims 16 29) fixtureOutputDraws.lamsA fixtureOutputDraws.proxA fixtureOutputDraws.idxA (fixtureOutputATree v) =
      openA fixtureOutputDraws (fixtureClaims 16 29) fixture_output_auditA (fixtureOutputATree v) ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (tableOpen 38 (shdP_outcTH admRunS (outcWitness_of_adm admRunS admRunS_outValid (admissibleInput fixtureInput).val (admissibleInput fixtureInput).property) (jOutcCoinsToRand fixtureOutputCoins fixtureOutputL2) Fp2.one Block.fp2U) (fixtureClaims 18 9 ++ [outputSum]) fixtureOutputDraws.lamsH fixtureOutputDraws.proxH fixtureOutputDraws.idxH (fixtureOutputHTree v) =
      openH fixtureOutputDraws ((fixtureClaims 18 9) ++ [outputSum]) fixture_output_len fixture_output_auditH (fixtureOutputHTree v) ((fixtureOutputData).view fixtureInput fixtureOutputCoins)) ∧
    (¬ ((openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureInputATree v)
      (fixtureInputData.view fixtureInput fixtureCoins)).columns.map Block.Column.j).Nodup) ∧
    (openA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureInputATree v)
        (fixtureInputData.view fixtureInput fixtureCoins) ≠
      auxA fixtureInputDraws (fixtureClaims 33 3) fixture_input_auditA (fixtureInputATree v)
        (fixtureInputData.view fixtureInput fixtureCoins))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨AdmTokSJ.admTokS_admissible,SolB1DPhaseValues.fixtureInputFacts,SolB1DPhaseValues.fixtureOutputFacts⟩,
    fun v => ⟨SolB1DAHOpen.fixture_input_a_opening (fixtureInputATree v),
      SolB1DAHOpen.fixture_input_h_opening (fixtureInputHTree v),
      SolB1DAHOpen.fixture_output_a_opening (fixtureOutputATree v),
      SolB1DAHOpen.fixture_output_h_opening (fixtureOutputHTree v),
      SolB1DAHOpen.fixture_original_repeats (fixtureInputATree v),
      SolB1DAHOpen.fixture_auxiliary_wrong (fixtureInputATree v)⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues
