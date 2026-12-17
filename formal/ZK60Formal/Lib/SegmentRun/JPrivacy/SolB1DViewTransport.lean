/-
Public statement/verdict transport and canonical reference endpoint views.
No native table is unfolded to compare two instantiated endpoint records.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewTransport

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
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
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

/-- Two-index transport, proved before instantiating any protocol types. -/
def castPair {A B : Type} (T : A → B → Type) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (t : T a₁ b₁) : T a₂ b₂ :=
  Eq.mp (congrArg (T a₂) hb) (Eq.mp (congrArg (fun a => T a b₁) ha) t)

def proofPair {A B X : Type} (P : A → B → X → Prop) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (y : {x // P a₁ b₁ x}) : {x // P a₂ b₂ x} :=
  ⟨y.val, by cases ha; cases hb; exact y.property⟩

theorem proofPair_val {A B X : Type} (P : A → B → X → Prop) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (y : {x // P a₁ b₁ x}) : (proofPair P ha hb y).val = y.val := rfl

theorem proofPair_eq_castPair {A B X : Type} (P : A → B → X → Prop) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (y : {x // P a₁ b₁ x}) :
    proofPair P ha hb y = castPair (fun a b => {x // P a b x}) ha hb y := by
  cases ha
  cases hb
  rfl

theorem castPair_right_refl {A B : Type} (T : A → B → Type) {a₁ a₂ : A} {b : B}
    (ha : a₁ = a₂) (t : T a₁ b) :
    castPair T ha rfl t = Eq.mp (congrArg (fun a => T a b) ha) t := by
  cases ha
  rfl

theorem castPair_eval {A B V : Type} (T D : A → B → Type)
    (ev : ∀ a b, T a b → D a b → V) {a₁ a₂ : A} {b₁ b₂ : B}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (t : T a₁ b₁) (y : D a₂ b₂) :
    ev a₂ b₂ (castPair T ha hb t) y = ev a₁ b₁ t (castPair D ha.symm hb.symm y) := by
  cases ha
  cases hb
  rfl

theorem castPair_trans {A B : Type} (T : A → B → Type) {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha : a₁ = a₂) (ha' : a₂ = a₃) (hb : b₁ = b₂) (hb' : b₂ = b₃) (t : T a₁ b₁) :
    castPair T ha' hb' (castPair T ha hb t) = castPair T (ha.trans ha') (hb.trans hb') t := by
  cases ha
  cases ha'
  cases hb
  cases hb'
  rfl

/-- Transport only the admissibility proof; the token function is unchanged. -/
def admCast {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (y : AdmissibleFor R₁ v₁) : AdmissibleFor R₂ v₂ :=
  proofPair (fun R v tok => classifySpecP R tok = some v) hs hv y

theorem admCast_val {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (y : AdmissibleFor R₁ v₁) : (admCast hs hv y).val = y.val :=
  proofPair_val (fun R v tok => classifySpecP R tok = some v) hs hv y

/-- Same order as the chosen reference constructor: statement, then verdict. -/
def ahCast {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (d : NativeAH R₁ v₁) : NativeAH R₂ v₂ :=
  castPair NativeAH hs hv d

theorem ahCast_input_view {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (d : NativeAH R₁ v₁) (y : AdmissibleFor R₂ v₂)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (ahCast hs hv d).input.view y c = d.input.view (admCast hs.symm hv.symm y) c := by
  have he := castPair_eval NativeAH (fun R v => AdmissibleFor R v)
    (fun _ _ d y => d.input.view y c) hs hv d y
  simpa only [ahCast, admCast, proofPair_eq_castPair] using he

theorem ahCast_output_view {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (d : NativeAH R₁ v₁) (y : AdmissibleFor R₂ v₂)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (ahCast hs hv d).output.view y c = d.output.view (admCast hs.symm hv.symm y) c := by
  have he := castPair_eval NativeAH (fun R v => AdmissibleFor R v)
    (fun _ _ d y => d.output.view y c) hs hv d y
  simpa only [ahCast, admCast, proofPair_eq_castPair] using he

theorem ahCast_input_eval {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (d : NativeAH R₁ v₁)
    (y₁ : AdmissibleFor R₁ v₁) (y₂ : AdmissibleFor R₂ v₂) (hy : y₁.val = y₂.val)
    (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (ahCast hs hv d).input.view y₂ c = d.input.view y₁ c := by
  rw [ahCast_input_view]
  have he : admCast hs.symm hv.symm y₂ = y₁ :=
    Subtype.ext ((admCast_val hs.symm hv.symm y₂).trans hy.symm)
  rw [he]

theorem ahCast_output_eval {R₁ R₂ : ClassifyRunPublicP shieldS0} {v₁ v₂ : ℕ}
    (hs : R₁ = R₂) (hv : v₁ = v₂) (d : NativeAH R₁ v₁)
    (y₁ : AdmissibleFor R₁ v₁) (y₂ : AdmissibleFor R₂ v₂) (hy : y₁.val = y₂.val)
    (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (ahCast hs hv d).output.view y₂ c = d.output.view y₁ c := by
  rw [ahCast_output_view]
  have he : admCast hs.symm hv.symm y₂ = y₁ :=
    Subtype.ext ((admCast_val hs.symm hv.symm y₂).trans hy.symm)
  rw [he]

theorem ahCast_trans {R₁ R₂ R₃ : ClassifyRunPublicP shieldS0} {v₁ v₂ v₃ : ℕ}
    (hs : R₁ = R₂) (ht : R₂ = R₃) (hv : v₁ = v₂) (hw : v₂ = v₃) (d : NativeAH R₁ v₁) :
    ahCast ht hw (ahCast hs hv d) = ahCast (hs.trans ht) (hv.trans hw) d :=
  castPair_trans NativeAH hs ht hv hw d

/-- Canonical data depends only on public fields, head draws and reference
claim metadata. Phase execution arguments are absent. -/
noncomputable def canonicalAH (P : ShieldInstance) (hV : P.statement.inp.V = 131072) (hout : P.statement.out.Valid)
    (chI chO : List Fp2) (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi : InputFacts di ia ih) (fo : OutputFacts do_ oa oh) : NativeAH P.statement P.verdict :=
  ⟨SolB1DAHData.inputData P.stageTag P.statement P.embeddingDigest P.inRow chI hV P.verdict
      di ia ih fi.lenH fi.auditA fi.auditH fi.guardA fi.guardH,
    SolB1DAHData.outputData P.stageTag P.statement hout P.weightsDigest P.outRow P.verdict
      (OutcV.bga chO).2.1 (OutcV.bga chO).2.2 do_ oa oh fo.lenH fo.auditA fo.auditH fo.guardA fo.guardH⟩

theorem nativeAH_eq {R : ClassifyRunPublicP shieldS0} {v : ℕ} {a b : NativeAH R v}
    (hi : a.input = b.input) (ho : a.output = b.output) : a = b := by
  cases a
  cases b
  cases hi
  cases ho
  rfl

theorem canonicalAH_congr {P₁ P₂ : ShieldInstance} (hP : P₁ = P₂)
    (hV₁ : P₁.statement.inp.V = 131072) (hV₂ : P₂.statement.inp.V = 131072)
    (ho₁ : P₁.statement.out.Valid) (ho₂ : P₂.statement.out.Valid)
    (chI₁ chI₂ chO₁ chO₂ : List Fp2) (hi : chI₁ = chI₂) (ho : chO₁ = chO₂)
    (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi₁ fi₂ : InputFacts di ia ih) (fo₁ fo₂ : OutputFacts do_ oa oh) :
    ahCast (congrArg ShieldInstance.statement hP) (congrArg ShieldInstance.verdict hP)
      (canonicalAH P₁ hV₁ ho₁ chI₁ chO₁ di do_ ia ih oa oh fi₁ fo₁) =
      canonicalAH P₂ hV₂ ho₂ chI₂ chO₂ di do_ ia ih oa oh fi₂ fo₂ := by
  cases hP
  cases hi
  cases ho
  rfl

theorem canonicalAH_input_view_congr {P₁ P₂ : ShieldInstance} (hP : P₁ = P₂)
    (hV₁ : P₁.statement.inp.V = 131072) (hV₂ : P₂.statement.inp.V = 131072)
    (ho₁ : P₁.statement.out.Valid) (ho₂ : P₂.statement.out.Valid)
    (chI₁ chI₂ chO₁ chO₂ : List Fp2) (hi : chI₁ = chI₂) (ho : chO₁ = chO₂)
    (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi₁ fi₂ : InputFacts di ia ih) (fo₁ fo₂ : OutputFacts do_ oa oh)
    (y₁ : AdmissibleFor P₁.statement P₁.verdict) (y₂ : AdmissibleFor P₂.statement P₂.verdict)
    (hy : y₁.val = y₂.val) (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (canonicalAH P₁ hV₁ ho₁ chI₁ chO₁ di do_ ia ih oa oh fi₁ fo₁).input.view y₁ c =
      (canonicalAH P₂ hV₂ ho₂ chI₂ chO₂ di do_ ia ih oa oh fi₂ fo₂).input.view y₂ c := by
  have hd := canonicalAH_congr hP hV₁ hV₂ ho₁ ho₂ chI₁ chI₂ chO₁ chO₂ hi ho di do_ ia ih oa oh fi₁ fi₂ fo₁ fo₂
  have he := congrArg (fun d : NativeAH P₂.statement P₂.verdict => d.input.view y₂ c) hd
  rw [ahCast_input_eval _ _ _ y₁ y₂ hy] at he
  exact he

theorem canonicalAH_output_view_congr {P₁ P₂ : ShieldInstance} (hP : P₁ = P₂)
    (hV₁ : P₁.statement.inp.V = 131072) (hV₂ : P₂.statement.inp.V = 131072)
    (ho₁ : P₁.statement.out.Valid) (ho₂ : P₂.statement.out.Valid)
    (chI₁ chI₂ chO₁ chO₂ : List Fp2) (hi : chI₁ = chI₂) (ho : chO₁ = chO₂)
    (di do_ : AHDraws) (ia ih oa oh : List Block.ZClaim)
    (fi₁ fi₂ : InputFacts di ia ih) (fo₁ fo₂ : OutputFacts do_ oa oh)
    (y₁ : AdmissibleFor P₁.statement P₁.verdict) (y₂ : AdmissibleFor P₂.statement P₂.verdict)
    (hy : y₁.val = y₂.val) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (canonicalAH P₁ hV₁ ho₁ chI₁ chO₁ di do_ ia ih oa oh fi₁ fo₁).output.view y₁ c =
      (canonicalAH P₂ hV₂ ho₂ chI₂ chO₂ di do_ ia ih oa oh fi₂ fo₂).output.view y₂ c := by
  have hd := canonicalAH_congr hP hV₁ hV₂ ho₁ ho₂ chI₁ chI₂ chO₁ chO₂ hi ho di do_ ia ih oa oh fi₁ fi₂ fo₁ fo₂
  have he := congrArg (fun d : NativeAH P₂.statement P₂.verdict => d.output.view y₂ c) hd
  rw [ahCast_output_eval _ _ _ y₁ y₂ hy] at he
  exact he

/-- Original endpoint values chosen by the proved global execution packet. -/
noncomputable def chosenEnds {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) : Ends :=
  Classical.choose (accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)

theorem chosenEnds_ok {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v
      (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok) :=
  Classical.choose_spec (accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)

theorem deployed_input_facts {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (ch : List Fp2)
    (tm : MerkleLevels 12) (ta th : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (ra rh : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts ra) (hpH : claimParts st.acc.claims.h = claimParts rh)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      s.input.m s.input.a (s.input.h ch) tm ta th (shieldConfigR lrV2 P).input.lay.nFunctionals
      false (shieldConfigR lrV2 P).input.lay.logupSumClaim active st).res H v base).1 = some o) :
    InputFacts (SolB1DOpenProg.phaseDraws v base 4 3 41 3 4 76 4) ra rh := by
  have hpH' : claimParts (st.acc.claims.h ++ [SolB1DAHData.inputSum]) = claimParts (rh ++ [SolB1DAHData.inputSum]) := by
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [SolB1DAHData.inputSum.parts]) hpH
  have hn := hok
  rw [SolB1DEndpointGeom.input_geoA lrV2 P, SolB1DEndpointGeom.input_geoH lrV2 P,
    SolB1DEndpointGeom.input_sum_deployed lrV2 P] at hn
  exact SolB1DPhaseValues.input_facts hL s.input.m s.input.a (s.input.h ch) tm ta th
    (shieldConfigR lrV2 P).input.lay.nFunctionals active st H v base o ra rh hpA hpH' hn

theorem deployed_output_facts {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (ch : List Fp2)
    (tm : MerkleLevels 12) (ta th : MerkleLevels 14) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened) (ra rh : List Block.ZClaim)
    (hpA : claimParts st.acc.claims.a = claimParts ra) (hpH : claimParts st.acc.claims.h = claimParts rh)
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      s.output.m s.output.a (s.output.h ch) tm ta th (shieldConfigR lrV2 P).output.lay.nFunctionals
      true (shieldConfigR lrV2 P).output.lay.logupSumClaim active st).res H v base).1 = some o) :
    OutputFacts (SolB1DOpenProg.phaseDraws v base 8 29 76 16 10 38 5) ra rh := by
  have hpH' : claimParts (st.acc.claims.h ++ [SolB1DAHData.outputSum]) = claimParts (rh ++ [SolB1DAHData.outputSum]) := by
    simpa only [claimParts, List.map_append, List.map_cons, List.map_nil] using
      congrArg (fun ps => ps ++ [SolB1DAHData.outputSum.parts]) hpH
  have hn := hok
  rw [SolB1DEndpointGeom.output_geoA lrV2 P, SolB1DEndpointGeom.output_geoH lrV2 P,
    SolB1DEndpointGeom.output_sum_deployed lrV2 P] at hn
  exact SolB1DPhaseValues.output_facts hL s.output.m s.output.a (s.output.h ch) tm ta th
    (shieldConfigR lrV2 P).output.lay.nFunctionals active st H v base o ra rh hpA hpH' hn

noncomputable def phasePair {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (chI chO : List Fp2)
    (hV : P.statement.inp.V = 131072) (hout : P.statement.out.Valid)
    (tmi tmo : MerkleLevels 12) (tai thi tao tho : MerkleLevels 14)
    (ai ao : Bool) (ci co : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (bi bo : ℕ)
    (oi oo : OwnedEndpoints.Opened)
    (hki : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      s.input.m s.input.a (s.input.h chI) tmi tai thi (shieldConfigR lrV2 P).input.lay.nFunctionals
      false (shieldConfigR lrV2 P).input.lay.logupSumClaim ai ci).res H v bi).1 = some oi)
    (hko : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      s.output.m s.output.a (s.output.h chO) tmo tao tho (shieldConfigR lrV2 P).output.lay.nFunctionals
      true (shieldConfigR lrV2 P).output.lay.logupSumClaim ao co).res H v bo).1 = some oo) : NativeAH P.statement P.verdict :=
  ⟨SolB1DEndpointGeom.inputDataDeployedPhase hL P s chI hV P.verdict tmi tai thi ai ci
      H v bi oi ci.acc.claims.a ci.acc.claims.h rfl rfl hki,
    SolB1DEndpointGeom.outputDataDeployedPhase hL P s chO hout P.verdict tmo tao tho ao co
      H v bo oo co.acc.claims.a co.acc.claims.h rfl rfl hko⟩

theorem phasePair_normal {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (P : ShieldInstance) (s : NativeSample) (chI chO : List Fp2)
    (hV : P.statement.inp.V = 131072) (hout : P.statement.out.Valid)
    (tmi tmo : MerkleLevels 12) (tai thi tao tho : MerkleLevels 14)
    (ai ao : Bool) (ci co : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (bi bo : ℕ)
    (oi oo : OwnedEndpoints.Opened)
    (hki : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA (shieldConfigR lrV2 P).input) (QLInC.geoH (shieldConfigR lrV2 P).input)
      s.input.m s.input.a (s.input.h chI) tmi tai thi (shieldConfigR lrV2 P).input.lay.nFunctionals
      false (shieldConfigR lrV2 P).input.lay.logupSumClaim ai ci).res H v bi).1 = some oi)
    (hko : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA (shieldConfigR lrV2 P).output) (QLOutC.geoH (shieldConfigR lrV2 P).output)
      s.output.m s.output.a (s.output.h chO) tmo tao tho (shieldConfigR lrV2 P).output.lay.nFunctionals
      true (shieldConfigR lrV2 P).output.lay.logupSumClaim ao co).res H v bo).1 = some oo) :
    let di := SolB1DOpenProg.phaseDraws v bi 4 3 41 3 4 76 4
    let do_ := SolB1DOpenProg.phaseDraws v bo 8 29 76 16 10 38 5
    ∃ (fi : InputFacts di ci.acc.claims.a ci.acc.claims.h)
      (fo : OutputFacts do_ co.acc.claims.a co.acc.claims.h),
      phasePair hL P s chI chO hV hout tmi tmo tai thi tao tho ai ao ci co H v bi bo oi oo hki hko =
        canonicalAH P hV hout chI chO di do_ ci.acc.claims.a ci.acc.claims.h co.acc.claims.a co.acc.claims.h fi fo := by
  intro di do_
  have fi := deployed_input_facts hL P s chI tmi tai thi ai ci H v bi oi ci.acc.claims.a ci.acc.claims.h rfl rfl hki
  have fo := deployed_output_facts hL P s chO tmo tao tho ao co H v bo oo co.acc.claims.a co.acc.claims.h rfl rfl hko
  have hi := SolB1DPhaseValues.input_data_normal hL P s chI hV P.verdict tmi tai thi ai ci H v bi oi ci.acc.claims.a ci.acc.claims.h rfl rfl hki fi
  have ho := SolB1DPhaseValues.output_data_normal hL P s chO hout P.verdict tmo tao tho ao co H v bo oo co.acc.claims.a co.acc.claims.h rfl rfl hko fo
  exact ⟨fi,fo,congrArg₂ (@NativeAH.mk P.statement P.verdict) hi ho⟩

/-- The native pair at an explicitly named actual endpoint record, before
its public-statement transport. The record has no proof fields. -/
noncomputable def rawAH {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (e : Ends) (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    NativeAH (dInstStatic cfg (verdictOf x)).statement (verdictOf x) := by
  let P := dInstStatic cfg (verdictOf x)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let st := mkStartState s h.header h.source
  let ci := cursorOf st e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2
  let co := cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2
  have hStmt : P.statement = R := cfg.hStmt₀
  exact phasePair hL P s e.input.am.2.2.1 e.output.am.2.2.1 (hStmt.symm ▸ hV) (hStmt.symm ▸ hOut)
    e.input.am.2.1 e.output.am.2.1 e.input.am.1 e.input.slots.1 e.output.am.1 e.output.slots.1
    e.input.slots.2.2.1.isSome e.output.slots.2.2.1.isSome ci co H v jInOpenBase jOutOpenBase
    e.inOpen e.outOpen he.2.2.2.2.1 he.2.2.2.2.2.2.2

theorem accepted_raw_eq {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    SolB1DGlobalParts.nativeAH_of_accepted hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok =
      ahCast (R₁ := (dInstStatic cfg (verdictOf x)).statement) (R₂ := R)
        (v₁ := verdictOf x) (v₂ := verdictOf x) cfg.hStmt₀ rfl
        (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v
          (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)
          (chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)) := by
  let e := chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok
  have he := chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok
  let d := rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v e he
  have hc := castPair_right_refl NativeAH
    (a₁ := (dInstStatic cfg (verdictOf x)).statement) (a₂ := R) (b := verdictOf x) cfg.hStmt₀ d
  have hn : SolB1DGlobalParts.nativeAH_of_accepted hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok =
      Eq.mp (congrArg (fun T => NativeAH T (verdictOf x))
        (cfg.hStmt₀ : (dInstStatic cfg (verdictOf x)).statement = R)) d := by
    dsimp only [SolB1DGlobalParts.nativeAH_of_accepted, d, e, chosenEnds, rawAH, phasePair, dInstStatic]
  exact hn.trans hc.symm

theorem accepted_input_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true)
    (y : AdmissibleFor R (verdictOf x)) (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_of_accepted hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok).input.view y c =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v
        (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)
        (chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)).input.view
          (admCast cfg.hStmt₀.symm rfl y) c := by
  have he := accepted_raw_eq hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok
  have hvw := ahCast_input_view
    (R₁ := (dInstStatic cfg (verdictOf x)).statement) (R₂ := R)
    (v₁ := verdictOf x) (v₂ := verdictOf x) cfg.hStmt₀ rfl
    (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v
      (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)
      (chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)) y c
  exact (congrArg (fun d : NativeAH R (verdictOf x) => d.input.view y c) he).trans hvw

theorem accepted_output_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true)
    (y : AdmissibleFor R (verdictOf x)) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_of_accepted hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok).output.view y c =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v
        (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)
        (chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)).output.view
          (admCast cfg.hStmt₀.symm rfl y) c := by
  have he := accepted_raw_eq hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v hok
  have hvw := ahCast_output_view
    (R₁ := (dInstStatic cfg (verdictOf x)).statement) (R₂ := R)
    (v₁ := verdictOf x) (v₂ := verdictOf x) cfg.hStmt₀ rfl
    (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v
      (chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)
      (chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok)) y c
  exact (congrArg (fun d : NativeAH R (verdictOf x) => d.output.view y c) he).trans hvw

theorem rawAH_normal {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (e : Ends) (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let P := dInstStatic cfg (verdictOf x)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let st := mkStartState s h.header h.source
    let ci := cursorOf st e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2
    let co := cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2
    let di := SolB1DOpenProg.phaseDraws v jInOpenBase 4 3 41 3 4 76 4
    let do_ := SolB1DOpenProg.phaseDraws v jOutOpenBase 8 29 76 16 10 38 5
    ∃ (fi : InputFacts di ci.acc.claims.a ci.acc.claims.h)
      (fo : OutputFacts do_ co.acc.claims.a co.acc.claims.h),
      rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs H v e he =
        canonicalAH P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
          e.input.am.2.2.1 e.output.am.2.2.1 di do_
          ci.acc.claims.a ci.acc.claims.h co.acc.claims.a co.acc.claims.h fi fo := by
  intro P s h st ci co di do_
  dsimp only [rawAH]
  exact phasePair_normal hL P s e.input.am.2.2.1 e.output.am.2.2.1 (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    e.input.am.2.1 e.output.am.2.1 e.input.am.1 e.input.slots.1 e.output.am.1 e.output.slots.1
    e.input.slots.2.2.1.isSome e.output.slots.2.2.1.isSome ci co H v jInOpenBase jOutOpenBase
    e.inOpen e.outOpen he.2.2.2.2.1 he.2.2.2.2.2.2.2

/-- Serving selects the reference in the same public verdict class. -/
theorem nativeAH_family_serving {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (he : Nonempty (AdmissibleFor R verdict)) :
    SolB1DGlobalParts.nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict =
      ahCast rfl (SolB1DGlobalParts.verdict_asAdm (Classical.choice he))
        (SolB1DGlobalParts.nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
          (SolB1DGlobalParts.asAdm (Classical.choice he)) cs v ha) := by
  classical
  rw [SolB1DGlobalParts.nativeAH_family, dite_eq_left ha, dite_eq_left he]
  rfl

theorem nativeAH_family_input_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (he : Nonempty (AdmissibleFor R verdict))
    (y : AdmissibleFor R verdict) (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict).input.view y c =
      (SolB1DGlobalParts.nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
        (SolB1DGlobalParts.asAdm (Classical.choice he)) cs v ha).input.view
          (admCast rfl (SolB1DGlobalParts.verdict_asAdm (Classical.choice he)).symm y) c := by
  rw [nativeAH_family_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict ha he,
    ahCast_input_view]

theorem nativeAH_family_output_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (he : Nonempty (AdmissibleFor R verdict))
    (y : AdmissibleFor R verdict) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict).output.view y c =
      (SolB1DGlobalParts.nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
        (SolB1DGlobalParts.asAdm (Classical.choice he)) cs v ha).output.view
          (admCast rfl (SolB1DGlobalParts.verdict_asAdm (Classical.choice he)).symm y) c := by
  rw [nativeAH_family_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict ha he,
    ahCast_output_view]

/-- Total construction's nonempty branch agrees exactly with the family;
the witness is supplied by the input at which its view is evaluated. -/
theorem nativeAH_total_nonempty {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ) :
    SolB1DGlobalParts.nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict =
      SolB1DGlobalParts.nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
        (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v verdict := by
  classical
  rw [SolB1DGlobalParts.nativeAH_total, dite_eq_left hx0]

theorem nativeAH_total_input_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict).input.view y c =
      (SolB1DGlobalParts.nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
        (SolB1DGlobalParts.asAdm (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩)))
        (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v ha).input.view
          (admCast rfl (SolB1DGlobalParts.verdict_asAdm
            (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))).symm y) c := by
  rw [nativeAH_total_nonempty hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict]
  exact nativeAH_family_input_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
    (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v verdict ha ⟨y⟩ y c

theorem nativeAH_total_output_view {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (y : AdmissibleFor R verdict) (c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩) :
    (SolB1DGlobalParts.nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v verdict).output.view y c =
      (SolB1DGlobalParts.nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
        (SolB1DGlobalParts.asAdm (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩)))
        (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v ha).output.view
          (admCast rfl (SolB1DGlobalParts.verdict_asAdm
            (Classical.choice (show Nonempty (AdmissibleFor R verdict) from ⟨y⟩))).symm y) c := by
  rw [nativeAH_total_nonempty hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v verdict]
  exact nativeAH_family_output_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
    (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v verdict ha ⟨y⟩ y c

/-- Nonempty native fixture for the transport laws. -/
noncomputable def fixtureNativeAH : NativeAH AdmTokSJ.admRunS 0 :=
  ⟨SolB1DAHData.fixtureInputData, SolB1DAHData.fixtureOutputData⟩

theorem fixture_wrong_verdict :
    ¬ ∃ y : AdmissibleFor AdmTokSJ.admRunS 1, y.val = AdmTokSJ.admTokS := by
  rintro ⟨y,hy⟩
  have hh := y.property
  rw [hy, AdmTokSJ.admTokS_admissible] at hh
  have hn : (0 : ℕ) = 1 := Option.some.inj hh
  omega

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧
    AdmTokSJ.admRunS.inp.V = 131072
  honestAccepts _ :=
    (∀ c : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩,
      (ahCast rfl rfl fixtureNativeAH).input.view SolB1DAHData.fixtureInput c =
        fixtureNativeAH.input.view SolB1DAHData.fixtureInput c) ∧
    (∀ c : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩,
      (ahCast rfl rfl fixtureNativeAH).output.view SolB1DAHData.fixtureInput c =
        fixtureNativeAH.output.view SolB1DAHData.fixtureInput c) ∧
    ¬ ∃ y : AdmissibleFor AdmTokSJ.admRunS 1, y.val = AdmTokSJ.admTokS

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨AdmTokSJ.admTokS_admissible, AdmTokSJ.admRunS_V⟩,
    (fun c => ahCast_input_eval rfl rfl fixtureNativeAH SolB1DAHData.fixtureInput SolB1DAHData.fixtureInput rfl c),
    (fun c => ahCast_output_eval rfl rfl fixtureNativeAH SolB1DAHData.fixtureInput SolB1DAHData.fixtureInput rfl c),
    fixture_wrong_verdict⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewTransport
