/-
Claim readers for the exact total endpoint family, using its own public
reference input, coins and original accepted endpoint packet.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndReaders
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestShieldU1
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain JEndpointPcsData JEndpointPcsView JEndpointPcsCoins JEndpointPcsOpenK JEndpointPcsSpec)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jAccepts_iff jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm NativeAH nativeAH_total)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewTransport
  (chosenEnds chosenEnds_ok admCast admCast_val rawAH rawAH_normal canonicalAH accepted_input_view accepted_output_view
    nativeAH_total_input_view nativeAH_total_output_view)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues (InputFacts OutputFacts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (phaseDraws)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (AHDraws inputSum outputSum inputData outputData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues (canonical_input_projection canonical_output_projection)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal (nativeEndpointsTotal nativeTokenTotal)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndReaders (endpointALookup endpointHLookup endpointTokenLookup)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)

/-- Data only; every entry is constructed from the existing public reference.
There is no caller-supplied success, metadata or reader-equality field. -/
structure ReaderRef (R : ClassifyRunPublicP shieldS0)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain) where
  input : JAdmInput R
  coins : JFullSaltedCoins rJ tJ rB tB
  ends : Ends
  inCur : SlotCursor
  outCur : SlotCursor

variable {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
  (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (hx0 : Nonempty (JAdmInput R)) (v : Fin Schedule.jZKShape.pts → Dig) (vd : ℕ)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
  (hc : Nonempty (AdmissibleFor R vd))

/-- EXACT same choices used by nativeAH_total and nativeTokenTotal. -/
noncomputable def readerReference : ReaderRef R rJ tJ rB tB :=
  let xr := asAdm (Classical.choice hc)
  let cr := Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))
  let ar := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 xr cr (fun _ => zeroDig) v).mp ha
  let er := chosenEnds hL R hR hW hIn hOut cfg hdom hsh dBase xr cr (fun _ => zeroDig) (extend v) ar
  let sr := dSampleStatic R hR hW hIn hOut cfg dBase xr cr
  let hr := headAt hL cfg hdom hsh cr sr (verdictOf xr) (fun _ => zeroDig) (extend v)
  let st := mkStartState sr hr.header hr.source
  ⟨xr,cr,er,cursorOf st er.input.slots.2.1 er.input.slots.2.2.1 er.input.slots.2.2.2,
    cursorOf er.stages.block.1 er.output.slots.2.1 er.output.slots.2.2.1 er.output.slots.2.2.2⟩

theorem readerReference_ok :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends := by
  exact chosenEnds_ok hL R hR hW hIn hOut cfg hdom hsh dBase _ _ (fun _ => zeroDig) (extend v)
    ((jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 _ _ (fun _ => zeroDig) v).mp ha)

theorem readerReference_verdict :
    verdictOf (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).input = vd :=
  verdict_asAdm (Classical.choice hc)

theorem readerReference_accepts :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins).res
      (fun _ => zeroDig) (extend v) 0).2.isOk = true :=
  (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 _ _ (fun _ => zeroDig) v).mp ha

/-- Only admissibility proofs are transported; the evaluated token function
is unchanged, and reference choices never depend on this argument. -/
noncomputable def readerInputCast (y : AdmissibleFor R vd) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    AdmissibleFor (dInstStatic cfg (verdictOf r.input)).statement (verdictOf r.input) :=
  admCast cfg.hStmt₀.symm (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).symm y

theorem readerInputCast_val (y : AdmissibleFor R vd) :
    (readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y).val = y.val :=
  admCast_val _ _ y

variable (hV : R.inp.V = 131072)

/-- Total-family views normalize to the canonical native data on the SAME
chosen reference packet. All pure audit facts are derived internally. -/
theorem readerReference_views :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
    let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
    ∃ (fi : InputFacts Di r.inCur.acc.claims.a r.inCur.acc.claims.h)
      (fo : OutputFacts Do r.outCur.acc.claims.a r.outCur.acc.claims.h),
      ∀ (y : AdmissibleFor R vd)
        (ci : PcsAHCoins GF ⟨shdP_incASpec,shdP_incHSpec⟩)
        (co : PcsAHCoins GF ⟨shdP_outcASpec,shdP_outcHSpec⟩),
      let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
      let D := nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
      let C := canonicalAH P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
        r.ends.input.am.2.2.1 r.ends.output.am.2.2.1 Di Do
        r.inCur.acc.claims.a r.inCur.acc.claims.h r.outCur.acc.claims.a r.outCur.acc.claims.h fi fo
      D.input.view y ci = C.input.view yr ci ∧ D.output.view y co = C.output.view yr co := by
  intro r P Di Do
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have ar := readerReference_accepts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  obtain ⟨fi,fo,hn⟩ := rawAH_normal hL R hR hW hIn hOut hV cfg hdom hsh dBase r.input r.coins
    (fun _ => zeroDig) (extend v) r.ends hr
  refine ⟨fi,fo,?_⟩
  intro y ci co yr D C
  let yp := admCast rfl (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).symm y
  have htI := nativeAH_total_input_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v vd ha y ci
  have htO := nativeAH_total_output_view hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 v vd ha y co
  have haI := accepted_input_view hL R hR hW hIn hOut hV cfg hdom hsh dBase r.input r.coins
    (fun _ => zeroDig) (extend v) ar yp ci
  have haO := accepted_output_view hL R hR hW hIn hOut hV cfg hdom hsh dBase r.input r.coins
    (fun _ => zeroDig) (extend v) ar yp co
  have hi : D.input.view y ci =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr).input.view yr ci :=
    htI.trans haI
  have ho : D.output.view y co =
      (rawAH hL R hR hW hIn hOut hV cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr).output.view yr co :=
    htO.trans haO
  exact ⟨hi.trans (congrArg (fun A : NativeAH P.statement P.verdict => A.input.view yr ci) hn),
    ho.trans (congrArg (fun A : NativeAH P.statement P.verdict => A.output.view yr co) hn)⟩

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal
  (tokenOfCut tokenOfCut_normal tokenOfCut_form formOfGenerated formOfGenerated_parts
    endTokenCut endTokenCut_generated endTokenCut_success nativeTokenTotal_serving)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen (programme_guards tokenIndices)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)

include hx0 ha hc in
/-- The total token data uses its own chosen generated claim and the same
original accepted packet. All header and proximity guards are internal. -/
theorem readerReference_token :
    let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd
    ∃ (hh : tokenEpHdrOk [N.form.tokenZClaim] 1 256 = true)
      (ht : openingAuditOk (fpVec (extend v) (jInOpenBase + 338) 1)
        (fpVec (extend v) (jInOpenBase + 338 + 1) 6) 6 3 = true),
      N.data = SolB1DTokenWeights.auditedTokenData (fun y : AdmissibleFor R vd => y.val)
        (tokenIndices (extend v) (jInOpenBase + 338 + 9)) N.form.cd N.form.cm N.form.point
        (fpVec (extend v) (jInOpenBase + 338) 1) (fpVec (extend v) (jInOpenBase + 338 + 1) 6) hh ht := by
  intro N
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let cut := endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends
  let hg := endTokenCut_generated hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr
  have hk := endTokenCut_success hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr
  let f := formOfGenerated cut.claims hg
  let p := tokenOfCut hL (fun y : AdmissibleFor R vd => y.val) cut hg
    (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk
  have hN : N = p := nativeTokenTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hf : p.form = f := tokenOfCut_form hL _ cut hg (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk
  have hgds := programme_guards hL JTrTag.stage.key cut.table cut.tree cut.active cut.claims
    f.cd f.cm f.point (formOfGenerated_parts cut.claims hg) cut.transcript
    (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk
  have hd := tokenOfCut_normal hL (fun y : AdmissibleFor R vd => y.val) cut hg
    (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk hgds.1 hgds.2
  rw [hN,hf]
  exact ⟨hgds.1,hgds.2,hd⟩

abbrev ReaderEndpointView := JEndpointPcsView jInstalledEpSpec AstParams.astKs
abbrev RefEndpointReaders := ReaderEndpointView →
  (Block.Cm → List Block.ZPart → shdP_K) × (Block.Cm → List Block.ZPart → shdP_K)

noncomputable def emptyEndpointReaders : RefEndpointReaders := fun _ => (fun _ _ => 0,fun _ _ => 0)

/-- Readers at serving vectors: every reference and pure guard is selected
inside the constructor, independently of the evaluated input and coins. -/
noncomputable def endpointReadersServing : RefEndpointReaders :=
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let facts := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV
  let fi := facts.choose
  let fo := facts.choose_spec.choose
  let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd
  fun vw =>
    ((fun cm ps => match cm with
      | .a => endpointALookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) r.inCur.acc.claims.a fi.auditA vw.2.1 ps
      | .h => endpointHLookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) (r.inCur.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH vw.2.1 ps
      | .inp => endpointTokenLookup N.form.cd N.form.cm N.form.point vw.1 ps
      | .out => 0),
    (fun cm ps => match cm with
      | .a => endpointALookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) r.outCur.acc.claims.a fo.auditA vw.2.2 ps
      | .h => endpointHLookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) (r.outCur.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH vw.2.2 ps
      | .inp => 0
      | .out => 0))

/-- The reader family uses exactly the endpoint data family's acceptance
and empty-domain split. The remaining commitment lanes use their source
readers when the full Level-1 view is assembled. -/
noncomputable def endpointReadersTotal : RefEndpointReaders := by
  classical
  exact if hx : Nonempty (JAdmInput R) then
    if hs : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx rJ tJ rB tB v then
      if hv : Nonempty (AdmissibleFor R vd) then
        endpointReadersServing hL R hR hW hIn hOut cfg hdom hsh dBase hx v vd hs hv hV
      else emptyEndpointReaders
    else emptyEndpointReaders
  else emptyEndpointReaders

theorem endpointReadersTotal_serving :
    endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV =
      endpointReadersServing hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV := by
  classical
  simp only [endpointReadersTotal,dite_eq_left hx0,dite_eq_left ha,dite_eq_left hc]


theorem endpointView_in {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (D : JEndpointPcsData Dt E ks) (y : Dt) (c : JEndpointPcsCoins E) :
    (D.view y c).2.1 = D.inAH.view y c.2.1 := rfl

theorem endpointView_out {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (D : JEndpointPcsData Dt E ks) (y : Dt) (c : JEndpointPcsCoins E) :
    (D.view y c).2.2 = D.outAH.view y c.2.2 := rfl

theorem endpointView_token {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (D : JEndpointPcsData Dt E ks) (y : Dt) (c : JEndpointPcsCoins E) :
    (D.view y c).1 = D.te.view y c.1 := rfl

attribute [local irreducible] PcsAHData.view PcsStdData.view

/-- Native input A lookup at the EXACT total endpoint family. Reference
parts are intermediate metadata; its audit and all reference choices are internal. -/
theorem total_input_a (y : AdmissibleFor R vd) (base : IncRandU1)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (z : Block.ZClaim)
    (hmem : let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc; ∃ q ∈ r.inCur.acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let _P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 41 12 0 (tabMat 41 12 (shdP_incTA yr.val (CompleteNativeCoinsBridge.jIncCoinsToRand base ep.2.1 l2).toR13).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .a z.parts := by
  intro r P yr E
  let facts := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV
  let fi := facts.choose
  let fo := facts.choose_spec.choose
  let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
  let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
  let D := nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
  have hn := facts.choose_spec.choose_spec y ep.2.1 ep.2.2
  have hp := canonical_input_projection P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    r.ends.input.am.2.2.1 r.ends.output.am.2.2.1 Di Do
    r.inCur.acc.claims.a r.inCur.acc.claims.h r.outCur.acc.claims.a r.outCur.acc.claims.h fi fo
  have hd : E.inAH = D.input := rfl
  have hvE : (E.view y ep).2.1 = D.input.view y ep.2.1 :=
    (endpointView_in E y ep).trans (congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor R vd) ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => A.view y ep.2.1) hd)
  have hvC := congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict) ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => A.view yr ep.2.1) hp
  have hv := hvE.trans (hn.1.trans hvC)
  have hl := SolB1DEndReaders.input_a_lookup P.stageTag P.statement P.embeddingDigest P.inRow r.ends.input.am.2.2.1 (cfg.hStmt₀.symm ▸ hV) P.verdict Di r.inCur.acc.claims.a r.inCur.acc.claims.h fi.lenH fi.auditA fi.auditH fi.guardA fi.guardH yr base ep.2.1 l2 z hmem
  have he : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .a z.parts =
      endpointALookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) r.inCur.acc.claims.a fi.auditA (E.view y ep).2.1 z.parts := by
    rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
    rfl
  exact hl.trans ((congrArg (fun vw => endpointALookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) r.inCur.acc.claims.a fi.auditA vw z.parts) hv).symm.trans he.symm)

/-- Native input H lookup at the EXACT total endpoint family. Reference
parts are intermediate metadata; its audit and all reference choices are internal. -/
theorem total_input_h (y : AdmissibleFor R vd) (base : IncRandU1)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (z : Block.ZClaim)
    (hmem : let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc; ∃ q ∈ (r.inCur.acc.claims.h ++ [inputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_incTH P.statement P.embeddingDigest yr.val (CompleteNativeCoinsBridge.jIncCoinsToRand base ep.2.1 l2).toR13 r.ends.input.am.2.2.1).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .h z.parts := by
  intro r P yr E
  let facts := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV
  let fi := facts.choose
  let fo := facts.choose_spec.choose
  let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
  let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
  let D := nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
  have hn := facts.choose_spec.choose_spec y ep.2.1 ep.2.2
  have hp := canonical_input_projection P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    r.ends.input.am.2.2.1 r.ends.output.am.2.2.1 Di Do
    r.inCur.acc.claims.a r.inCur.acc.claims.h r.outCur.acc.claims.a r.outCur.acc.claims.h fi fo
  have hd : E.inAH = D.input := rfl
  have hvE : (E.view y ep).2.1 = D.input.view y ep.2.1 :=
    (endpointView_in E y ep).trans (congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor R vd) ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => A.view y ep.2.1) hd)
  have hvC := congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict) ⟨shdP_incASpec,shdP_incHSpec⟩ 256 256 => A.view yr ep.2.1) hp
  have hv := hvE.trans (hn.1.trans hvC)
  have hl := SolB1DEndReaders.input_h_lookup P.stageTag P.statement P.embeddingDigest P.inRow r.ends.input.am.2.2.1 (cfg.hStmt₀.symm ▸ hV) P.verdict Di r.inCur.acc.claims.a r.inCur.acc.claims.h fi.lenH fi.auditA fi.auditH fi.guardA fi.guardH yr base ep.2.1 l2 z hmem
  have he : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .h z.parts =
      endpointHLookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) (r.inCur.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH (E.view y ep).2.1 z.parts := by
    rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
    rfl
  exact hl.trans ((congrArg (fun vw => endpointHLookup (dA := 33) (gA := 3) (dH := 66) (gH := 3) (r.inCur.acc.claims.h ++ [inputSum]) fi.lenH fi.auditH vw z.parts) hv).symm.trans he.symm)

/-- Native output A lookup at the EXACT total endpoint family. Reference
parts are intermediate metadata; its audit and all reference choices are internal. -/
theorem total_output_a (y : AdmissibleFor R vd)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩))
    (z : Block.ZClaim)
    (hmem : let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc; ∃ q ∈ r.outCur.acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_outcTA P.statement (outcWitness_of_adm P.statement (cfg.hStmt₀.symm ▸ hOut) (SolB1DAHData.admissibleInput yr).val (SolB1DAHData.admissibleInput yr).property) (CompleteNativeCoinsBridge.jOutcCoinsToRand ep.2.2 l2)).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .a z.parts := by
  intro r P yr E
  let facts := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV
  let fi := facts.choose
  let fo := facts.choose_spec.choose
  let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
  let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
  let D := nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
  have hn := facts.choose_spec.choose_spec y ep.2.1 ep.2.2
  have hp := canonical_output_projection P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    r.ends.input.am.2.2.1 r.ends.output.am.2.2.1 Di Do
    r.inCur.acc.claims.a r.inCur.acc.claims.h r.outCur.acc.claims.a r.outCur.acc.claims.h fi fo
  have hd : E.outAH = D.output := rfl
  have hvE : (E.view y ep).2.2 = D.output.view y ep.2.2 :=
    (endpointView_out E y ep).trans (congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor R vd) ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => A.view y ep.2.2) hd)
  have hvC := congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict) ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => A.view yr ep.2.2) hp
  have hv := hvE.trans (hn.2.trans hvC)
  have hl := SolB1DEndReaders.output_a_lookup P.stageTag P.statement (cfg.hStmt₀.symm ▸ hOut) P.weightsDigest P.outRow P.verdict (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2 Do r.outCur.acc.claims.a r.outCur.acc.claims.h fo.lenH fo.auditA fo.auditH fo.guardA fo.guardH yr ep.2.2 l2 z hmem
  have he : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .a z.parts =
      endpointALookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) r.outCur.acc.claims.a fo.auditA (E.view y ep).2.2 z.parts := by
    rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
    rfl
  exact hl.trans ((congrArg (fun vw => endpointALookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) r.outCur.acc.claims.a fo.auditA vw z.parts) hv).symm.trans he.symm)

/-- Native output H lookup at the EXACT total endpoint family. Reference
parts are intermediate metadata; its audit and all reference choices are internal. -/
theorem total_output_h (y : AdmissibleFor R vd)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩))
    (z : Block.ZClaim)
    (hmem : let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc; ∃ q ∈ (r.outCur.acc.claims.h ++ [outputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 38 12 0 (tabMat 38 12 (shdP_outcTH P.statement (outcWitness_of_adm P.statement (cfg.hStmt₀.symm ▸ hOut) (SolB1DAHData.admissibleInput yr).val (SolB1DAHData.admissibleInput yr).property) (CompleteNativeCoinsBridge.jOutcCoinsToRand ep.2.2 l2) (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .h z.parts := by
  intro r P yr E
  let facts := readerReference_views hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV
  let fi := facts.choose
  let fo := facts.choose_spec.choose
  let Di := phaseDraws (extend v) jInOpenBase 4 3 41 3 4 76 4
  let Do := phaseDraws (extend v) jOutOpenBase 8 29 76 16 10 38 5
  let D := nativeAH_total hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
  have hn := facts.choose_spec.choose_spec y ep.2.1 ep.2.2
  have hp := canonical_output_projection P (cfg.hStmt₀.symm ▸ hV) (cfg.hStmt₀.symm ▸ hOut)
    r.ends.input.am.2.2.1 r.ends.output.am.2.2.1 Di Do
    r.inCur.acc.claims.a r.inCur.acc.claims.h r.outCur.acc.claims.a r.outCur.acc.claims.h fi fo
  have hd : E.outAH = D.output := rfl
  have hvE : (E.view y ep).2.2 = D.output.view y ep.2.2 :=
    (endpointView_out E y ep).trans (congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor R vd) ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => A.view y ep.2.2) hd)
  have hvC := congrArg (fun A : PcsAHData GF shdP_K (AdmissibleFor P.statement P.verdict) ⟨shdP_outcASpec,shdP_outcHSpec⟩ 256 256 => A.view yr ep.2.2) hp
  have hv := hvE.trans (hn.2.trans hvC)
  have hl := SolB1DEndReaders.output_h_lookup P.stageTag P.statement (cfg.hStmt₀.symm ▸ hOut) P.weightsDigest P.outRow P.verdict (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2 Do r.outCur.acc.claims.a r.outCur.acc.claims.h fo.lenH fo.auditA fo.auditH fo.guardA fo.guardH yr ep.2.2 l2 z hmem
  have he : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .h z.parts =
      endpointHLookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) (r.outCur.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH (E.view y ep).2.2 z.parts := by
    rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
    rfl
  exact hl.trans ((congrArg (fun vw => endpointHLookup (dA := 16) (gA := 29) (dH := 16) (gH := 9) (r.outCur.acc.claims.h ++ [outputSum]) fo.lenH fo.auditH vw z.parts) hv).symm.trans he.symm)

include hx0 ha hc in
/-- Generated token claims are evaluated by the EXACT total endpoint reader;
its generated header/proximity guards are derived from the chosen packet. -/
theorem total_token (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec) (z : Block.ZClaim)
    (hz : z.parts = (nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd).form.tokenZClaim.parts) :
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 6 8 0 (tabMat 6 8
      (shdP_epTable (Hdr := Unit) cfg.P₀.stageTag y.val (CompleteNativeCoinsBridge.jTeCoinsToEpx ep.1)).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        (E.view y ep)).1 .inp z.parts := by
  intro E
  let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd
  obtain ⟨hh,ht,hd⟩ := readerReference_token hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hE : E.te = N.data := rfl
  have hv := (endpointView_token E y ep).trans
    (congrArg (fun A : PcsStdData GF shdP_K (AdmissibleFor R vd) shdP_teSpec 256 => A.view y ep.1) (hE.trans hd))
  have hl := SolB1DEndReaders.token_lookup (Hdr := Unit) cfg.P₀.stageTag (fun y : AdmissibleFor R vd => y.val)
    (tokenIndices (extend v) (jInOpenBase + 338 + 9)) N.form.cd N.form.cm N.form.point
    (fpVec (extend v) (jInOpenBase + 338) 1) (fpVec (extend v) (jInOpenBase + 338 + 1) 6) hh ht y ep.1 z hz
  have he : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
      (E.view y ep)).1 .inp z.parts = endpointTokenLookup N.form.cd N.form.cm N.form.point (E.view y ep).1 z.parts := by
    rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
    rfl
  exact hl.trans ((congrArg (fun vw => endpointTokenLookup N.form.cd N.form.cm N.form.point vw z.parts) hv).symm.trans he.symm)

/-- Refused vectors use the same empty reader branch as the total model's
refusal construction. No input or coin can influence this branch. -/
theorem endpointReadersTotal_refused
    (hnot : ¬ jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV =
      emptyEndpointReaders := by
  classical
  simp only [endpointReadersTotal,dite_eq_left hx0,dite_eq_right hnot]

/-- Ordinary parts membership transports through the actual accumulated
claim-parts coupling, independently of the private claim values. -/
theorem reference_part_member (a b : List Block.ZClaim)
    (hp : a.map Block.ZClaim.parts = b.map Block.ZClaim.parts) (z : Block.ZClaim)
    (hm : ∃ q ∈ a, q.parts = z.parts) : ∃ q ∈ b, q.parts = z.parts := by
  have hz : z.parts ∈ a.map Block.ZClaim.parts := by
    obtain ⟨q,hq,hp⟩ := hm
    exact List.mem_map.mpr ⟨q,hq,hp⟩
  rw [hp] at hz
  exact List.mem_map.mp hz


/-- The actual original input closing cursor, with no reference choices. -/
noncomputable def runInputCursor (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends) : SlotCursor :=
  let x := asAdm y
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) (fun _ => zeroDig) (extend v)
  cursorOf (mkStartState s h.header h.source) e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2

def runOutputCursor (e : Ends) : SlotCursor :=
  cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2

/-- Every actual same-verdict accepted packet agrees with the total family's
OWN chosen reference on the heads and all ordinary claim parts. -/
theorem actual_reference_parts (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    e.input.am.2.2.1 = r.ends.input.am.2.2.1 ∧ e.output.am.2.2.1 = r.ends.output.am.2.2.1 ∧
    SolB1DCursorParts.ClaimPartsEq (runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims r.inCur.acc.claims ∧
    SolB1DCursorParts.ClaimPartsEq (runOutputCursor e).acc.claims r.outCur.acc.claims := by
  intro r
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hv : verdictOf (asAdm y) = verdictOf r.input :=
    (verdict_asAdm y).trans (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).symm
  exact SolB1DPhaseValues.ends_heads_parts hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) r.input hv cs r.coins
    (fun _ => zeroDig) (extend v) e r.ends he hr

/-- The reference token claim list has the exact generated parts of the
same total native token data used by the reader. -/
theorem reference_token_parts :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let N := nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd
    r.inCur.acc.claims.inp.map Block.ZClaim.parts = [N.form.tokenZClaim.parts] := by
  intro r N
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let cut := endTokenCut hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends
  let hg := endTokenCut_generated hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr
  have hk := endTokenCut_success hL R hR hW hIn hOut cfg hdom hsh dBase r.input r.coins (fun _ => zeroDig) (extend v) r.ends hr
  let p := tokenOfCut hL (fun y : AdmissibleFor R vd => y.val) cut hg
    (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk
  have hN : N = p := nativeTokenTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hf := tokenOfCut_form hL (fun y : AdmissibleFor R vd => y.val) cut hg
    (fun _ => zeroDig) (extend v) (jInOpenBase + 338) r.ends.token hk
  rw [hN,hf]
  exact formOfGenerated_parts cut.claims hg

include hx0 ha hc in
/-- A generated token query from the ACTUAL final input cursor has the
parts expected by the total reader; no reference-parts premise is added. -/
theorem actual_token_parts (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ (runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.inp, q.parts = z.parts) :
    z.parts = (nativeTokenTotal hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB v vd).form.tokenZClaim.parts := by
  have hp := actual_reference_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he
  have hz := reference_part_member _ _ hp.2.2.1.inp z hm
  obtain ⟨q,hq,hparts⟩ := hz
  have hm' : z.parts ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).inCur.acc.claims.inp.map Block.ZClaim.parts :=
    List.mem_map.mpr ⟨q,hq,hparts⟩
  rw [reference_token_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc] at hm'
  exact List.mem_singleton.mp hm'


theorem reference_part_member_append (a b tail : List Block.ZClaim)
    (hp : a.map Block.ZClaim.parts = b.map Block.ZClaim.parts) (z : Block.ZClaim)
    (hm : ∃ q ∈ a ++ tail, q.parts = z.parts) : ∃ q ∈ b ++ tail, q.parts = z.parts := by
  apply reference_part_member (a ++ tail) (b ++ tail) ?_ z hm
  simpa only [List.map_append] using congrArg (fun ps => ps ++ tail.map Block.ZClaim.parts) hp

/-- Query membership is transported from the actual final input cursor;
no caller-supplied reference-membership premise is required. -/
theorem actual_input_a_member (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim) (hm : ∃ q ∈ (runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    ∃ q ∈ r.inCur.acc.claims.a, q.parts = z.parts := by
  have hp := actual_reference_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he
  exact reference_part_member _ _ hp.2.2.1.a z hm

/-- Query membership is transported from the actual final input cursor;
no caller-supplied reference-membership premise is required. -/
theorem actual_input_h_member (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim) (hm : ∃ q ∈ ((runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.h ++ [inputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    ∃ q ∈ (r.inCur.acc.claims.h ++ [inputSum]), q.parts = z.parts := by
  have hp := actual_reference_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he
  exact reference_part_member_append _ _ [inputSum] hp.2.2.1.h z hm

/-- Query membership is transported from the actual final output cursor;
no caller-supplied reference-membership premise is required. -/
theorem actual_output_a_member (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim) (hm : ∃ q ∈ (runOutputCursor e).acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    ∃ q ∈ r.outCur.acc.claims.a, q.parts = z.parts := by
  have hp := actual_reference_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he
  exact reference_part_member _ _ hp.2.2.2.a z hm

/-- Query membership is transported from the actual final output cursor;
no caller-supplied reference-membership premise is required. -/
theorem actual_output_h_member (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim) (hm : ∃ q ∈ ((runOutputCursor e).acc.claims.h ++ [outputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    ∃ q ∈ (r.outCur.acc.claims.h ++ [outputSum]), q.parts = z.parts := by
  have hp := actual_reference_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he
  exact reference_part_member_append _ _ [outputSum] hp.2.2.2.h z hm

/-- Actual accumulated query parts give the total-family reader law; all
reference choices, pure audits and reference-membership facts are internal. -/
theorem actual_input_a_reader (y : AdmissibleFor R vd) (base : IncRandU1)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ (runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let _P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 41 12 0 (tabMat 41 12 (shdP_incTA yr.val (CompleteNativeCoinsBridge.jIncCoinsToRand base ep.2.1 l2).toR13).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .a z.parts := by
  exact total_input_a hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y base ep l2 z
    (actual_input_a_member hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he z hm)

/-- Actual accumulated query parts give the total-family reader law; all
reference choices, pure audits and reference-membership facts are internal. -/
theorem actual_input_h_reader (y : AdmissibleFor R vd) (base : IncRandU1)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ ((runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.h ++ [inputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_incTH P.statement P.embeddingDigest yr.val (CompleteNativeCoinsBridge.jIncCoinsToRand base ep.2.1 l2).toR13 r.ends.input.am.2.2.1).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).1 .h z.parts := by
  exact total_input_h hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y base ep l2 z
    (actual_input_h_member hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he z hm)

/-- Actual accumulated query parts give the total-family reader law; all
reference choices, pure audits and reference-membership facts are internal. -/
theorem actual_output_a_reader (y : AdmissibleFor R vd)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩))
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ (runOutputCursor e).acc.claims.a, q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 76 12 0 (tabMat 76 12 (shdP_outcTA P.statement (outcWitness_of_adm P.statement (cfg.hStmt₀.symm ▸ hOut) (SolB1DAHData.admissibleInput yr).val (SolB1DAHData.admissibleInput yr).property) (CompleteNativeCoinsBridge.jOutcCoinsToRand ep.2.2 l2)).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .a z.parts := by
  exact total_output_a hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep l2 z
    (actual_output_a_member hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he z hm)

/-- Actual accumulated query parts give the total-family reader law; all
reference choices, pure audits and reference-membership facts are internal. -/
theorem actual_output_h_reader (y : AdmissibleFor R vd)
    (ep : JEndpointPcsCoins jInstalledEpSpec) (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩))
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ ((runOutputCursor e).acc.claims.h ++ [outputSum]), q.parts = z.parts) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    let P := dInstStatic cfg (verdictOf r.input)
    let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 38 12 0 (tabMat 38 12 (shdP_outcTH P.statement (outcWitness_of_adm P.statement (cfg.hStmt₀.symm ▸ hOut) (SolB1DAHData.admissibleInput yr).val (SolB1DAHData.admissibleInput yr).property) (CompleteNativeCoinsBridge.jOutcCoinsToRand ep.2.2 l2) (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV (E.view y ep)).2 .h z.parts := by
  exact total_output_h hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep l2 z
    (actual_output_h_member hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he z hm)


include hx0 ha hc in
/-- Actual token-query membership supplies the generated total-token parts
internally, at every original token coin and evaluated input. -/
theorem actual_token_reader (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ (runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e).acc.claims.inp, q.parts = z.parts) :
    let E := nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd
    Link.claimSem shdP_U 6 8 0 (tabMat 6 8
      (shdP_epTable (Hdr := Unit) cfg.P₀.stageTag y.val (CompleteNativeCoinsBridge.jTeCoinsToEpx ep.1)).rows) z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        (E.view y ep)).1 .inp z.parts := by
  exact total_token hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep z
    (actual_token_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y cs e he z hm)

/-- Concrete admitted claim parts retain membership after their private
values change. This exercises the coupling used by the total reader laws. -/
theorem reference_member_nv :
    ∃ q ∈ (SolB1DCursorParts.fixtureCursor Fp2.one).acc.claims.a,
      q.parts = (SolB1DAHData.fixtureClaim 33).parts := by
  apply reference_part_member _ _ SolB1DCursorParts.fixture_parts.a
  refine ⟨{ SolB1DAHData.fixtureClaim 33 with value := Fp2.zero }, ?_, rfl⟩
  simp [SolB1DCursorParts.fixtureCursor, SolB1DCursorParts.fixtureClaims, SolB1DAHData.fixtureClaims]
  exact ⟨0,by decide,rfl⟩

/-- A same-length claim list with missing ordinary parts cannot supply the
native query, even though its private value is still canonical. -/
theorem reference_member_refuses :
    ¬ ∃ q ∈ [{ SolB1DAHData.fixtureClaim 33 with parts := [], value := Fp2.one }],
      q.parts = (SolB1DAHData.fixtureClaim 33).parts := by
  rintro ⟨q,hq,hp⟩
  have hq' := List.mem_singleton.mp hq
  subst q
  have hl := congrArg List.length hp
  exact (by decide : (0 : ℕ) ≠ 3) hl

/-- Component fixture: original admitted native readers plus concrete
ordinary-parts transport with changed values and a rejected query control.
The final witness still requires the deployed honest-sample instance. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP JHonest.AdmTokSJ.admRunS JHonest.AdmTokSJ.admTokS = some 0 ∧
    ((SolB1DCursorParts.fixtureCursor Fp2.zero).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value ≠
      ((SolB1DCursorParts.fixtureCursor Fp2.one).acc.claims.a.getD 0 (SolB1DAHData.fixtureClaim 0)).value
  honestAccepts _ := SolB1DEndReaders.inputReaderNV ∧
    (∃ q ∈ (SolB1DCursorParts.fixtureCursor Fp2.one).acc.claims.a,
      q.parts = (SolB1DAHData.fixtureClaim 33).parts) ∧
    ¬ ∃ q ∈ [{ SolB1DAHData.fixtureClaim 33 with parts := [], value := Fp2.one }],
      q.parts = (SolB1DAHData.fixtureClaim 33).parts

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨JHonest.AdmTokSJ.admTokS_admissible,SolB1DCursorParts.fixture_value_changed⟩,
    SolB1DEndReaders.input_reader_nv,reference_member_nv,reference_member_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders
