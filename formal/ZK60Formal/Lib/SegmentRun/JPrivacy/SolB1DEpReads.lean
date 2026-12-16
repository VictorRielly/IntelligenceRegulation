/-
Native endpoint source readers at the total family's public reference.
Original accepted slot definitions supply every queried ordinary claim.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DQueryClaims
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2IncF
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2OutF

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEpReads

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

open ZK60.Exec.Block
open ZK60.J ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest.IncSlotsJ (incCsL)
open ZK60.Lib.SegmentRun.JHonest.OutcSlotsJ (outcCsL)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incBp incEl incB0 incDfU incAsgL1 incRndL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outChU outBp outB0 outDfU outAsgL1 outWit outRndL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf slotDr)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders hiding nonVacuity nonVacuitySpec
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)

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


variable (hV : R.inp.V = 131072)

/-- Both original head draw lists are exactly the existing public readers. -/
theorem reference_heads :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    r.ends.input.am.2.2.1 = incChU (extend v) ∧ r.ends.output.am.2.2.1 = outChU (extend v) := by
  intro r
  have he := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let P := dInstStatic cfg (verdictOf r.input)
  let C := shieldConfigR lrV2 P
  let smp := dSampleStatic R hR hW hIn hOut cfg dBase r.input r.coins
  let hd := headAt hL cfg hdom hsh r.coins smp (verdictOf r.input) (fun _ => zeroDig) (extend v)
  let st := mkStartState smp hd.header hd.source
  have hi := congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) he.2.1.2.1
  have ho := congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) he.2.2.1.1
  exact ⟨hi.trans (ZkSD2Stg.jIncAMHeadProg_res_ch hL r.coins (.inl .inA) (.inl (.segM ⟨0,by decide⟩))
      C smp r.ends.input.bind.2 (fun _ => zeroDig) (extend v) B1RunProg.jInBase),
    ho.trans (ZkSD2Stg.jOutcHeadProg_res_ch hL r.coins (.inl .outA) (.inl (.segM ⟨27,by decide⟩))
      C smp r.ends.stages.block.1 (fun _ => zeroDig) (extend v) B1RunProg.jOutBase)⟩

/-- The input query family uses exactly the existing per-segment public
parameters and loop definition, at the total family's own reference list. -/
theorem reference_input_queries :
    SolB1DQueryClaims.SlotQueryParts (incBp cfg vd (extend v)) (incEl cfg vd) jIncSel (extend v)
      Fp2.zero Fp2.zero Fp2.zero [] incB0 4 0 (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).inCur := by
  have he := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hq := (SolB1DQueryClaims.ends_query_parts hL R hR hW hIn hOut cfg hdom hsh dBase _ _
    (fun _ => zeroDig) (extend v) _ he).1
  have hh := (reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).1
  have hv := readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  rw [hh,hv] at hq
  exact hq

/-- The output query family uses its exact public head and native base. -/
theorem reference_output_queries :
    SolB1DQueryClaims.SlotQueryParts (outBp cfg vd) (fun _ => (outBp cfg vd).endpointLogN) jOutcSel (extend v)
      (OutcV.bga (outChU (extend v))).1 (OutcV.bga (outChU (extend v))).2.1 (OutcV.bga (outChU (extend v))).2.2
      [] outB0 8 0 (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).outCur := by
  have he := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hq := (SolB1DQueryClaims.ends_query_parts hL R hR hW hIn hOut cfg hdom hsh dBase _ _
    (fun _ => zeroDig) (extend v) _ he).2
  have hh := (reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).2
  have hv := readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  rw [hh,hv] at hq
  exact hq

/-- Unrecorded private-table membership is the original pushed-table list. -/
theorem pushed_private_member (sel : Option Lane) (cm : Block.Cm) (tabs : List Tab) (p : Priv)
    (hp : Tab.priv p ∈ tabs) (hn : recB sel p = false) (hc : p.cm = cm) : p ∈ pushedPrivs sel cm tabs := by
  induction tabs with
  | nil => cases hp
  | cons t ts ih =>
    cases t with
    | eq a b =>
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact ih hp
    | pub a =>
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact ih hp
    | priv q =>
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
        simp [pushedPrivs,hn,hc]
      · exact List.mem_append_right _ (ih hp)

/-- Input source-table data at the same public reference used by the
canonical total endpoint encoder. Only input proof transport varies. -/
noncomputable def inputSource (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) : Block.Cm → Block.ZClaim → shdP_K :=
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let P := dInstStatic cfg (verdictOf r.input)
  let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
  incCsL P.stageTag P.statement P.embeddingDigest yr.val (CompleteNativeCoinsBridge.jTeCoinsToEpx ep.1)
    (CompleteNativeCoinsBridge.jIncCoinsToRand dBase.input ep.2.1 l2).toR13 r.ends.input.am.2.2.1

/-- The input reference source equals the total auxiliary reader at every
queried endpoint commitment. Reference membership is intermediate only. -/
theorem inputSource_read (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (cm : Block.Cm) (hn : cm ≠ .out)
    (z : Block.ZClaim)
    (hm : ∃ q ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).inCur.acc.claims.get cm, q.parts = z.parts) :
    inputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ep l2 cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ep)).1 cm z.parts := by
  cases cm with
  | a => exact total_input_a hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y dBase.input ep l2 z hm
  | h =>
    obtain ⟨q,hq,hparts⟩ := hm
    exact total_input_h hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y dBase.input ep l2 z ⟨q,List.mem_append_left _ hq,hparts⟩
  | inp =>
    obtain ⟨q,hq,hparts⟩ := hm
    have hp : z.parts ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).inCur.acc.claims.inp.map Block.ZClaim.parts :=
      List.mem_map.mpr ⟨q,hq,hparts⟩
    rw [reference_token_parts hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc] at hp
    have hl := total_token hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep z (List.mem_singleton.mp hp)
    have hs : inputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ep l2 .inp z =
        Link.claimSem shdP_U 6 8 0 (tabMat 6 8 (shdP_epTable (Hdr := Unit) cfg.P₀.stageTag y.val
          (CompleteNativeCoinsBridge.jTeCoinsToEpx ep.1)).rows) z := by
      unfold inputSource incCsL incCs
      rw [readerInputCast_val]
      rfl
    exact hs.trans hl
  | out => exact (hn rfl).elim

/-- Generic source transport keeps concrete configurations out of the
unifier; only their proved equality and input/head values are used. -/
theorem inc_source_config_congr (P Q : ShieldInstance) (hP : P = Q)
    (x y : shieldS0.Tok → ℕ) (hx : x = y) (ch ch' : List Fp2) (hh : ch = ch')
    (ep : EpxSalt 6) (rnd : IncRand) :
    incCsL P.stageTag P.statement P.embeddingDigest x ep rnd ch =
      incCsL Q.stageTag Q.statement Q.embeddingDigest y ep rnd ch' := by
  cases hP
  cases hx
  cases hh
  rfl

open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)

/-- The reference source is exactly D2's existing input assignment at
arbitrary Level-1 coins and the original native Level-2 coin projection. -/
theorem inputSource_asg (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB')
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) :
    inputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ω.1 l2 = incAsgL1 cfg dBase l2 vd y ω (extend v) := by
  have hP := congrArg (dInstStatic cfg) (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc)
  exact inc_source_config_congr _ _ hP _ _ (readerInputCast_val hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y)
    _ _ (reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).1 _ _

/-- The native input definitions cannot push the selected boundary's OUT
commitment, at any canonical fixed-answer draw list. -/
theorem canonical_inc_noOut (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (t : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hlen : dr.length = (V.bp cx).draws t) (hcan : ∀ d ∈ dr, d.Canon)
    (hdf : (atLog (V.bp cx) (incElog V.pub V.geo.bLogN t)).define t hist dr = .ok df) :
    pushedPrivs (jIncSel t) .out df.tabs = [] := by
  change incDefine V.pub V.geo cx t hist dr = .ok df at hdf
  change dr.length = incDraws V.pub t at hlen
  match t, hdf, hlen with
  | 0, hdf, _ => exact IoClaimsJ.inc0_noOut V.pub V.geo _ df hdf
  | 1, hdf, hlen =>
    have hl : dr.length = 17 := by rw [hlen]; change V.pub.tiLog + 4 + 1 = 17; rw [hti]
    have h := incDefQZC_eq_of_ok V.pub V.geo cx hti dr hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 2, hdf, hlen =>
    have hl : dr.length = 20 := by rw [hlen]; change V.pub.vocLog + 2 + 1 = 20; rw [hvoc]
    have h := incDefTZC_eq_of_ok V.pub V.geo cx hvoc dr hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 3, hdf, _ => exact IoClaimsJ.inc3_noOut V.pub V.geo df hdf
  | k + 4, hdf, _ => cases hdf

include hL hR hW hIn hOut hdom hsh dBase hx0 ha hc in
/-- At every actual public definition, an unrecorded input query belongs
to the endpoint commitments rather than the separately recorded source. -/
theorem input_query_nonout (t : ℕ) (ht : t < 4) (p : Priv)
    (hp : Tab.priv p ∈ (incDfU cfg vd (extend v) t).tabs) (hn : recB (jIncSel t) p = false) : p.cm ≠ .out := by
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hd := (ZkSD2Def.jAccepts_defs L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha r.input r.coins).1 t ht
  rw [readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc] at hd
  have hdef := ZkSD2Def.loopDf_spec hd
  simp only [Nat.zero_add] at hdef
  have logs := shdP_incPub_logs (dInstStatic cfg vd).statement (dInstStatic cfg vd).embeddingDigest (dInstStatic cfg vd).embeddingFold
  have hno := canonical_inc_noOut (incCfg cfg vd).input (incCtx (incCfg cfg vd).input.pub (incChU (extend v)))
    logs.1 logs.2.1 t
    (ZkSD2Def.loopHist (incBp cfg vd (extend v)) (extend v) Fp2.zero Fp2.zero Fp2.zero [] incB0 0 t)
    (slotDr (incBp cfg vd (extend v)) (extend v) (incB0 + slotsFixedLen (incBp cfg vd (extend v)) 0 t) t)
    (incDfU cfg vd (extend v) t)
    (ZkSD2IncF.slotDr_len _ _ _ _) (ZkSD2IncF.slotDr_canon _ _ _ _) hdef
  intro hout
  have hm := pushed_private_member (jIncSel t) .out (incDfU cfg vd (extend v) t).tabs p hp hn hout
  rw [hno] at hm
  cases hm

include hx0 ha in
/-- Every original public input slot query reads its value from the exact
total endpoint view. Query membership, source transport and the selected
boundary exclusion are all derived internally. -/
theorem InEpReads_native (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB')
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (t : ℕ) (ht : t < 4) (p : Priv)
    (hp : Tab.priv p ∈ (incDfU cfg vd (extend v) t).tabs) (hn : recB (jIncSel t) p = false) :
    let P := atLog (incBp cfg vd (extend v)) (incEl cfg vd t)
    let rhoFull := slotRhoFull P (extend v) (incB0 + slotsFixedLen (incBp cfg vd (extend v)) 0 t) t
    let z := buildClaim P p (claimPoint p (rhoFull.take (slotShape P t).1))
      (oneMinusProd (rhoFull.drop (slotShape P t).1)) (maskCoef (rhoFull.drop (slotShape P t).1) p.extRound) Fp2.zero
    incAsgL1 cfg dBase l2 vd y ω (extend v) p.cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ω.1)).1 p.cm z.parts := by
  intro P rhoFull z
  let hc : Nonempty (AdmissibleFor R vd) := ⟨y⟩
  have hq := reference_input_queries hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc t ht
  simp only [Nat.zero_add] at hq
  have hm := hq p.cm p
    (pushed_private_member (jIncSel t) p.cm _ p hp hn rfl)
  have hmem : ∃ q ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).inCur.acc.claims.get p.cm, q.parts = z.parts := by
    simpa only [Nat.zero_add,incDfU] using hm
  have hread := inputSource_read hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ω.1 l2 p.cm
    (input_query_nonout hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc t ht p hp hn) z hmem
  rw [inputSource_asg hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ω l2] at hread
  exact hread

/-- The native output source at the exact same reference and input cast
as the total endpoint encoder. -/
noncomputable def outputSource (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩)) : Block.Cm → Block.ZClaim → shdP_K :=
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let P := dInstStatic cfg (verdictOf r.input)
  let yr := readerInputCast hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y
  outcCsL P.statement (outcWitness_of_adm P.statement (cfg.hStmt₀.symm ▸ hOut)
    (SolB1DAHData.admissibleInput yr).val (SolB1DAHData.admissibleInput yr).property)
    (CompleteNativeCoinsBridge.jOutcCoinsToRand ep.2.2 l2)
    (OutcV.bga r.ends.output.am.2.2.1).2.1 (OutcV.bga r.ends.output.am.2.2.1).2.2

/-- Native output source values are read from the exact total auxiliary
view; both unused endpoint commitments are identically zero. -/
theorem outputSource_read (y : AdmissibleFor R vd) (ep : JEndpointPcsCoins jInstalledEpSpec)
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨27,by decide⟩)) (cm : Block.Cm) (z : Block.ZClaim)
    (hm : ∃ q ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).outCur.acc.claims.get cm, q.parts = z.parts) :
    outputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ep l2 cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ep)).2 cm z.parts := by
  cases cm with
  | a => exact total_output_a hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep l2 z hm
  | h =>
    obtain ⟨q,hq,hparts⟩ := hm
    exact total_output_h hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ep l2 z ⟨q,List.mem_append_left _ hq,hparts⟩
  | inp =>
    have hs : outputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ep l2 .inp z = 0 := by
      unfold outputSource outcCsL
      exact OutcSlotsJ.outcCs_inp_tb0 _ _ z
    have hz : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase
        (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ep)).2 .inp z.parts = 0 := by
      rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
      rfl
    exact hs.trans hz.symm
  | out =>
    have hs : outputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ep l2 .out z = 0 := rfl
    have hz : (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase
        (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ep)).2 .out z.parts = 0 := by
      rw [endpointReadersTotal_serving hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV]
      rfl
    exact hs.trans hz.symm

/-- Generic statement/input transport for the native output witness,
without reducing any concrete deployed configuration. -/
theorem out_source_adm_congr (R₁ R₂ : ClassifyRunPublicP shieldS0) (hR : R₁ = R₂)
    (ho₁ : R₁.out.Valid) (ho₂ : R₂.out.Valid) (v₁ v₂ : ℕ) (hv : v₁ = v₂)
    (y₁ : AdmissibleFor R₁ v₁) (y₂ : AdmissibleFor R₂ v₂) (hy : y₁.val = y₂.val)
    (rnd : OutcRand) (g₁ g₂ a₁ a₂ : Fp2) (hg : g₁ = g₂) (ha : a₁ = a₂) :
    outcCsL R₁ (outcWitness_of_adm R₁ ho₁ (SolB1DAHData.admissibleInput y₁).val
      (SolB1DAHData.admissibleInput y₁).property) rnd g₁ a₁ =
    outcCsL R₂ (outWit ho₂ v₂ y₂) rnd g₂ a₂ := by
  cases hR
  cases hv
  have hyy : y₁ = y₂ := Subtype.ext hy
  cases hyy
  cases hg
  cases ha
  rfl

/-- The output reference source is exactly the existing D2 assignment,
for every evaluated input and native Level-1 coin. -/
theorem outputSource_asg (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB') (l2 : ShdL2Coins GF shdP_K shdP_L2Spec) :
    outputSource hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ω.1 (l2 ⟨27,by decide⟩) = outAsgL1 hOut dBase l2 vd y ω (extend v) := by
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let P := dInstStatic cfg (verdictOf r.input)
  exact out_source_adm_congr P.statement R cfg.hStmt₀ (cfg.hStmt₀.symm ▸ hOut) hOut P.verdict vd
    (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc) _ y (readerInputCast_val hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y) _ _ _ _ _
    (congrArg (fun ch => (OutcV.bga ch).2.1) (reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).2)
    (congrArg (fun ch => (OutcV.bga ch).2.2) (reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).2)

include hx0 ha in
/-- Every public original output query reads from the exact total endpoint
view; private-table membership and source transport are internal. -/
theorem OutEpReads_native (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB') (l2 : ShdL2Coins GF shdP_K shdP_L2Spec)
    (t : ℕ) (ht : t < 8) (p : Priv)
    (hp : Tab.priv p ∈ (outDfU cfg vd (extend v) t).tabs) (hn : recB (jOutcSel t) p = false) :
    let P := atLog (outBp cfg vd) (outBp cfg vd).endpointLogN
    let rhoFull := slotRhoFull P (extend v) (outB0 + slotsFixedLen (outBp cfg vd) 0 t) t
    let z := buildClaim P p (claimPoint p (rhoFull.take (slotShape P t).1))
      (oneMinusProd (rhoFull.drop (slotShape P t).1)) (maskCoef (rhoFull.drop (slotShape P t).1) p.extRound) Fp2.zero
    outAsgL1 hOut dBase l2 vd y ω (extend v) p.cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ω.1)).2 p.cm z.parts := by
  intro P rhoFull z
  let hc : Nonempty (AdmissibleFor R vd) := ⟨y⟩
  have hq := reference_output_queries hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc t ht
  simp only [Nat.zero_add] at hq
  have hm := hq p.cm p
    (pushed_private_member (jOutcSel t) p.cm _ p hp hn rfl)
  have hmem : ∃ q ∈ (readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).outCur.acc.claims.get p.cm, q.parts = z.parts := by
    simpa only [Nat.zero_add,outDfU] using hm
  have hread := outputSource_read hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc hV y ω.1 (l2 ⟨27,by decide⟩) p.cm z hmem
  rw [outputSource_asg hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc y ω l2] at hread
  exact hread

/-- Equal public slot geometry gives identical fixed sumcheck challenges. -/
theorem slot_rhos_stgSame {P Q : BlockParams} (hs : StgSame P Q) (u : ℕ → Dig) (base t : ℕ) :
    slotRhoFull P u base t = slotRhoFull Q u base t := by
  unfold slotRhoFull ZkSD2Acc.slotRPos HonestClassify.slotN Block.slotShape
  rw [hs.1,hs.2]

/-- The input law's native original challenges are exactly D2 segRhos. -/
theorem input_rhos_seg (u : ℕ → Dig) (t : Fin (shdSegNS ⟨0,by decide⟩)) :
    slotRhoFull (atLog (incBp cfg vd u) (incEl cfg vd t.val)) u
      (incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val) t.val = ZkSD2Rd.segRhos u ⟨0,by decide⟩ t := by
  have hs : StgSame (incBp cfg vd u) B1StageProg.jIncP0 := B1StageRunIn.shieldConfigR_inc_stgSame _ _
  change slotRhoFull (atLog (incBp cfg vd u) (incEl cfg vd t.val)) u
    (incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val) t.val =
      slotRhoFull B1StageProg.jIncP0 u (incB0 + slotsFixedLen B1StageProg.jIncP0 0 t.val) t.val
  rw [slotsFixedLen_of_stgSame hs]
  exact slot_rhos_stgSame ⟨hs.1,hs.2⟩ u _ _

/-- The output law's native original challenges are exactly D2 segRhos. -/
theorem output_rhos_seg (u : ℕ → Dig) (t : Fin (shdSegNS ⟨27,by decide⟩)) :
    slotRhoFull (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) u
      (outB0 + slotsFixedLen (outBp cfg vd) 0 t.val) t.val = ZkSD2Rd.segRhos u ⟨27,by decide⟩ t := by
  have hs : StgSame (outBp cfg vd) QLTopB.cCfg.output.bp := B1StageRunIn.shieldConfigR_outc_stgSame _
  change slotRhoFull (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) u
    (outB0 + slotsFixedLen (outBp cfg vd) 0 t.val) t.val =
      slotRhoFull QLTopB.cCfg.output.bp u (outB0 + slotsFixedLen QLTopB.cCfg.output.bp 0 t.val) t.val
  rw [slotsFixedLen_of_stgSame hs]
  exact slot_rhos_stgSame ⟨hs.1,hs.2⟩ u _ _

include hx0 ha in
/-- The exact endpoint-read law at D2's fixed segment challenge vector. -/
theorem InEpReads (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB')
    (l2 : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (t : Fin (shdSegNS ⟨0,by decide⟩)) (p : Priv)
    (hp : Tab.priv p ∈ (incDfU cfg vd (extend v) t.val).tabs) (hn : recB (jIncSel t.val) p = false) :
    let P := atLog (incBp cfg vd (extend v)) (incEl cfg vd t.val)
    let rhoFull := ZkSD2Rd.segRhos (extend v) ⟨0,by decide⟩ t
    let z := buildClaim P p (claimPoint p (rhoFull.take (slotShape P t.val).1))
      (oneMinusProd (rhoFull.drop (slotShape P t.val).1)) (maskCoef (rhoFull.drop (slotShape P t.val).1) p.extRound) Fp2.zero
    incAsgL1 cfg dBase l2 vd y ω (extend v) p.cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ω.1)).1 p.cm z.parts := by
  have h := InEpReads_native hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hV y ω l2 t.val t.isLt p hp hn
  simpa only [input_rhos_seg] using h

include hx0 ha in
/-- The exact endpoint-read law at D2's fixed segment challenge vector. -/
theorem OutEpReads (y : AdmissibleFor R vd)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain}
    {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (ω : JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB') (l2 : ShdL2Coins GF shdP_K shdP_L2Spec)
    (t : Fin (shdSegNS ⟨27,by decide⟩)) (p : Priv)
    (hp : Tab.priv p ∈ (outDfU cfg vd (extend v) t.val).tabs) (hn : recB (jOutcSel t.val) p = false) :
    let P := atLog (outBp cfg vd) (outBp cfg vd).endpointLogN
    let rhoFull := ZkSD2Rd.segRhos (extend v) ⟨27,by decide⟩ t
    let z := buildClaim P p (claimPoint p (rhoFull.take (slotShape P t.val).1))
      (oneMinusProd (rhoFull.drop (slotShape P t.val).1)) (maskCoef (rhoFull.drop (slotShape P t.val).1) p.extRound) Fp2.zero
    outAsgL1 hOut dBase l2 vd y ω (extend v) p.cm z =
      (endpointReadersTotal hL R hR hW hIn hOut cfg hdom hsh dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) v vd hV
        ((nativeEndpointsTotal hL R hR hW hIn hOut hV cfg hdom hsh dBase rJ tJ rB tB v vd).view y ω.1)).2 p.cm z.parts := by
  have h := OutEpReads_native hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hV y ω l2 t.val t.isLt p hp hn
  simpa only [output_rhos_seg] using h

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- Actual admitted output witness transport at every native coin and
head value, exercising the source normalization used in OutEpReads. -/
noncomputable def sourceTransportNV : Prop := ∀ (rnd : OutcRand) (g a : Fp2),
  outcCsL admRunS (outcWitness_of_adm admRunS admRunS_outValid
    (SolB1DAHData.admissibleInput SolB1DAHData.fixtureInput).val
    (SolB1DAHData.admissibleInput SolB1DAHData.fixtureInput).property) rnd g a =
  outcCsL admRunS (outWit admRunS_outValid 0 SolB1DAHData.fixtureInput) rnd g a

theorem source_transport_nv : sourceTransportNV := by
  intro rnd g a
  exact out_source_adm_congr admRunS admRunS rfl admRunS_outValid admRunS_outValid 0 0 rfl
    SolB1DAHData.fixtureInput SolB1DAHData.fixtureInput rfl rnd g g a a rfl rfl

/-- A selected boundary table cannot be supplied to the off-lane law:
the actual route records it and does not push an endpoint claim. -/
theorem selected_endpoint_refuses : recB (jIncSel 1) IoClaimsJ.toyOut = true ∧
    IoClaimsJ.toyOut ∉ pushedPrivs (jIncSel 1) .out [.priv IoClaimsJ.toyOut] := by
  refine ⟨rfl,?_⟩
  change IoClaimsJ.toyOut ∉ ([] : List Priv)
  simp

/-- Component fixture: admitted native input/output/token readers for all
coins and actual witness transport. Selected-boundary misuse is rejected.
The final production witness still needs its honest-sample instance. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP admRunS admTokS = some 0 ∧
    tokenEpHdrOk [SolB1DTokenOpen.fixtureTokenClaim] 1 256 = true
  honestAccepts _ := sourceTransportNV ∧ SolB1DEndReaders.inputReaderNV ∧ SolB1DEndReaders.outputReaderNV ∧
    SolB1DEndReaders.tokenReaderNV ∧ recB (jIncSel 1) IoClaimsJ.toyOut = true ∧
      IoClaimsJ.toyOut ∉ pushedPrivs (jIncSel 1) .out [.priv IoClaimsJ.toyOut]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨admTokS_admissible,SolB1DTokenWeights.fixture_header⟩,source_transport_nv,
    SolB1DEndReaders.input_reader_nv,SolB1DEndReaders.output_reader_nv,SolB1DEndReaders.token_reader_nv,
    selected_endpoint_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEpReads
