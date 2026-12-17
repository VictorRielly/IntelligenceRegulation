/-
Original endpoint proof lists and the exact frames encoded by their assemblers.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSourceRun

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndProofs

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg encodeInJPure encodeJOutPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open private input_slots_res output_slots_res from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
open private jIncFixedProgGen_res_eq jOutcFixedProgGen_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- Successful original input assembly fixes the EXACT emitted frame
and its ending tag, including original proof order, opening and token. -/
theorem input_assemble_frame (C : NativeConfig) (before : WireRun.RunState Committed) (tb : Tr)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (opened : OwnedEndpoints.Opened) (tok : Block.OpeningZk) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jIncAssemble C before tb ws et head (some (sps,cur)) (some opened) (some tok) tr).1 = some p) :
    encodeInJPure (InWire.jInStageGeom C.input) ⟨none,opened.core head sps,[tok]⟩
      before.owner.sourceSeal.root before.binding ws et = .ok p.2.1 ∧ p.2.2 = et := by
  unfold jIncAssemble at h
  dsimp only at h
  split_ifs at h
  cases he : encodeInJPure (InWire.jInStageGeom C.input) ⟨none,opened.core head sps,[tok]⟩
      before.owner.sourceSeal.root before.binding ws et with
  | error e => rw [he] at h; cases h
  | ok frame => rw [he] at h; cases Option.some.inj h; exact ⟨rfl,rfl⟩

/-- The original output assembly fixes its SAME emitted frame and tag,
retaining the original joint-tower bytes and every refusal guard. -/
theorem output_assemble_frame (C : NativeConfig) (before : WireRun.RunState Committed)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (opened : OwnedEndpoints.Opened) (tower : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jOutcAssemble C before ws et head (some (sps,cur)) (some opened) tower tr).1 = some p) :
    encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
      ⟨none,opened.core head sps,[]⟩ tower before.binding ws et = .ok p.2.1 ∧ p.2.2 = et := by
  unfold jOutcAssemble at h
  dsimp only at h
  generalize hg : OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk = g at h ⊢
  split_ifs at h
  cases hv : InWire.validateStageWireShape g ⟨none,opened.core head sps,[]⟩ with
  | error e => rw [hv] at h; cases h
  | ok a =>
    cases a
    rw [hv] at h
    dsimp only at h
    cases hc : finishCensusProjection ⟨cur.pairs.next,cur.census⟩ with
    | none => rw [hc] at h; cases h
    | some finC =>
      rw [hc] at h
      dsimp only at h
      cases hw : WideExec.projectWide finC with
      | none => rw [hw] at h; cases h
      | some vals =>
        rw [hw] at h
        dsimp only at h
        cases he : encodeJOutPure g OutWire.shield3bOutJointGeo ⟨none,opened.core head sps,[]⟩ tower before.binding ws et with
        | error e => rw [he] at h; cases h
        | ok frame => rw [he] at h; cases Option.some.inj h; exact ⟨rfl,rfl⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The original input loop starts from the SAME actual returned slot
head used by the original endpoint encoder. -/
theorem input_prefix_original_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : InStageCuts) (hp : InPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    let act := active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub c.am.2.2.1)
    ((ownedSlotsFixedProg L hL (C.input.bp (incCtx C.input.pub c.am.2.2.1))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s c.am.2.2.1)
      before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 act 0
      (OwnedSchedule.slotStart c.slots.2.1 before.owner.pairs before.joint.census)).res H u
      (base + 4 + inputAMLen + treePtLen (.inl .inH) + 3)).1 = some (sps,cur) := by
  intro act
  have hr := input_slots_res hL (.inl .inH) C hStg H u (base + 4 + inputAMLen) cs s before act
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2
  have hh := congrArg (fun r : SlotsResult => r.2.1) (hp.2.2.trans hr)
  have hl := (congrArg (fun r : SlotsResult => r.2.2.1) (hp.2.2.trans hr)).symm.trans hs
  dsimp only at hh hl
  rw [← hh] at hl
  exact hl

/-- OUT's original loop uses the original returned head, gamma/alpha,
pair owner and census, with its exact fixed public start. -/
theorem output_prefix_original_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts) (hp : OutPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    let act := active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) && !outcAlphaBad c.am.2.2.1
    ((ownedSlotsFixedProg L hL C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) before.owner.sourceSeal.prepared .outC
      (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2 8 act 0
      (OwnedSchedule.slotStart c.slots.2.1 before.owner.pairs before.joint.census)).res H u
      (base + outputAMLen + treePtLen (.inl .outH) + 3)).1 = some (sps,cur) := by
  intro act
  have hr := output_slots_res hL (.inl .outH) H u (base + outputAMLen) cs C hStg s before act
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2
  have hh := congrArg (fun r : SlotsResult => r.2.1) (hp.2.trans hr)
  have hl := (congrArg (fun r : SlotsResult => r.2.2.1) (hp.2.trans hr)).symm.trans hs
  dsimp only at hh hl
  rw [← hh] at hl
  exact hl

/-- From the SAME original full input result, retain its encoder success
and ending tag at the actual prefix/opening values. -/
theorem input_stage_frame {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (opened : OwnedEndpoints.Opened) (close : Block.OpeningZk) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p) :
    let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
      c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
    c.slots.2.2.1 = some (sps,cur) → e.mah.1 = some opened → e.token.1 = some close →
    encodeInJPure (InWire.jInStageGeom C.input) ⟨none,opened.core c.slots.2.1 sps,[close]⟩
      before.owner.sourceSeal.root before.binding c.bind.1 e.tag = .ok p.2.1 ∧ p.2.2 = e.tag := by
  intro e hs ho ht
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.token.1 e.token.2).1 = some p at h
  rw [hs,ho,ht] at h
  exact input_assemble_frame C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps cur opened close e.token.2 p h

/-- OUT's SAME original full result retains the exact encoder frame,
original joint bytes and ending tag after all native closing guards. -/
theorem output_stage_frame {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C s active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (opened : OwnedEndpoints.Opened) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jOutcFixedProg L hL cs C s active before ws).res H u base).1 = some p) :
    let e := outEndAt hL cs C s before c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
      c.slots.2.2.1 c.slots.2.2.2 H u (outputEndBase base)
    c.slots.2.2.1 = some (sps,cur) → e.mah.1 = some opened →
    encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
      ⟨none,opened.core c.slots.2.1 sps,[]⟩ e.tower.1 before.binding ws e.tag = .ok p.2.1 ∧ p.2.2 = e.tag := by
  intro e hs ho
  have hv := jOutcFixedProgGen_res_eq hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) (.inl .outH)
    rfl rfl rfl C hStg s active before ws H u base c.am hp.1 c.slots hp.2
  change (jOutcFixedProg L hL cs C s active before ws).res H u base = _ at hv
  rw [hv,out_end_value] at h
  change (jOutcAssemble C before ws e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.tower.1 e.tower.2).1 = some p at h
  rw [hs,ho] at h
  exact output_assemble_frame C before ws e.tag c.slots.2.1 sps cur opened e.tower.1 e.tower.2 p h

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic mkStartState jInBase jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk StagesOk asAdm verdict_asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outChU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Circuit (GF)
open ZK60.B6b (ChainAt)

section Accepted
variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
  (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
  (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
  (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)
  {L : ℕ} (hL : 2 ^ 20 ≤ L) (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (v : Fin jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)

include ha hx0 in
/-- The ACTUAL accepted input frame uses the complete original input
proof list and original opening/token fields, with its exact ending tag.
Source readiness, public head draws and the original loop are DERIVED. -/
theorem accepted_input_proofs (hPins : JConfigPinsS R cfg)
    (cRef : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let u := extend v
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let hd := headAt hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
    let st := mkStartState s hd.header hd.source
    let ei := incEndAt hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
      e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
    ∃ sps : List SlotProof, e.input.slots.2.2.1 = some (sps,ei.cur) ∧
      sps = List.ofFn (SolB1DProofValues.inputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
        (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) (hPins:=hPins) cRef) ∧
      encodeInJPure (InWire.jInStageGeom C.input) ⟨none,e.inOpen.core e.input.slots.2.1 sps,[e.token]⟩
        st.owner.sourceSeal.root st.binding e.input.bind.1 ei.tag = .ok e.stages.input.2.1 ∧
      e.stages.input.2.2 = ei.tag := by
  intro u s C hd st ei
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  obtain ⟨sps,hs⟩ := hE.2.2.2.1
  have hP := hE.2.1
  have hStages := hE.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hStg := B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd)
  have hh := (congrArg (fun a : AMResult => a.2.2.1) hP.2.1).trans
    (ZkSD2Stg.jIncAMHeadProg_res_ch hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) C s e.input.bind.2
      (fun _ => zeroDig) u jInBase)
  have hl := input_prefix_original_loop hL C hStg cs s true st (fun _ => zeroDig) u jInBase e.input hP sps ei.cur hs
  have hsrc := SolB1DSourceRun.start_source_custody s hd.header hd.source
  rw [hh,hsrc.1] at hl
  have hv := SolB1DProofValues.input_loop_proofs hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha hPins
    cRef e.input.slots.2.1 st.owner.pairs st.joint.census (fun _ => zeroDig) _ sps ei.cur hsrc.2 hl
  have hf0 := input_stage_frame hL cs C hStg s hd.token true st (fun _ => zeroDig) u jInBase e.input hP
    sps ei.cur e.inOpen e.token e.stages.input hStages.1
  rw [inputEndBase_global] at hf0
  have hf := hf0 hs hE.2.2.2.2.1 hE.2.2.2.2.2.1
  exact ⟨sps,hs,hv,hf⟩

include ha hx0 in
/-- The ACTUAL accepted output frame uses all original proof words,
opening/joint bytes and ending tag. Its parent source invariant is
DERIVED from the SAME original accepted IN-plus-block execution. -/
theorem accepted_output_proofs (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e) :
    let u := extend v
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    ∃ sps : List SlotProof, e.output.slots.2.2.1 = some (sps,eo.cur) ∧
      sps = List.ofFn (SolB1DProofValues.outputProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)
        (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef) ∧
      encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
        ⟨none,e.outOpen.core e.output.slots.2.1 sps,[]⟩ eo.tower.1 before.binding e.stages.block.2.2 eo.tag = .ok e.stages.output.2.1 ∧
      e.stages.output.2.2 = eo.tag := by
  intro u s C before eo
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  obtain ⟨sps,hs⟩ := hE.2.2.2.2.2.2.1
  have hP := hE.2.2.1
  have hStages := hE.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hStg := B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg vd)
  have hh := (congrArg (fun a : AMResult => a.2.2.1) hP.1).trans
    (ZkSD2Stg.jOutcHeadProg_res_ch hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) C s before
      (fun _ => zeroDig) u jOutBase)
  have hl := output_prefix_original_loop hL C hStg cs s true before (fun _ => zeroDig) u jOutBase e.output hP sps eo.cur hs
  have hparent := SolB1DSourceRun.stages_source_custody hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1
  dsimp only at hparent
  rw [verdict_asAdm y] at hparent
  have hsrc := hparent.2.1
  rw [hh,hsrc.1] at hl
  have hv := SolB1DProofValues.output_loop_proofs hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha
    cRef e.output.slots.2.1 before.owner.pairs before.joint.census (fun _ => zeroDig) _ sps eo.cur hsrc.2 hl
  have hf0 := output_stage_frame hL cs C hStg s true before e.stages.block.2.2 (fun _ => zeroDig) u jOutBase e.output hP
    sps eo.cur e.outOpen e.stages.output hStages.2.2
  rw [outputEndBase_global] at hf0
  have hf := hf0 hs hE.2.2.2.2.2.2.2
  exact ⟨sps,hs,hv,hf⟩

end Accepted

open private fStage fSeg fDig from ZK60Formal.Lib.SegmentRun.JHonest.InWire

/-- The original pure J input encoder at a small complete wire fixture.
Its retained proof has a nonzero scalar and an ordered terminal word. -/
def endpointProofFixture (keepProofs : Bool) : Except String (List UInt8) :=
  let seg := if keepProofs then fSeg else { fSeg with core := { fSeg.core with slots := [] } }
  encodeInJPure fStage seg (fDig 4) (fDig 6) (fDig 8) (fDig 9)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := (endpointProofFixture b).isOk = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨true,rfl,?_⟩
  change (endpointProofFixture true).isOk = true
  decide +kernel

/-- Dropping the slot proof changes the actual original encoder to refusal. -/
theorem nonVacuity_discriminates : (endpointProofFixture false).isOk = false := by
  decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DEndProofs
