/-
Item 5 of the J8 lane record, joint part (FINDING 11 ruling (a)), invariant piece: **the `StateReady` twin carrying
census truth**. `RunReadyInv.StateReady` carries `CensusInv` (geometry and encodings only); its twin `StateReadyT` also
carries `CensusTrueAt` (every census record is true of the filled joint source), and every returning step of any
`InstalledProducer.makePlan` (generic in the algorithms, so it serves the leaf-rule twins too) preserves it: the IN-C,
block and OUT-C stages' census is their slot loop's, whose pushes are true (`JointLoopTrueJ.loop_trueJ`).

* `CensusTrueAt`; `inc_local_true`, `block_local_true`, `outc_local_true`: each stage's local endpoint returns a true
  census from a true one;
* **`makePlan_step_censusTrue`**: a returning step keeps the census true;
* `StateReadyT`; **`makePlan_step_preserves_stateReadyT`**: the twin is preserved to `c.next`;
* `startOf_stateReadyT`, **`stateReadyT_reachable`**: at the installed plan, every reachable state (from a keyed entry
  transcript, at a sample with well-formed joint coins) has the twin, so **`censusTrue_reachable`**: its census is
  true (`JointLoopTrueJ.CensusTrueJ`), the hypothesis the restated joint field `JointLoopTrueJ.JointClaimsJ` needs.

Premises: the filled words' canonicity (`JointCoinsOk`, a sampler fact) and a keyed entry transcript (public).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty census is true of any source; failure control: a census whose
record claims value `1` with zero coefficient and mask is not true of the zero source.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.JointLoopTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledRefusalBound
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.CensusReadyJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (selected)
open JRunInterface (Cursor Frame)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (shdP_U shdP_hU)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady RunReady makePlan_step_preserves_stateReady
  step_preserves_runReady startOf_runReady)
open ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ (RecTrueJ fillX)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (loop_trueJ CensusTrueJ)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk filled_canon)
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound (TraceReachable)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftLocal_ok ownedIncSlots_ok ownedOutcSlots_ok writeJOutFrame_state
  from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
open private outc_ok_inv from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

/-- **Census truth** of a census on a prepared source and filler. -/
def CensusTrueAt (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (c : Census) : Prop :=
  ∀ x ∈ c, RecTrueJ shdP_U (fillX prep fill) x

/-! ## 1. The stages' local endpoints -/

section Local

variable (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (hFC : ∀ w ∈ prep.filled fill, w.v < P64)

include hFC in
theorem inc_local_true {Source : Type} (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (tok : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (st : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterTok : Tr)
    (hPrep : st.owner.sourceSeal.prepared = prep) (hAg0 : st.owner.pairs.agrees prep)
    (hT0 : CensusTrueAt prep fill st.joint.census)
    (hLocal : OwnedEndpoints.inc H V roots openings D epRoot tok st = .ok (seg, pairs, claims, afterTok)) :
    CensusTrueAt prep fill claims := by
  unfold OwnedEndpoints.inc at hLocal
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hLocal
  obtain ⟨⟨slots, r1⟩, hOwned, native, -, r2, hRead, opd, -, -, -, close, -, tokTr, -, hOutChk⟩ := hLocal
  by_cases hout : (!r2.acc.claims.out.isEmpty) = true
  · rw [ite_eq_left hout] at hOutChk; cases hOutChk
  · rw [ite_eq_right hout] at hOutChk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOutChk
    obtain ⟨-, -, hCsEq, -⟩ := hOutChk
    have hOwned' := ownedIncSlots_ok H V roots D st.owner.sourceSeal.prepared st.owner.pairs
      st.joint.census st.transcript slots r1 (liftLocal_ok hOwned)
    rw [hPrep] at hOwned'
    let hd := jIncSlotHead H V roots st.transcript
    obtain ⟨-, hT1, -⟩ := loop_trueJ H (V.bp (incCtx V.pub hd.draws)) (incElog V.pub V.geo.bLogN) jIncSel
      (D hd.draws) prep .inC Fp2.zero Fp2.zero Fp2.zero fill hFC V.lay.ns 0
      (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hOwned' hAg0 hT0
    obtain ⟨-, -, hCr2, -⟩ := OwnedEndpoints.readSlots_custody r1 r2 native hRead
    rw [← hCsEq, hCr2]
    exact hT1

include hFC in
theorem block_local_true {Source SrcC FP : Type} (H : HIn → Dig)
    (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (st : WireRun.RunState Source) (fr : ZK60.J.Blk.JFrame) (ps : LivePairs) (cs : Census)
    (ending : Tr) (hPrep : st.owner.sourceSeal.prepared = prep) (hAg0 : st.owner.pairs.agrees prep)
    (hT0 : CensusTrueAt prep fill st.joint.census)
    (hLocal : OwnedBlock.prove H J roots openers data k st = .ok (fr, ps, cs, ending)) :
    CensusTrueAt prep fill cs := by
  unfold OwnedBlock.prove at hLocal
  dsimp only at hLocal
  split at hLocal
  · cases hLocal
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hLocal
    obtain ⟨_, _, hTok⟩ := hLocal
    split at hTok
    · cases hTok
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hTok
      obtain ⟨⟨slots, r1⟩, hOwned, native, -, r2, hRead, hFs⟩ := hTok
      dsimp only at hFs
      split at hFs
      · cases hFs
      · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hFs
        obtain ⟨maskP, _, _, _, afterM, hVM, ⟨src, va, vh⟩, _, tBytes, _, hTow⟩ := hFs
        split at hTow
        · dsimp only [Bind.bind, Except.bind] at hTow
          split at hTow
          · cases hTow
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hTow
            obtain ⟨-, -, hCsEq, -⟩ := hTow
            have hOwned' := liftLocal_ok hOwned
            rw [hPrep] at hOwned'
            let skim : Core := ⟨(roots k).a, (roots k).a, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ,
              ZK60.J.Blk.emptyOZ⟩
            let bga := (ZK60.J.Blk.jBga H (J k) skim st.transcript).1
            let core : Core := ⟨(roots k).a, (roots k).h bga, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ,
              ZK60.J.Blk.emptyOZ⟩
            let st0 : OwnedSchedule.SlotCursor :=
              ⟨[], {}, [], ZK60.J.Blk.jHdr H (J k) core st.transcript, st.owner.pairs, st.joint.census⟩
            obtain ⟨-, hT1, -⟩ := loop_trueJ H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val) (data k)
              prep (.block k.val) bga.1 bga.2.1 bga.2.2 fill hFC (J k).P.geom.slots.length 0 st0 slots r1 hOwned'
              hAg0 hT0
            obtain ⟨-, -, hCr2, -⟩ := OwnedEndpoints.readSlots_custody r1 r2 native.2 hRead
            rw [← hCsEq, hCr2]
            exact hT1
        · cases hTow

include hFC in
theorem outc_local_true {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (st : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census) (afterEp : Tr)
    (hPrep : st.owner.sourceSeal.prepared = prep) (hAg0 : st.owner.pairs.agrees prep)
    (hT0 : CensusTrueAt prep fill st.joint.census)
    (hLocal : OwnedEndpoints.outc H V roots openings D st = .ok (seg, pairs, claims, afterEp)) :
    CensusTrueAt prep fill claims := by
  obtain ⟨slots, r1, native, r1', opened, hOw, -, hRead, -, -, hCen, -, -, hCl, -⟩ :=
    outc_ok_inv H V roots openings D st seg pairs claims afterEp hLocal
  have hOwned' := ownedOutcSlots_ok H V roots D st.owner.sourceSeal.prepared st.owner.pairs
    st.joint.census st.transcript slots r1 hOw
  rw [hPrep] at hOwned'
  let hd := jOutcSlotHead H V roots st.transcript
  let bga := OutcV.bga hd.draws
  obtain ⟨-, hT1, -⟩ := loop_trueJ H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prep .outC bga.1 bga.2.1
    bga.2.2 fill hFC V.lay.ns 0 (OwnedSchedule.slotStart hd st.owner.pairs st.joint.census) slots r1 hOwned'
    hAg0 hT0
  rw [hCl, hCen]
  exact hT1

end Local

/-! ## 2. One step of the producer plan -/

/-- **A returning step of any producer plan keeps the census true.** -/
theorem makePlan_step_censusTrue {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (ω : Ω) (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (hFC : ∀ w ∈ prepared.filled filler, w.v < P64)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState Source) (f : Frame)
    (hr : StateReady prepared filler t0 c st) (hT : CensusTrueAt prepared filler st.joint.census)
    (hstep : (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog).step c ω st =
      .ok (st', f)) :
    CensusTrueAt prepared filler st'.joint.census := by
  cases c with
  | done =>
    simp [WireRun.Plan.step, Except.mapError] at hstep
  | inC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    unfold Bookends.emitJIn at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, hLocal, raw, _, heq⟩ := h1
    obtain ⟨_, -, -, -, hOwn, hJoint⟩ := Bookends.enterJIn_cuts _ _ st opened hEnter
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨hst', _⟩ := heq
    have hT1 := inc_local_true prepared filler hFC H A.input (A.inRoots ω) (A.inOpen ω) (A.inSlot ω) tokenRoot
      (A.tokenOpen ω) opened.state seg pairs claims ending (by rw [hOwn]; exact hr.prepared)
      (by rw [hOwn]; exact hr.pairsAgrees) (by rw [hJoint]; exact hT) hLocal
    rw [← hst']
    exact hT1
  | block k =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    unfold WireRun.emitBlock at h1
    split at h1
    · cases h1
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
      obtain ⟨⟨fr, ps, cs, ending⟩, hLocal, raw, _, hEq⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hst', _⟩ := hEq
      have hT1 := block_local_true prepared filler hFC H A.middle (A.blockRoots ω) (A.blockOpen ω)
        (A.blockSlot ω) k { st with transcript := jStageAbsC H bdig k.val st.transcript } fr ps cs ending
        hr.prepared hr.pairsAgrees hT hLocal
      rw [← hst']
      exact hT1
  | outC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [WireRun.Plan.step, InstalledProducer.makePlan] at h1
    obtain ⟨out, hOut, hEq⟩ := RunInvariants.exMap_ok _ _ _ h1
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hst', _⟩ := hEq
    obtain ⟨seg, pairs, claims, afterEp, hLocal, hWrite⟩ := Bookends.emitJOut_local _ _ _ _ _ _ _ st out hOut
    obtain ⟨_, hFin, _⟩ := Bookends.writeJOutFrame_cuts _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    have hT1 := outc_local_true prepared filler hFC H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω) st seg
      pairs claims afterEp hr.prepared hr.pairsAgrees hT hLocal
    have hOutState := writeJOutFrame_state _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    have hFinCen : out.finished.census = claims := by
      have hfc := (Bookends.finishJoint_trace _ _ _ _ _ _ _ hFin).1
      unfold finishCensusProjection censusFinish at hfc
      split at hfc
      · split at hfc
        · exact (Option.some.inj hfc).symm
        · cases hfc
      · cases hfc
    rw [← hst', hOutState]
    dsimp only
    rw [hFinCen]
    exact hT1

/-! ## 3. The twin invariant -/

/-- **The `StateReady` twin** (FINDING 11 ruling (a)): `StateReady` and census truth. -/
structure StateReadyT {Source : Type} (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (c : Cursor) (st : WireRun.RunState Source) : Prop where
  ready : StateReady prep fill t0 c st
  censusTrue : CensusTrueAt prep fill st.joint.census

/-- **Every returning step of any producer plan preserves the twin to `c.next`.** -/
theorem makePlan_step_preserves_stateReadyT {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (hInMaskKey : ∀ r fs m t t', A.input.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hInPcsKey : ∀ cm r cl o t t', A.input.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (hInEpKey : ∀ r cl o t t', A.input.epVerify H r cl o t = .ok t' → t'.key = t.key)
    (hInNs : 2 ≤ A.input.lay.ns)
    (hOutMaskKey : ∀ r fs m t t', A.output.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hOutPcsKey : ∀ cm r cl o t t', A.output.pcsVerify H cm r cl o t = .ok t' → t'.key = t.key)
    (hOutNs : 1 ≤ A.output.lay.ns)
    (hBlkMaskKey : ∀ (k : Fin blocks) r fs m t t', (A.middle k).P.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (hBlkSlots : ∀ k : Fin blocks, 23 ≤ (A.middle k).P.geom.slots.length)
    (ω : Ω) (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (hFC : ∀ w ∈ prepared.filled filler, w.v < P64)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState Source) (f : Frame)
    (hr : StateReadyT prepared filler t0 c st)
    (hstep : (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog).step c ω st =
      .ok (st', f)) :
    st'.cursor = c.next ∧ StateReadyT prepared filler t0 c.next st' := by
  obtain ⟨hc, hR⟩ := makePlan_step_preserves_stateReady A H maskTag tags stmtD bdig tokenRoot key nttLog
    hInMaskKey hInPcsKey hInEpKey hInNs hOutMaskKey hOutPcsKey hOutNs hBlkMaskKey hBlkSlots ω prepared filler
    t0 c st st' f hr.ready hstep
  exact ⟨hc, hR, makePlan_step_censusTrue A H maskTag tags stmtD bdig tokenRoot key nttLog ω prepared filler hFC
    t0 c st st' f hr.ready hr.censusTrue hstep⟩

/-! ## 4. At the installed plan: every reachable state -/

/-- The installed plan's twin invariant. -/
abbrev RunReadyT (_P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed) : Prop :=
  StateReadyT s.prepared s.unusedJoint t0 c st

/-- The start state has the twin: its census is empty. -/
theorem startOf_stateReadyT (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (st0 : WireRun.RunState ProverTower.Committed) (hkey : t0.key.isSome = true)
    (h : ReleaseRefusal.startOf P s t0 = some st0) : RunReadyT P s t0 .inC st0 := by
  have hr := startOf_runReady P s t0 st0 hkey h
  refine ⟨hr, fun x hx => ?_⟩
  have hl : st0.joint.census.length = 0 := by
    rw [← hr.censusLen, hr.pairsCount]
    rfl
  rw [List.length_eq_zero_iff] at hl
  rw [hl] at hx
  cases hx

/-- **Every reachable state of the installed plan has the twin.** -/
theorem stateReadyT_reachable (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed) (htr : TraceReachable P s t0 c st) : RunReadyT P s t0 c st := by
  induction htr with
  | start h0 => exact startOf_stateReadyT P s t0 _ hkey h0
  | step _ hc' _ hstep ih =>
    subst hc'
    obtain ⟨-, hR⟩ := step_preserves_runReady P s t0 _ _ _ _ ih.ready hstep
    exact ⟨hR, makePlan_step_censusTrue
      (NativeWiring.algorithms (NativeWiring.shieldConfig P) shdP_U ZK60.ProtocolClassify.shdP_hbij)
      P.H P.stageTag P.towerTags P.statementDigest P.blockDigest P.tokenRoot P.jointKey 21 s s.prepared
      s.unusedJoint (filled_canon s hJC) t0 _ _ _ _ ih.ready ih.censusTrue hstep⟩

/-- **The census at every reachable state is true** (`CensusTrueJ`, the restated joint field's hypothesis). -/
theorem censusTrue_reachable (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed) (htr : TraceReachable P s t0 c st) :
    CensusTrueJ s st.joint.census :=
  (stateReadyT_reachable P s t0 hkey hJC c st htr).censusTrue

/-! ## Non-vacuity -/

/-- Witness: the empty census is true of any source; failure control: a record of value `1` with zero coefficient
and zero mask is not true (over `GF`, `1 ≠ 0`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := (∀ x ∈ ([] : Census), RecTrueJ (0 : GF) (fun _ => 0) x) ∧
    ¬ RecTrueJ (0 : GF) (fun _ => 0) (n, ⟨0, 0, (0, 0), [], (0, 0), (1, 0)⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_⟩
  refine ⟨fun x hx => by simp at hx, ?_⟩
  unfold RecTrueJ
  simp [fromW2, Fp2.toK, ZK60.Hiding.fp2, Fp.toGF]

end ZK60.Lib.SegmentRun.JHonest.CensusReadyJ
