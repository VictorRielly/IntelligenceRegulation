/-
Item 5 of the J8 lane record (FINDING 12 ruling (a), order item 1): **the boundary invariant of the corrected producer
at any leaf rule**. `RunReadyInv.StateReady` is preserved by every returning step of the corrected plan
`LeafRuleRunC.makePlanRC lr A … bad` (generic in the algorithms `A` and in the block refusal predicate `bad`), so it is
a `RefusalFrameRJ.StepInv` of `LeafRuleRunC.shieldPlanRC lr P` with `Inv := StateReady s.prepared s.unusedJoint t0`.

The twins of `RunReadyInv`'s private step lemmas and of `Bookends`' OUT-C cuts:
* **`blockRC_local_props`**: the corrected block prover (`ownedBlockProveRC lr H bad`, with the zero-denominator
  refusal branch) returns agreeing pairs, the slot-count advance, an invariant census and a same-key transcript
  (the tower step's key through `KeyRJ.towerStepR_key`);
* `writeJOutFrameR_cuts`, `writeJOutFrameR_state`, `emitJOutR_local` (at `packOutR lr`);
* **`makePlanRC_step_preserves_stateReady`**; the IN-C and OUT-C local facts reuse `RunReadyInv`'s
  (`inc_local_props`, `outc_local_props`: the IN-C and OUT-C local endpoints are leaf-independent);
* the leaf-rule parameter facts `shdP_incVR_nsJ`, `shdP_outcVR_nsJ`, `jPkR_maskJ`, `jPkR_slotsJ` and the key inputs at
  `shieldConfigR lr P`;
* **`stepInv_stateReadyRC`** (the `StepInv` instance) and **`startOfRC_stateReady`** (a start with a keyed entry
  transcript meets the invariant at IN-C).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the pair counts the invariant tracks at the 28 cursors (`expectedPairs`)
start at `0`, advance by `1` at IN-C, `2` at a block and `1` at OUT-C, and end at `54` sites; failure control: the
count at block `0` is not `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.KeyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.RefusalFrameRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.StepReadyRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (selected)
open JRunInterface (Cursor Frame State)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady expectedPairs expectedPairs_inC_next
  expectedPairs_block_next expectedPairs_outC_next scheduledSlotTakes_jIncSel scheduledSlotTakes_jOutcSel
  scheduledSlotTakes_selected proveLoop_censusInv)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR shdP_incVR shdP_outcVR jPkR shdU1_Pk0R
  towerStepR jointVerifyXR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitJInR emitBlockR emitJOutR writeJOutFrameR algorithmsR
  shieldConfigR attachVerifiedR makePlanR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC makePlanRC shieldPlanRC planRC shieldBad)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (StepInv startOfRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftLocal_ok jBlockSlots_key inc_local_props outc_local_props
  from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv

variable (lr : LeafRule)

/-! ## 1. The corrected block prover's local facts -/

/-- **The corrected block prover's local facts** (the twin of `RunReadyInv.block_local_props` for
`ownedBlockProveRC lr H bad`: the refusal branch returns nothing, the tower step is the leaf rule's). -/
theorem blockRC_local_props {Source SrcC FP : Type} (H : HIn → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks)
    (hMaskKey : ∀ r fs m t t', (J k).P.maskVerify H r fs m t = .ok t' → t'.key = t.key)
    (st : WireRun.RunState Source) (fr : ZK60.J.Blk.JFrame) (ps : LivePairs) (cs : Census) (ending : Tr)
    (hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared)
    (hLen0 : st.owner.pairs.next = st.joint.census.length) (hInv0 : CensusInv st.joint.census)
    (hLocal : ownedBlockProveRC lr H bad J roots openers data k st = .ok (fr, ps, cs, ending)) :
    ps.agrees st.owner.sourceSeal.prepared ∧
    ps.next = cs.length ∧
    ps.next = st.owner.pairs.next + OwnedSchedule.scheduledSlotTakes (selected k.val) (J k).P.geom.slots.length 0 ∧
    CensusInv cs ∧
    ending.key = st.transcript.key := by
  unfold ownedBlockProveRC at hLocal
  dsimp only at hLocal
  split at hLocal
  · cases hLocal
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hLocal
    obtain ⟨_, _, hTok⟩ := hLocal
    split at hTok
    · cases hTok
    · split at hTok
      · cases hTok
      · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hTok
        obtain ⟨⟨slots, r1⟩, hOwned, native, hNative, r2, hRead, hFs⟩ := hTok
        dsimp only at hFs
        split at hFs
        · cases hFs
        · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hFs
          obtain ⟨maskP, _, _, _, afterM, hVM, ⟨src, va, vh⟩, _, tBytes, _, hTow⟩ := hFs
          split at hTow
          · rename_i endTr ht
            dsimp only [Bind.bind, Except.bind] at hTow
            split at hTow
            · cases hTow
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hTow
              obtain ⟨_, hPsEq, hCsEq, hEndEq⟩ := hTow
              have hOwned' := liftLocal_ok hOwned
              let skim : Core := ⟨(roots k).a, (roots k).a, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ,
                ZK60.J.Blk.emptyOZ⟩
              let bga := (ZK60.J.Blk.jBga H (J k) skim st.transcript).1
              let core : Core := ⟨(roots k).a, (roots k).h bga, (roots k).m, [], ⟨[], [], []⟩, ZK60.J.Blk.emptyOZ,
                ZK60.J.Blk.emptyOZ⟩
              let st0 : OwnedSchedule.SlotCursor :=
                ⟨[], {}, [], ZK60.J.Blk.jHdr H (J k) core st.transcript, st.owner.pairs, st.joint.census⟩
              obtain ⟨_, hAg1, hLen1, hCnt1⟩ :=
                OwnedSchedule.proveLoop_pairCounts H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val)
                  (data k) st.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
                  (J k).P.geom.slots.length 0 st0 slots r1 hAg0 hLen0 hOwned'
              have hCInv1 := proveLoop_censusInv H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val)
                (data k) st.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
                (J k).P.geom.slots.length 0 st0 slots r1 hInv0 hOwned'
              obtain ⟨_, hPr2, hCr2, hTr2⟩ := OwnedEndpoints.readSlots_custody r1 r2 native.2 hRead
              have hKeyNat : native.2.2.2.2.key = st.transcript.key :=
                jBlockSlots_key H (J k) k.val _ _ native hNative
              have hKeyM : afterM.key = r2.tr.key := hMaskKey _ _ maskP r2.tr afterM hVM
              have hKeyT : endTr.key = afterM.key :=
                KeyRJ.towerStepR_key lr H (J k) _ _ _ _ tBytes afterM endTr ht
              refine ⟨by rw [← hPsEq, hPr2]; exact hAg1,
                by rw [← hPsEq, ← hCsEq, hPr2, hCr2]; exact hLen1,
                by rw [← hPsEq, hPr2]; exact hCnt1,
                by rw [← hCsEq, hCr2]; exact hCInv1,
                by rw [← hEndEq]; exact hKeyT.trans (hKeyM.trans (by rw [hTr2]; exact hKeyNat))⟩
          · cases hTow

/-! ## 2. The OUT-C writer at the leaf rule -/

/-- Twin of `Bookends.writeJOutFrame_cuts` at `writeJOutFrameR lr`. -/
theorem writeJOutFrameR_cuts {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : State (Bookends.Owner Source)) (seg : StageSeg) (pairs : LivePairs) (claims : Census)
    (afterEndpoint : Tr) (out : Bookends.FinalOut Source Wide)
    (h : writeJOutFrameR lr H tag g J evalClaims attach before seg pairs claims afterEndpoint = .ok out) :
    InWire.validateStageWireShape g seg = .ok () ∧
    Bookends.finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims afterEndpoint =
      some out.finished ∧
    OutWire.encodeInstalledJOut g J (packOutR lr H tag g) seg out.finished.proof
      before.binding (posTag H before.transcript) (posTag H out.finished.afterTower) = .ok out.frame ∧
    out.state.owner.sourceSeal = before.owner.sourceSeal ∧ out.state.root = before.root ∧
    out.state.transcript = out.finished.afterTower ∧ out.state.binding = before.binding ∧
    out.state.cursor = .done := by
  unfold writeJOutFrameR at h
  split at h
  · cases h
  · cases hs : InWire.validateStageWireShape g seg with
    | error e => simp [hs, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      cases hf : Bookends.finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims
          afterEndpoint with
      | none => simp [hs, hf, Bind.bind, Except.bind] at h
      | some fin =>
        cases he : OutWire.encodeInstalledJOut g J (packOutR lr H tag g) seg fin.proof
            before.binding (posTag H before.transcript) (posTag H fin.afterTower) with
        | error e => simp [hs, hf, he, Bind.bind, Except.bind] at h
        | ok frame =>
          simp only [hs, hf, he, Bind.bind, Except.bind, Except.ok.injEq] at h
          rw [← h]
          exact ⟨rfl, rfl, he, rfl, rfl, rfl, rfl, rfl⟩

/-- Twin of `RunReadyInv.writeJOutFrame_state` at `writeJOutFrameR lr`. -/
theorem writeJOutFrameR_state {Source Wide : Type}
    (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : ZK60.B6b.TowerExec.JointGeo)
    (evalClaims : Census → Option Wide) (attach : Source → Wide → Tr → Option (List UInt8 × Tr))
    (before : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (claims : Census)
    (afterEndpoint : Tr) (out : Bookends.FinalOut Source Wide)
    (h : writeJOutFrameR lr H tag g J evalClaims attach before seg pairs claims afterEndpoint = .ok out) :
    out.state = ⟨.done, out.finished.afterTower, before.binding, before.root,
      ⟨pairs.next, out.finished.census⟩, ⟨before.owner.sourceSeal, pairs⟩⟩ := by
  unfold writeJOutFrameR at h
  split at h
  · cases h
  · cases hs : InWire.validateStageWireShape g seg with
    | error e => simp [hs, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      cases hf : Bookends.finishJoint evalClaims attach before.owner.sourceSeal.source pairs claims
          afterEndpoint with
      | none => simp [hs, hf, Bind.bind, Except.bind] at h
      | some fin =>
        cases he : OutWire.encodeInstalledJOut g J (packOutR lr H tag g) seg fin.proof
            before.binding (posTag H before.transcript) (posTag H fin.afterTower) with
        | error e => simp [hs, hf, he, Bind.bind, Except.bind] at h
        | ok frame =>
          simp only [hs, hf, he, Bind.bind, Except.bind, Except.ok.injEq] at h
          rw [← h]
          rfl

/-- Twin of `Bookends.emitJOut_local` at `emitJOutR lr`. -/
theorem emitJOutR_local {Source Wide : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (J : ZK60.B6b.TowerExec.JointGeo) (evalClaims : Census → Option Wide)
    (attach : Source → Wide → Tr → Option (List UInt8 × Tr)) (prove : Bookends.LocalEndpoint Source)
    (before : State (Bookends.Owner Source)) (out : Bookends.FinalOut Source Wide)
    (h : emitJOutR lr H tag g J evalClaims attach prove before = .ok out) :
    ∃ seg pairs claims ending, prove before = .ok (seg, pairs, claims, ending) ∧
      writeJOutFrameR lr H tag g J evalClaims attach before seg pairs claims ending = .ok out := by
  unfold emitJOutR at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨seg, pairs, claims, ending⟩, hs, hw⟩ := h
  exact ⟨seg, pairs, claims, ending, hs, hw⟩

/-! ## 3. One step of the corrected plan -/

/-- **Every returning step of the corrected plan preserves `StateReady` to `c.next`** (the twin of
`RunReadyInv.makePlan_step_preserves_stateReady` over `makePlanRC lr`; generic in `A` and in `bad`). -/
theorem makePlanRC_step_preserves_stateReady {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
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
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState Source) (f : Frame)
    (hr : StateReady prepared filler t0 c st)
    (hstep : planStepR lr (makePlanRC lr A H maskTag tags stmtD bdig tokenRoot key nttLog bad) c ω st =
      .ok (st', f)) :
    st'.cursor = c.next ∧ StateReady prepared filler t0 c.next st' := by
  cases c with
  | done =>
    simp [planStepR, Except.mapError] at hstep
  | inC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [makePlanRC, makePlanR] at h1
    unfold emitJInR at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, hLocal, raw, _, heq⟩ := h1
    obtain ⟨_, hRoot, hTrEnter, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts _ _ st opened hEnter
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨hst', _⟩ := heq
    have hPrepOp : opened.state.owner.sourceSeal.prepared = prepared := by
      rw [hOwn]; exact hr.prepared
    have hPairsAg : opened.state.owner.pairs.agrees opened.state.owner.sourceSeal.prepared := by
      rw [hOwn, hr.prepared]; exact hr.pairsAgrees
    have hPairsLen : opened.state.owner.pairs.next = opened.state.joint.census.length := by
      rw [hOwn, hJoint]; exact hr.censusLen
    have hCInv0 : CensusInv opened.state.joint.census := by
      rw [hJoint]; exact hr.censusInv
    obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyLoc⟩ :=
      inc_local_props H A.input (A.inRoots ω) (A.inOpen ω) (A.inSlot ω) tokenRoot (A.tokenOpen ω)
        hInMaskKey hInPcsKey hInEpKey opened.state seg pairs claims ending hPairsAg hPairsLen hCInv0 hLocal
    have hTakes : OwnedSchedule.scheduledSlotTakes jIncSel A.input.lay.ns 0 = 1 :=
      scheduledSlotTakes_jIncSel _ hInNs
    have hKeyEnd : ending.key = t0.key := hKeyLoc.trans (by rw [hTrEnter]; exact hr.keyed)
    have hStEq : st' = ⟨Cursor.inC.next, ending, opened.state.binding, opened.state.root,
        ⟨pairs.next, claims⟩, ⟨opened.state.owner.sourceSeal, pairs⟩⟩ := hst'.symm
    rw [hStEq]
    refine ⟨rfl,
      { cursor := rfl
        binding := hBind.trans hr.binding
        prepared := hPrepOp
        filler := by rw [hOwn]; exact hr.filler
        keyed := hKeyEnd
        keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
        root := by
          change opened.state.root = if Cursor.inC.next = .inC then none else some opened.state.owner.sourceSeal.root
          rw [hRoot, hOwn]
          rfl
        pairsAgrees := by rw [← hPrepOp]; exact hAg1
        pairsCount := by
          rw [hCnt1, hTakes, hOwn, hr.pairsCount]
          exact expectedPairs_inC_next.symm
        jointNext := rfl
        censusLen := hLen1
        censusInv := hCInv1 }⟩
  | block k =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [makePlanRC] at h1
    unfold emitBlockR at h1
    split at h1
    · cases h1
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
      obtain ⟨⟨fr, ps, cs, ending⟩, hLocal, raw, _, hEq⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hst', _⟩ := hEq
      have hPrep : st.owner.sourceSeal.prepared = prepared := hr.prepared
      have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
        rw [hPrep]; exact hr.pairsAgrees
      obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyBlk⟩ :=
        blockRC_local_props lr H bad A.middle (A.blockRoots ω) (A.blockOpen ω) (A.blockSlot ω) k
          (hBlkMaskKey k) { st with transcript := jStageAbsC H bdig k.val st.transcript }
          fr ps cs ending hAg0 hr.censusLen hr.censusInv hLocal
      have hTakes : OwnedSchedule.scheduledSlotTakes (selected k.val) (A.middle k).P.geom.slots.length 0 = 2 :=
        scheduledSlotTakes_selected k.val _ k.isLt (hBlkSlots k)
      have hKeyEnd : ending.key = t0.key := hKeyBlk.trans hr.keyed
      rw [← hst']
      refine ⟨rfl,
        { cursor := rfl
          binding := hr.binding
          prepared := hr.prepared
          filler := hr.filler
          keyed := hKeyEnd
          keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
          root := by
            have hrt : st.root = some st.owner.sourceSeal.root := by simpa using hr.root
            by_cases hk : k.val + 1 < blocks
            · simp only [Cursor.next, hk, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; exact hrt
            · simp only [Cursor.next, hk, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; exact hrt
          pairsAgrees := by rw [← hPrep]; exact hAg1
          pairsCount := by
            rw [hCnt1, hTakes, hr.pairsCount]
            exact (expectedPairs_block_next k).symm
          jointNext := rfl
          censusLen := hLen1
          censusInv := hCInv1 }⟩
  | outC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [makePlanRC, makePlanR] at h1
    obtain ⟨out, hOut, hEq⟩ := RunInvariants.exMap_ok _ _ _ h1
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hst', _⟩ := hEq
    obtain ⟨seg, pairs, claims, afterEp, hLocal, hWrite⟩ := emitJOutR_local lr _ _ _ _ _ _ _ st out hOut
    obtain ⟨_, hFin, _, hSeal, hRoot, hTrOut, hBind, hCur⟩ :=
      writeJOutFrameR_cuts lr _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    obtain ⟨_, _, _, hAtt⟩ := Bookends.finishJoint_trace _ _ _ _ _ _ _ hFin
    have hPrep : st.owner.sourceSeal.prepared = prepared := hr.prepared
    have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
      rw [hPrep]; exact hr.pairsAgrees
    obtain ⟨hAg1, hLen1, hCnt1, hCInv1, hKeyEp⟩ :=
      outc_local_props H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω)
        hOutMaskKey hOutPcsKey st seg pairs claims afterEp hAg0 hr.censusLen hr.censusInv hLocal
    have hTakes : OwnedSchedule.scheduledSlotTakes jOutcSel A.output.lay.ns 0 = 1 :=
      scheduledSlotTakes_jOutcSel _ hOutNs
    have hKeyAtt : out.finished.afterTower.key = afterEp.key := by
      unfold attachVerifiedR at hAtt
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hAtt
      obtain ⟨bytes, _, ended, hJV, he⟩ := hAtt
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      exact KeyRJ.jointVerifyXR_key lr H tags _ afterEp ended _ _ bytes hJV
    have hKeyEnd : out.state.transcript.key = t0.key := by
      rw [hTrOut]
      exact hKeyAtt.trans (hKeyEp.trans hr.keyed)
    have hOutState := writeJOutFrameR_state lr _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    have hFinCen : out.finished.census = claims := by
      have hfc := (Bookends.finishJoint_trace _ _ _ _ _ _ _ hFin).1
      unfold finishCensusProjection censusFinish at hfc
      split at hfc
      · split at hfc
        · exact (Option.some.inj hfc).symm
        · cases hfc
      · cases hfc
    rw [← hst']
    refine ⟨hCur,
      { cursor := hCur
        binding := hBind.trans hr.binding
        prepared := by rw [hSeal]; exact hr.prepared
        filler := by rw [hSeal]; exact hr.filler
        keyed := hKeyEnd
        keySome := by rw [hKeyEnd, ← hr.keyed]; exact hr.keySome
        root := by
          have hrt : st.root = some st.owner.sourceSeal.root := by simpa using hr.root
          rw [hRoot, hSeal]
          simpa [Cursor.next] using hrt
        pairsAgrees := by rw [hOutState]; dsimp only; rw [← hPrep]; exact hAg1
        pairsCount := by
          rw [hOutState]; dsimp only
          rw [hCnt1, hTakes, hr.pairsCount]
          exact expectedPairs_outC_next.symm
        jointNext := by rw [hOutState]
        censusLen := by rw [hOutState, hFinCen]; exact hLen1
        censusInv := by rw [hOutState, hFinCen]; exact hCInv1 }⟩

/-! ## 4. The leaf-rule parameter facts at `shieldConfigR lr P` -/

theorem shdP_incVR_nsJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (embDigest : Dig) (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    (shdP_incVR lr tag Rp embDigest embFold bInRow).lay.ns = 4 := rfl

theorem shdP_outcVR_nsJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (wDigest : Dig) (bOutRow v : ℕ) :
    (shdP_outcVR lr tag Rp wDigest bOutRow v).lay.ns = 8 := rfl

/-- Block `k`'s parameters at rule `lr` check `M` with the rule's mask check. -/
theorem jPkR_maskJ (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut checkOpening Rp k).maskVerify = maskFieldR lr tag 23 := by
  unfold jPkR shdU1_Pk0R
  split
  · split <;> rfl
  · rfl

/-- Block `k`'s parameters at rule `lr` have W16R2's slot schedule. -/
theorem jPkR_slotsJ (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut checkOpening Rp k).geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := by
  unfold jPkR shdU1_Pk0R
  split
  · split <;> rfl
  · rfl

/-- **Every returning step of the corrected deployed plan preserves `StateReady`.** -/
theorem shieldPlanRC_step_preserves (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState ProverTower.Committed) (f : Frame)
    (hr : StateReady s.prepared s.unusedJoint t0 c st)
    (hstep : planStepR lr (shieldPlanRC lr P) c s st = .ok (st', f)) :
    st'.cursor = c.next ∧ StateReady s.prepared s.unusedJoint t0 c.next st' :=
  makePlanRC_step_preserves_stateReady lr
    (algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij)
    P.H P.stageTag P.towerTags P.statementDigest P.blockDigest P.tokenRoot P.jointKey 21 (shieldBad P)
    (fun r fs m t t' h => KeyRJ.maskFieldR_key lr P.H P.stageTag 4 r fs m t t' h)
    (fun cm r cl o t t' h => by
      cases cm <;> exact KeyRJ.pcsAtR_key lr P.H P.stageTag _ _ _ r _ cl o t t' h)
    (fun r cl o t t' h => KeyRJ.pcsAtR_key lr P.H P.stageTag _ _ _ r _ cl o t t' h)
    (by
      change 2 ≤ (shdP_incVR lr P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow).lay.ns
      rw [shdP_incVR_nsJ]; decide)
    (fun r fs m t t' h => KeyRJ.maskFieldR_key lr P.H P.stageTag 8 r fs m t t' h)
    (fun cm r cl o t t' h => by
      cases cm <;> exact KeyRJ.pcsAtR_key lr P.H P.stageTag _ _ _ r _ cl o t t' h)
    (by
      change 1 ≤ (shdP_outcVR lr P.stageTag P.statement P.weightsDigest P.outRow P.verdict).lay.ns
      rw [shdP_outcVR_nsJ]; decide)
    (fun k r fs m t t' h => by
      change (jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).maskVerify P.H r fs m t = .ok t'
        at h
      rw [jPkR_maskJ] at h
      exact KeyRJ.maskFieldR_key lr P.H P.stageTag 23 r fs m t t' h)
    (fun k => by
      change 23 ≤ (jPkR lr P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).geom.slots.length
      rw [jPkR_slotsJ]
      decide)
    s s.prepared s.unusedJoint t0 c st st' f hr hstep

/-! ## 5. The `StepInv` instance and the start -/

/-- **`StateReady` is a boundary invariant of the corrected deployed plan** (`RefusalFrameRJ.StepInv` with
`Inv := StateReady s.prepared s.unusedJoint t0`). -/
theorem stepInv_stateReadyRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr) :
    StepInv lr P s (fun s c st => StateReady s.prepared s.unusedJoint t0 c st) where
  cursor _ _ h := h.cursor
  step c st st' f h hstep := shieldPlanRC_step_preserves lr P s t0 c st st' f h hstep

/-- **A corrected start with a keyed entry transcript meets the invariant at IN-C** (the twin of
`RunReadyInv.startOf_runReady`). -/
theorem startOfRC_stateReady (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st0 : WireRun.RunState ProverTower.Committed)
    (hkey : t0.key.isSome = true) (hst0 : startOfRC lr P s t0 = some st0) :
    StateReady s.prepared s.unusedJoint t0 .inC st0 := by
  unfold startOfRC InstalledProducer.start InstalledProducer.startWithCommit at hst0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst0
  obtain ⟨sealed, hseal, heq⟩ := hst0
  simp only [Option.some.injEq] at heq
  subst st0
  obtain ⟨_, hprep, hfill⟩ := Bookends.sealJSource_reads_filled _ s.prepared s.unusedJoint sealed hseal
  exact
    { cursor := rfl
      binding := rfl
      prepared := hprep
      filler := hfill
      keyed := rfl
      keySome := hkey
      root := rfl
      pairsAgrees := hprep ▸ sealed.prepared.start_agrees
      pairsCount := rfl
      jointNext := rfl
      censusLen := rfl
      censusInv := censusInv_nil }

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the pair counts the invariant tracks, at the start, after IN-C, after block `0` and after
OUT-C (`expectedPairs`: `0`, `1`, `3`, `54`); failure control: the count at block `0` is not `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises l := l = [expectedPairs .inC, expectedPairs Cursor.inC.next,
    expectedPairs (Cursor.block ⟨0, by decide⟩).next, expectedPairs Cursor.outC.next]
  honestAccepts l := l = [0, 1, 3, 54] ∧ expectedPairs (.block ⟨0, by decide⟩) ≠ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.StepReadyRJ
