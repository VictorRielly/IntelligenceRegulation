/-
Item 5 of the J8 lane record (FINDING 12 ruling (a), order items 1 and 1b): **the corrected producer's start is total,
and every reachable state of the corrected plan has a true census**, at any leaf rule.

* `commitRowsWithR_totalJ`, `commitJointSourceR_totalJ`: the leaf-rule source commitment exists for every row set
  passing the producer's public layout checks (the twins of `ProverCommit.commitRowsWith_total` and
  `EndpointWireReadbackI.commitJointSource_total`; the leaf rule enters only the column leaves);
* **`startOfRC_total`**: from `JointCoinsOk s` (a sampler fact) the corrected start exists, with the fresh state's
  fields (the twin of `CommitTotal.startOf_total`);
* `blockRC_local_true`: the corrected block prover returns a true census from a true one (its census is its slot
  loop's, as in `CensusReadyJ.block_local_true`);
* **`makePlanRC_step_censusTrue`** (generic in the algorithms and in the refusal predicate),
  **`shieldPlanRC_step_preservesT`** (the twin invariant is a step invariant of `shieldPlanRC lr P`);
* **`stateReadyT_reachableRC`**, **`censusTrue_reachableRC`**: every state reachable along `shieldPlanRC lr P`
  (`RefusalFrameRJ.TraceReachableRC`, keyed entry transcript, `JointCoinsOk s`) has the `StateReady` twin with census
  truth, so its census is true (`JointLoopTrueJ.CensusTrueJ`).

Premises: `JointCoinsOk s` (sampler; it holds at S's sample with no premise, `SampleSJ.dSampleS_jointCoins`) and a
keyed entry transcript (public).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C pair count the start's `StateReadyT` fixes is `0` (so its
census is empty, hence true); failure control: it is not block `0`'s count.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.StepReadyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyJ
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadbackI

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.CensusReadyRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (selected)
open JRunInterface (Cursor Frame)
open ZK60.B6b.TowerExec (Role Shp)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOkWith physicalRows encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady expectedPairs)
open ZK60.Lib.SegmentRun.JHonest.CensusReadyJ (CensusTrueAt StateReadyT inc_local_true outc_local_true)
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (loop_trueJ CensusTrueJ)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk filled_canon jointSourceRowsOk)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsWithR commitRowsR commitSourceR commitJointSourceR jointCommitR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitJInR emitBlockR emitJOutR algorithmsR shieldConfigR makePlanR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC makePlanRC shieldPlanRC shieldBad)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (StepInv startOfRC TraceReachableRC)
open ZK60.Lib.SegmentRun.JHonest.StepReadyRJ (emitJOutR_local writeJOutFrameR_cuts writeJOutFrameR_state
  shieldPlanRC_step_preserves startOfRC_stateReady)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftLocal_ok from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
open private vget wantMask treeLevels physical_ok last_level from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

variable (lr : LeafRule)

/-! ## 1. The leaf-rule source commitment is total -/

/-- **The leaf-rule row commitment exists** for every row set passing the public layout checks (the twin of
`ProverCommit.commitRowsWith_total`). -/
theorem commitRowsWithR_totalJ (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (ok : sourceRowsOkWith s uWords src = true)
    (huw : s.role ∈ [Role.h, .joint, .w2, .w3] → uWords ≤ s.width) :
    ∃ o, commitRowsWithR lr H tags s uWords src salts = some o ∧ o.shape = s ∧ o.salts = salts := by
  have hmask : wantMask s = true → uWords ≤ s.width := by
    intro h
    apply huw
    cases hs : s.role <;> simp_all [wantMask]
  have hspec := ok
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, hd, hp, hu⟩, _⟩, _⟩, _⟩ := hspec
  have phys := physical_ok s uWords src hd hp (fun h => by simpa [h] using hu) hmask
  have mg : (!wantMask s || decide (uWords ≤ s.width)) = true := by
    cases hm : wantMask s <;> simp_all
  let physRows := physicalRows s uWords src
  let enc := physRows.map (fun r => encodeCoeffRow s r.1 r.2)
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    colLeafR lr H tag (enc.map (fun row => vget row i)) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  obtain ⟨top, ht, hs⟩ := last_level node (salts 0) s.codeLog nodes (by simp [nodes, Shp.domain])
  have hi : 0 < top.size := by omega
  have hroot : ((treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?) = some top[0] := by
    rw [ht]; exact Array.getElem?_eq_getElem hi
  refine ⟨⟨s, top[0], enc, salts, treeLevels node (salts 0) s.codeLog nodes⟩, ?_, rfl, rfl⟩
  unfold commitRowsWithR
  simp only [ok, mg, phys.1, phys.2, true_and, guard_true, pure_bind]
  change (do
    let root ← (treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?
    pure (OracleData.mk s root enc salts (treeLevels node (salts 0) s.codeLog nodes))) = _
  rw [hroot]; rfl

/-- **The leaf-rule joint source commitment exists** at the installed joint geometry (the twin of
`EndpointWireReadbackI.commitJointSource_total`). -/
theorem commitJointSourceR_totalJ (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (pads : List Fp) (u : List Fp2) (salts : ℕ → Dig) (words : List Fp)
    (ok : sourceRowsOkWith OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.src.maskWords
      ⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ = true) :
    ∃ c, commitJointSourceR lr H tags (InstalledProducer.attachmentCfg key nttLog) pads u salts words = some c ∧
      c.oracle.shape = OutWire.shield3bOutJointGeo.src ∧ c.oracle.salts = salts := by
  obtain ⟨o, ho, hs, hsalt⟩ := commitRowsWithR_totalJ lr H tags _ _ _ salts ok
    EndpointWireReadback.shield3bOutJointGeo_huw.1
  refine ⟨⟨⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩, o⟩, ?_, hs, hsalt⟩
  unfold commitJointSourceR commitSourceR commitRowsR
  rw [show (InstalledProducer.attachmentCfg key nttLog).geo.src = OutWire.shield3bOutJointGeo.src from rfl, ho]
  rfl

/-- **The corrected start is total** at a sample with good joint coins (the twin of `CommitTotal.startOf_total`). -/
theorem startOfRC_total (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t : Tr)
    (hok : JointCoinsOk s) :
    ∃ st0, startOfRC lr P s t = some st0
      ∧ st0.cursor = .inC ∧ st0.root = none ∧ st0.binding = t.state ∧ st0.transcript = t
      ∧ st0.joint = ⟨0, []⟩ ∧ st0.owner.pairs.agrees s.prepared
      ∧ st0.owner.pairs.next = 0 ∧ st0.owner.sourceSeal.root = st0.owner.sourceSeal.source.oracle.root
      ∧ st0.owner.sourceSeal.source.oracle.shape = OutWire.shield3bOutJointGeo.src := by
  obtain ⟨c, hc, hshp, _⟩ := commitJointSourceR_totalJ lr P.H P.towerTags P.jointKey 21
    s.joint.sourcePads s.joint.sourceU s.joint.sourceSalt (s.prepared.filled s.unusedJoint)
    (jointSourceRowsOk s hok)
  let sSeal : Bookends.SealedJSource ProverTower.Committed := ⟨c, c.oracle.root, s.prepared, s.unusedJoint⟩
  refine ⟨Bookends.freshJState t.state t sSeal, ?_, rfl, rfl, rfl, rfl, rfl,
    s.prepared.start_agrees, rfl, rfl, hshp⟩
  unfold startOfRC InstalledProducer.start InstalledProducer.startWithCommit Bookends.sealJSource
  have hcomm : (algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U
      ZK60.ProtocolClassify.shdP_hbij).commit s (s.prepared.filled s.unusedJoint) = some c := hc
  simp only [hcomm, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rfl

/-! ## 2. Census truth along the corrected plan -/

section Local

variable (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (hFC : ∀ w ∈ prep.filled fill, w.v < P64)

include hFC in
/-- The corrected block prover returns a true census from a true one. -/
theorem blockRC_local_true {Source SrcC FP : Type} (H : HIn → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (J : Fin blocks → ZK60.J.Blk.JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (st : WireRun.RunState Source) (fr : ZK60.J.Blk.JFrame) (ps : LivePairs) (cs : Census)
    (ending : Tr) (hPrep : st.owner.sourceSeal.prepared = prep) (hAg0 : st.owner.pairs.agrees prep)
    (hT0 : CensusTrueAt prep fill st.joint.census)
    (hLocal : ownedBlockProveRC lr H bad J roots openers data k st = .ok (fr, ps, cs, ending)) :
    CensusTrueAt prep fill cs := by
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
              obtain ⟨-, hT1, -⟩ := loop_trueJ H (J k).P (fun _ => (J k).P.endpointLogN) (selected k.val)
                (data k) prep (.block k.val) bga.1 bga.2.1 bga.2.2 fill hFC (J k).P.geom.slots.length 0 st0 slots
                r1 hOwned' hAg0 hT0
              obtain ⟨-, -, hCr2, -⟩ := OwnedEndpoints.readSlots_custody r1 r2 native.2 hRead
              rw [← hCsEq, hCr2]
              exact hT1
          · cases hTow

end Local

/-- **A returning step of the corrected plan keeps the census true** (the twin of
`CensusReadyJ.makePlan_step_censusTrue`). -/
theorem makePlanRC_step_censusTrue {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (ω : Ω) (prepared : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (hFC : ∀ w ∈ prepared.filled filler, w.v < P64)
    (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState Source) (f : Frame)
    (hr : StateReady prepared filler t0 c st) (hT : CensusTrueAt prepared filler st.joint.census)
    (hstep : planStepR lr (makePlanRC lr A H maskTag tags stmtD bdig tokenRoot key nttLog bad) c ω st =
      .ok (st', f)) :
    CensusTrueAt prepared filler st'.joint.census := by
  cases c with
  | done =>
    simp [planStepR, Except.mapError] at hstep
  | inC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [makePlanRC, makePlanR] at h1
    unfold emitJInR at h1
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
    dsimp only [makePlanRC] at h1
    unfold emitBlockR at h1
    split at h1
    · cases h1
    · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
      obtain ⟨⟨fr, ps, cs, ending⟩, hLocal, raw, _, hEq⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
      obtain ⟨hst', _⟩ := hEq
      have hT1 := blockRC_local_true lr prepared filler hFC H bad A.middle (A.blockRoots ω) (A.blockOpen ω)
        (A.blockSlot ω) k { st with transcript := jStageAbsC H bdig k.val st.transcript } fr ps cs ending
        hr.prepared hr.pairsAgrees hT hLocal
      rw [← hst']
      exact hT1
  | outC =>
    have h1 := RunInvariants.mapError_ok _ _ _ hstep
    dsimp only [makePlanRC, makePlanR] at h1
    obtain ⟨out, hOut, hEq⟩ := RunInvariants.exMap_ok _ _ _ h1
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hst', _⟩ := hEq
    obtain ⟨seg, pairs, claims, afterEp, hLocal, hWrite⟩ := emitJOutR_local lr _ _ _ _ _ _ _ st out hOut
    obtain ⟨_, hFin, _⟩ := writeJOutFrameR_cuts lr _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
    have hT1 := outc_local_true prepared filler hFC H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω) st seg
      pairs claims afterEp hr.prepared hr.pairsAgrees hT hLocal
    have hOutState := writeJOutFrameR_state lr _ _ _ _ _ _ st seg pairs claims afterEp out hWrite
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

/-- **Every returning step of the corrected deployed plan preserves the `StateReady` twin** (`StateReadyT`: the
boundary invariant and census truth) to `c.next`. -/
theorem shieldPlanRC_step_preservesT (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (hJC : JointCoinsOk s) (t0 : Tr) (c : Cursor) (st st' : WireRun.RunState ProverTower.Committed) (f : Frame)
    (hr : StateReadyT s.prepared s.unusedJoint t0 c st)
    (hstep : planStepR lr (shieldPlanRC lr P) c s st = .ok (st', f)) :
    st'.cursor = c.next ∧ StateReadyT s.prepared s.unusedJoint t0 c.next st' := by
  obtain ⟨hc, hR⟩ := shieldPlanRC_step_preserves lr P s t0 c st st' f hr.ready hstep
  exact ⟨hc, hR, makePlanRC_step_censusTrue lr
    (algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij)
    P.H P.stageTag P.towerTags P.statementDigest P.blockDigest P.tokenRoot P.jointKey 21 (shieldBad P) s
    s.prepared s.unusedJoint (filled_canon s hJC) t0 c st st' f hr.ready hr.censusTrue hstep⟩

/-! ## 3. Every reachable state of the corrected deployed plan -/

/-- **Every state reachable along the corrected deployed plan has the `StateReady` twin with census truth.** -/
theorem stateReadyT_reachableRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed) (htr : TraceReachableRC lr P s t0 c st) :
    StateReadyT s.prepared s.unusedJoint t0 c st := by
  induction htr with
  | start h0 =>
    rename_i st0
    have hr := startOfRC_stateReady lr P s t0 st0 hkey h0
    refine ⟨hr, fun x hx => ?_⟩
    have hl : st0.joint.census.length = 0 := by
      rw [← hr.censusLen, hr.pairsCount]
      rfl
    rw [List.length_eq_zero_iff] at hl
    rw [hl] at hx
    cases hx
  | step _ hc' _ hstep ih =>
    subst hc'
    exact (shieldPlanRC_step_preservesT lr P s hJC t0 _ _ _ _ ih hstep).2

/-- **The census at every reachable state of the corrected deployed plan is true** (`CensusTrueJ`, the hypothesis of
the restated joint field). -/
theorem censusTrue_reachableRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s) (c : Cursor)
    (st : WireRun.RunState ProverTower.Committed) (htr : TraceReachableRC lr P s t0 c st) :
    CensusTrueJ s st.joint.census :=
  (stateReadyT_reachableRC lr P s t0 hkey hJC c st htr).censusTrue

/-- **The corrected start meets the twin invariant**: from `JointCoinsOk s` and a keyed entry transcript, the start
exists and its IN-C state has `StateReadyT`. -/
theorem startOfRC_readyT (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    (hkey : t0.key.isSome = true) (hJC : JointCoinsOk s) :
    ∃ st0, startOfRC lr P s t0 = some st0 ∧ StateReadyT s.prepared s.unusedJoint t0 .inC st0 := by
  obtain ⟨st0, h0, -⟩ := startOfRC_total lr P s t0 hJC
  exact ⟨st0, h0, stateReadyT_reachableRC lr P s t0 hkey hJC .inC st0 (TraceReachableRC.start h0)⟩

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the IN-C pair count `StateReadyT` fixes at the start (`expectedPairs .inC = 0`); failure
control: it differs from block `0`'s (`1`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = expectedPairs .inC
  honestAccepts n := n = 0 ∧ n ≠ expectedPairs (.block ⟨0, by decide⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.CensusReadyRJ
