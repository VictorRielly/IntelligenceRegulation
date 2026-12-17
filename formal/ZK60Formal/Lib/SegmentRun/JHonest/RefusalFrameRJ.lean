/-
Item 5 of the J8 lane record (FINDING 10 ruling (a)), the frame: **the refusal-cover frame of the corrected producer at
any leaf rule** (`LeafRuleRunC.shieldPlanRC lr P`, the plan of `DeployedV2.jDeployedShieldProtocolS` at `lrV2`).

The twins of `InstalledRefusalBound` / `ReleaseRefusal` / `InstalledCover28Base.shieldReceipt_irrel_ready`, generic in
the leaf rule and in the boundary invariant `Inv` (v1's is `RunReadyInv.RunReady`):
* **`shieldReceiptRC_irrel_ready`** (checklist item 4): the corrected receipt does not read the `LocalReadyR` family,
  so the completeness bound may swap `cfg.localReadyAt` (whose cover the privacy lane's instance leaves trivial) for the
  covering family; no budget comes from `cfg.localReadyAt`;
* `startOfRC`, **`TraceReachableRC`** (`traceReachableRC_unique`): the start and the reachable states of the corrected
  plan;
* `InstalledLocalCoverRC`, **`installedLocalReadyRC`**: a per-cursor refusal cover on `Inv`-ready, reachable states
  turned into the plan's `LocalReadyR` family;
* **`ready_of_startRC`**: from a start meeting `Inv`, the release is `Ready` on every reached edge, given that every
  returning step preserves `Inv` (`StepInv`);
* **`release_refusal_coverRC`**: a refusal of `shieldReceiptRC lr` on a ready start, when every completed honest trace's
  frames pass the leaf-rule verifier (`hAcc`, the honest-acceptance obligation, checklist item 3), fires an event of
  the 28 parts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reachable-state relation is functional at every cursor (a concrete
consequence of `traceReachableRC_unique` on the IN-C start at the empty plan data); failure control: two distinct
starts are not both reachable at IN-C from one start value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledRefusalBound
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ

open ZK60 ZK60.Exec ZK60.J
open JRunInterface (Cursor Frame State)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (LocalReadyR partR driveR planStepR algorithmsR shieldConfigR
  shieldPublicR verifyReceiptR verifiedPublicViewR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC shieldTraceRC shieldReceiptRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private publish from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open private cursor_next_ne_inC cursor_next_inj orderedCursors_chain orderedCursors_ne_done cursorChainBool from
  ZK60Formal.Lib.SegmentRun.JHonest.InstalledRefusalBound

variable (lr : LeafRule)

/-! ## 1. The start, and the receipt's independence of the readiness family -/

/-- **The corrected producer's start** at rule `lr` (the twin of `ReleaseRefusal.startOf`). -/
noncomputable def startOfRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t : Tr) :
    Option (WireRun.RunState ProverTower.Committed) :=
  InstalledProducer.start (algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U
    ZK60.ProtocolClassify.shdP_hbij) s t.state t s.prepared s.unusedJoint

theorem shieldTraceRC_eq {Θ : Type} (P : NativeWiring.ShieldInstance) (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c)
    (s : NativeWiring.NativeSample) (t : Tr) :
    shieldTraceRC lr P L s t = (startOfRC lr P s t).map (driveR lr (shieldPlanRC lr P) L s) := rfl

private theorem runTrace_step_congrR {Ω St Fr Θ₁ Θ₂ : Type} (ω : Ω) :
    ∀ (l₁ : List (TracedSegment Ω St Fr Θ₁)) (l₂ : List (TracedSegment Ω St Fr Θ₂)) (st : St),
      l₁.map TracedSegment.step = l₂.map TracedSegment.step →
      runTrace ω l₁ st = runTrace ω l₂ st := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ st hmap
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons a₁ tl₁ ih =>
    intro l₂ st hmap
    cases l₂ with
    | nil => simp at hmap
    | cons a₂ tl₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hstep, htl⟩
      simp only [runTrace]
      rw [hstep]
      cases a₂.step ω st with
      | error _ => rfl
      | ok p => exact congrArg (Trace.next st p.2) (ih tl₂ p.1 htl)

/-- The corrected drive does not read the readiness family. -/
theorem driveR_irrel_ready {Θ₁ Θ₂ : Type} (P : NativeWiring.ShieldInstance)
    (L₁ : ∀ c, LocalReadyR lr Θ₁ (shieldPlanRC lr P) c) (L₂ : ∀ c, LocalReadyR lr Θ₂ (shieldPlanRC lr P) c)
    (s : NativeWiring.NativeSample) (st0 : WireRun.RunState ProverTower.Committed) :
    driveR lr (shieldPlanRC lr P) L₁ s st0 = driveR lr (shieldPlanRC lr P) L₂ s st0 := by
  unfold driveR
  refine runTrace_step_congrR s _ _ st0 ?_
  unfold ScheduledTrace.scheduledParts
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro c _
  rfl

/-- **`shieldReceiptRC lr` is independent of the `LocalReadyR` family** (the twin of
`InstalledCover28Base.shieldReceipt_irrel_ready`). -/
theorem shieldReceiptRC_irrel_ready {PB Θ₁ Θ₂ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L₁ : ∀ c, LocalReadyR lr Θ₁ (shieldPlanRC lr P) c) (L₂ : ∀ c, LocalReadyR lr Θ₂ (shieldPlanRC lr P) c)
    (s : NativeWiring.NativeSample) :
    shieldReceiptRC lr P R L₁ s = shieldReceiptRC lr P R L₂ s := by
  have htr : ∀ t, shieldTraceRC lr P L₁ s t = shieldTraceRC lr P L₂ s t := by
    intro t
    rw [shieldTraceRC_eq, shieldTraceRC_eq, funext (driveR_irrel_ready lr P L₁ L₂ s)]
  unfold shieldReceiptRC
  cases R.entry.transcript with
  | none => rfl
  | some t => dsimp only; rw [htr t]

/-! ## 2. Reachable states of the corrected plan -/

/-- **Trace-reachability along the corrected plan** from its start (the twin of
`InstalledRefusalBound.TraceReachable`). -/
inductive TraceReachableRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr) :
    Cursor → WireRun.RunState ProverTower.Committed → Prop
  | start {st0 : WireRun.RunState ProverTower.Committed} :
      startOfRC lr P s t0 = some st0 → TraceReachableRC P s t0 .inC st0
  | step {c c' : Cursor} {st st' : WireRun.RunState ProverTower.Committed} {f : Frame} :
      c ≠ .done → c' = c.next → TraceReachableRC P s t0 c st →
      planStepR lr (shieldPlanRC lr P) c s st = .ok (st', f) → TraceReachableRC P s t0 c' st'

/-- `TraceReachableRC` determines the state. -/
theorem traceReachableRC_unique {P : NativeWiring.ShieldInstance} {s : NativeWiring.NativeSample} {t0 : Tr} :
    ∀ {c : Cursor} {st₁ st₂ : WireRun.RunState ProverTower.Committed},
      TraceReachableRC lr P s t0 c st₁ → TraceReachableRC lr P s t0 c st₂ → st₁ = st₂ := by
  intro c st₁ st₂ h₁
  induction h₁ generalizing st₂ with
  | start hst0 =>
    intro h₂
    cases h₂ with
    | start hst0' => exact Option.some.inj (hst0.symm.trans hst0')
    | step _ hcEq _ _ => exact absurd hcEq.symm cursor_next_ne_inC
  | @step c₀ c₁ st₀ st₁' f₀ hne₀ hcEq₀ hreach₀ hstep₀ ih =>
    intro h₂
    cases h₂ with
    | start _ => exact absurd hcEq₀.symm cursor_next_ne_inC
    | @step c₀' _ st₀' _ f₀' hne₀' hcEq₀' hreach₀' hstep₀' =>
      have hCEq : c₀ = c₀' := cursor_next_inj hne₀ hne₀' (hcEq₀.symm.trans hcEq₀')
      subst hCEq
      have hstEq : st₀ = st₀' := ih hreach₀'
      subst hstEq
      have hok := hstep₀.symm.trans hstep₀'
      exact (Prod.mk.inj (Except.ok.inj hok)).1

/-! ## 3. The readiness family from a per-cursor cover -/

/-- **A per-cursor refusal cover of the corrected plan** on states meeting the boundary invariant `Inv` and reachable
(the twin of `InstalledRefusalBound.InstalledLocalCover`). -/
structure InstalledLocalCoverRC (Θ : Type) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (Inv : NativeWiring.NativeSample → Cursor → WireRun.RunState ProverTower.Committed → Prop) where
  eventsOf : Cursor → List (RefusalEvent NativeWiring.NativeSample Θ)
  coverOf : ∀ c s st, c ≠ .done → Inv s c st → TraceReachableRC lr P s t0 c st →
    planStepR lr (shieldPlanRC lr P) c s st = .error () → ∃ e ∈ eventsOf c, e.fires s

/-- **The corrected plan's readiness family**: `ready := c ≠ .done ∧ Inv ∧ TraceReachableRC`. -/
noncomputable def installedLocalReadyRC {Θ : Type} (P : NativeWiring.ShieldInstance) (t0 : Tr)
    {Inv : NativeWiring.NativeSample → Cursor → WireRun.RunState ProverTower.Committed → Prop}
    (C : InstalledLocalCoverRC lr Θ P t0 Inv) (c : Cursor) : LocalReadyR lr Θ (shieldPlanRC lr P) c where
  ready s st := c ≠ .done ∧ Inv s c st ∧ TraceReachableRC lr P s t0 c st
  events := C.eventsOf c
  cover s st hr hstep := C.coverOf c s st hr.1 hr.2.1 hr.2.2 hstep

/-- The 28 scheduled parts of the corrected plan under a readiness family. -/
noncomputable def releasePartsRC {Θ : Type} (P : NativeWiring.ShieldInstance)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) :
    List (TracedSegment NativeWiring.NativeSample (WireRun.RunState ProverTower.Committed) Frame Θ) :=
  ScheduledTrace.scheduledParts (fun c => partR lr (shieldPlanRC lr P) c (L c))

/-- **A boundary invariant of the corrected plan**: it fixes the cursor, and every returning step from it advances the
cursor and keeps it. -/
structure StepInv (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (Inv : NativeWiring.NativeSample → Cursor → WireRun.RunState ProverTower.Committed → Prop) : Prop where
  cursor : ∀ c st, Inv s c st → st.cursor = c
  step : ∀ c st st' f, Inv s c st → planStepR lr (shieldPlanRC lr P) c s st = .ok (st', f) →
    st'.cursor = c.next ∧ Inv s c.next st'

private theorem ready_from_cursorRC {Θ : Type} (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (Inv : NativeWiring.NativeSample → Cursor → WireRun.RunState ProverTower.Committed → Prop)
    (hInv : StepInv lr P s Inv) (L : (c : Cursor) → LocalReadyR lr Θ (shieldPlanRC lr P) c)
    (hAct : ∀ c st, c ≠ .done → Inv s c st → TraceReachableRC lr P s t0 c st → (L c).ready s st) :
    ∀ (cs : List Cursor), (∀ c ∈ cs, c ≠ .done) →
      ∀ (c0 : Cursor), cursorChainBool c0 cs = true →
        ∀ (st : WireRun.RunState ProverTower.Committed),
          Inv s c0 st → TraceReachableRC lr P s t0 c0 st →
          Ready s ((cs.map (fun c =>
            ScheduledTrace.scheduledPart c (partR lr (shieldPlanRC lr P) c (L c)))).map
              TracedSegment.erase) st := by
  intro cs hne c0 hchain st hrun htr
  induction cs generalizing c0 st with
  | nil => exact trivial
  | cons c rest ih =>
    simp only [cursorChainBool, Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases hchain with ⟨rfl, hchainRest⟩
    have hcNe : c ≠ .done := hne c (by simp)
    have hL : (L c).ready s st := hAct c st hcNe hrun htr
    have hcur := hInv.cursor c st hrun
    simp only [List.map_cons, Ready, ScheduledTrace.scheduledPart, partR, TracedSegment.erase]
    refine ⟨⟨hcur, hL⟩, ?_⟩
    intro st' hok
    rw [ite_eq_left hcur] at hok
    cases hstep : planStepR lr (shieldPlanRC lr P) c s st with
    | error e => rw [hstep] at hok; cases hok
    | ok p =>
      rw [hstep] at hok
      obtain ⟨st1, f⟩ := p
      have hst'Eq : { st1 with cursor := c.next } = st' := by
        simpa [Except.map] using hok
      have hpres := hInv.step c st st1 f hrun hstep
      have hst1Eq : st' = st1 := by
        rw [← hst'Eq]
        cases st1; simp only [WireRun.RunState] at *; rw [hpres.1]
      subst hst1Eq
      have htr' : TraceReachableRC lr P s t0 c.next st' := TraceReachableRC.step hcNe rfl htr hstep
      exact ih (fun x hx => hne x (by simp [hx])) c.next hchainRest st' hpres.2 htr'

/-- **The corrected release is `Ready` on every reached edge** from a start meeting the invariant (the twin of
`InstalledRefusalBound.installed_startOf_and_ready`, generic in the invariant). -/
theorem ready_of_startRC {Θ : Type} (P : NativeWiring.ShieldInstance) (t0 : Tr)
    {Inv : NativeWiring.NativeSample → Cursor → WireRun.RunState ProverTower.Committed → Prop}
    (C : InstalledLocalCoverRC lr Θ P t0 Inv) (s : NativeWiring.NativeSample) (hInv : StepInv lr P s Inv)
    (st0 : WireRun.RunState ProverTower.Committed) (hst0 : startOfRC lr P s t0 = some st0) (h0 : Inv s .inC st0) :
    Ready s ((releasePartsRC lr P (installedLocalReadyRC lr P t0 C)).map TracedSegment.erase) st0 := by
  have htr0 : TraceReachableRC lr P s t0 .inC st0 := TraceReachableRC.start hst0
  simpa [releasePartsRC, ScheduledTrace.scheduledParts] using
    ready_from_cursorRC lr P s t0 Inv hInv (installedLocalReadyRC lr P t0 C)
      (fun _ _ hne hr htr => ⟨hne, hr, htr⟩)
      JRunInterface.orderedCursors orderedCursors_ne_done .inC orderedCursors_chain st0 h0 htr0

/-! ## 4. The refusal cover of the corrected receipt -/

/-- **A refusal of the corrected receipt fires an event of the 28 parts** (the twin of
`ReleaseRefusal.release_refusal_cover`), on a ready start, given that the leaf-rule verifier accepts the frames of the
completed honest trace from that start (`hAcc`: the honest-acceptance obligation of checklist item 3). -/
theorem release_refusal_coverRC {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (st0 : WireRun.RunState ProverTower.Committed) (hStart : R.entry.transcript = some t)
    (hst0 : startOfRC lr P s t = some st0) (hr : Ready s ((releasePartsRC lr P L).map TracedSegment.erase) st0)
    (hAcc : ∀ frames, (driveR lr (shieldPlanRC lr P) L s st0).publicView = .ok frames →
      verifyReceiptR lr P.H (shieldPublicR lr P R) frames = some ())
    (h : shieldReceiptRC lr P R L s = .error ()) :
    ∃ e ∈ (releasePartsRC lr P L).flatMap TracedSegment.events, e.fires s := by
  have hRun : shieldTraceRC lr P L s t = some (driveR lr (shieldPlanRC lr P) L s st0) := by
    rw [shieldTraceRC_eq, hst0]
    rfl
  cases hp : (driveR lr (shieldPlanRC lr P) L s st0).publicView with
  | ok frames =>
    have hv := hAcc frames hp
    have hok : shieldReceiptRC lr P R L s = .ok frames := by
      unfold shieldReceiptRC
      rw [hStart]
      dsimp only
      rw [hRun]
      dsimp only
      unfold verifiedPublicViewR publish
      rw [hp]
      simp [bind, Except.bind, hv]
    rw [hok] at h
    cases h
  | error e =>
    cases e
    exact ReleaseRefusal.trace_refusal_cover s (releasePartsRC lr P L) st0 hr hp

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the cursor schedule the frame walks (`orderedCursors`) has `28` cursors, none `.done`, and
chains from IN-C (`cursorChainBool`); failure control: it does not chain from OUT-C. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Cursor
  premises l := l = JRunInterface.orderedCursors
  honestAccepts l := l.length = 28 ∧ (∀ c ∈ l, c ≠ .done) ∧ cursorChainBool .inC l = true ∧
    cursorChainBool .outC l = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨JRunInterface.orderedCursors, rfl, by decide, orderedCursors_ne_done, orderedCursors_chain, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ
