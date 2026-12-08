/-
Item 5 of the J8 lane record (FINDING 12 ruling (a), order item b1, part 1): **a completed run of the leaf-rule
drive, step by step, with its invariants** (the twins of `EmittedRunSteps.drive_steps`, `RunInvariants.step_keeps`,
`RunInvariants.drive_run` and `EmittedRunTrace.emitJIn_keyed` at `LeafRuleRun.driveR lr` / `planStepR lr`). They are
the run skeleton of the honest-acceptance obligation `hAcc` of `RefusalFrameRJ.release_refusal_coverRC`.

* **`drive_stepsR`**: a completed `driveR lr P L ω start` has 28 frames, and at each position the visited state sits
  at that position's cursor and `planStepR lr P` there returns the frame and (up to the cursor's successor) the next
  visited state;
* `emitBlockR_keeps`, **`step_keepsR`**: a returning step keeps the binding and the sealed source;
* **`drive_runR`**: the run with its invariants (binding and sealed source constant up to `segments`);
* `emitJInR_keyed`: IN-C emits only from a keyed transcript.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the leaf-rule step at `.done` refuses at every plan (the schedule has
no 29th frame); failure control: the 28-cursor schedule's first cursor is IN-C, not `.done`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.StepReadyRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.DriveRunRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open JRunInterface (Cursor Frame State orderedCursors)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunInvariants (mapError_ok exMap_ok orderedCursors_length)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR partR driveR LocalReadyR emitJInR emitBlockR emitJOutR
  planStepR_done)
open ZK60.Lib.SegmentRun.JHonest.StepReadyRJ (emitJOutR_local writeJOutFrameR_cuts)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

section Drive

variable {Ω Source Wide Θ : Type}

/-- **A completed leaf-rule run, step by step** (the twin of `EmittedRunSteps.drive_steps`). -/
theorem drive_stepsR (P : WireRun.Plan Ω Source Wide) (L : ∀ c, LocalReadyR lr Θ P c) (ω : Ω)
    (start : WireRun.RunState Source) (frames : List Frame)
    (h : (driveR lr P L ω start).publicView = .ok frames) :
    ∃ st : ℕ → WireRun.RunState Source, st 0 = start ∧ frames.length = segments ∧
      ∀ (i : ℕ) (c : Cursor) (f : Frame), orderedCursors[i]? = some c → frames[i]? = some f →
        (st i).cursor = c ∧ ∃ s', planStepR lr P c ω (st i) = .ok (s', f) ∧
          st (i + 1) = { s' with cursor := c.next } := by
  obtain ⟨st, h0, hlen, hstep⟩ := EmittedRunSteps.runTrace_steps ω _ start frames h
  have hn : (ScheduledTrace.scheduledParts (fun c => partR lr P c (L c))).length = segments :=
    ScheduledTrace.scheduledParts_length _
  refine ⟨st, h0, hlen.trans hn, ?_⟩
  intro i c f hc hf
  have hiO : i < orderedCursors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hiF : i < frames.length := (List.getElem?_eq_some_iff.mp hf).1
  have hiP : i < (ScheduledTrace.scheduledParts (fun c => partR lr P c (L c))).length := by
    simpa [ScheduledTrace.scheduledParts] using hiO
  have hs := hstep i hiP hiF
  have hcI : orderedCursors[i] = c := (List.getElem?_eq_some_iff.mp hc).2
  have hfI : frames[i] = f := (List.getElem?_eq_some_iff.mp hf).2
  subst hcI hfI
  simp only [ScheduledTrace.scheduledParts, List.getElem_map] at hs
  unfold ScheduledTrace.scheduledPart at hs
  dsimp only at hs
  split at hs
  · rename_i hcur
    refine ⟨hcur, ?_⟩
    unfold Except.map at hs
    split at hs
    · cases hs
    · rename_i r hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨hst, hff⟩ := hs
      refine ⟨r.1, ?_, hst.symm⟩
      rw [← hff]
      exact hr
  · cases hs

end Drive

section Step

variable {Ω Source Wide : Type}

/-- A returning leaf-rule block emission keeps the binding and the sealed source. -/
theorem emitBlockR_keeps (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom)
    (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source) (k : Fin blocks) (s s' : WireRun.RunState Source)
    (f : Frame) (h : emitBlockR lr H tag bdig geom rev2 prove k s = .ok (s', f)) :
    s'.binding = s.binding ∧ s'.owner.sourceSeal = s.owner.sourceSeal := by
  unfold emitBlockR at h
  split at h
  · cases h
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨fr, ps, cs, ending⟩, -, raw, -, hEq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨hst', -⟩ := hEq
    rw [← hst']
    exact ⟨rfl, rfl⟩

/-- **A returning leaf-rule step keeps the binding and the sealed source** (the twin of `RunInvariants.step_keeps`). -/
theorem step_keepsR (P : WireRun.Plan Ω Source Wide) (c : Cursor) (ω : Ω) (s s' : WireRun.RunState Source)
    (f : Frame) (h : planStepR lr P c ω s = .ok (s', f)) :
    s'.binding = s.binding ∧ s'.owner.sourceSeal = s.owner.sourceSeal := by
  cases c with
  | inC =>
    have h1 := mapError_ok _ _ _ h
    unfold emitJInR at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, -, raw, -, hEq⟩ := h1
    obtain ⟨-, -, -, hB, hO, -⟩ := Bookends.enterJIn_cuts _ _ s opened hEnter
    cases hEq
    exact ⟨hB, (show _ = opened.state.owner.sourceSeal from rfl).trans (congrArg Bookends.Owner.sourceSeal hO)⟩
  | block k =>
    have h1 := mapError_ok _ _ _ h
    exact emitBlockR_keeps lr _ _ _ _ _ _ k s s' f h1
  | outC =>
    have h1 := mapError_ok _ _ _ h
    obtain ⟨out, hOut, hEq⟩ := exMap_ok _ _ _ h1
    obtain ⟨seg, pairs, claims, ending, -, hW⟩ := emitJOutR_local lr _ _ _ _ _ _ _ s out hOut
    obtain ⟨-, -, -, hO, -, -, hB, -⟩ := writeJOutFrameR_cuts lr _ _ _ _ _ _ s seg pairs claims ending out hW
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, -⟩ := hEq
    exact ⟨hB, hO⟩
  | done => simp [planStepR, Except.mapError] at h

end Step

section Run

variable {Ω Source Wide Θ : Type}

/-- **A completed leaf-rule run, step by step, with its invariants** (the twin of `RunInvariants.drive_run`). -/
theorem drive_runR (P : WireRun.Plan Ω Source Wide) (L : ∀ c, LocalReadyR lr Θ P c) (ω : Ω)
    (start : WireRun.RunState Source) (frames : List Frame)
    (h : (driveR lr P L ω start).publicView = .ok frames) :
    ∃ st : ℕ → WireRun.RunState Source, st 0 = start ∧ frames.length = segments ∧
      (∀ (i : ℕ) (c : Cursor) (f : Frame), orderedCursors[i]? = some c → frames[i]? = some f →
        (st i).cursor = c ∧ ∃ s', planStepR lr P c ω (st i) = .ok (s', f) ∧
          st (i + 1) = { s' with cursor := c.next }) ∧
      ∀ i, i ≤ segments → (st i).binding = start.binding ∧ (st i).owner.sourceSeal = start.owner.sourceSeal := by
  obtain ⟨st, h0, hlen, hstep⟩ := drive_stepsR lr P L ω start frames h
  refine ⟨st, h0, hlen, hstep, ?_⟩
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro hn
    have hnl : n < orderedCursors.length := by rw [orderedCursors_length]; omega
    have hnf : n < frames.length := by omega
    obtain ⟨-, s', hs, he⟩ := hstep n orderedCursors[n] frames[n] (List.getElem?_eq_getElem hnl)
      (List.getElem?_eq_getElem hnf)
    obtain ⟨hb, ho⟩ := step_keepsR lr P _ ω _ _ _ hs
    obtain ⟨ib, io⟩ := ih (Nat.le_of_succ_le hn)
    rw [he]
    exact ⟨hb.trans ib, ho.trans io⟩

end Run

/-- IN-C emits only from a keyed transcript (the twin of `EmittedRunTrace.emitJIn_keyed` at `emitJInR lr`). -/
theorem emitJInR_keyed {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (prove : Bookends.LocalEndpoint Source) (before : WireRun.RunState Source)
    (x : WireRun.RunState Source × List UInt8)
    (h : emitJInR lr H stmtD tag g prove before = .ok x) : before.transcript.key.isSome = true := by
  unfold emitJInR at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨opened, hEnter, -⟩ := h
  unfold Bookends.enterJIn at hEnter
  split at hEnter
  · rename_i hc
    exact hc.2.2
  · cases hEnter

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the leaf-rule step at `.done` refuses at the empty-state plan over `Unit` (the schedule has
no 29th frame); failure control: the schedule's first cursor is IN-C, not `.done`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .done
  honestAccepts c := (∀ (P : WireRun.Plan Unit Unit Unit) (s : WireRun.RunState Unit),
      planStepR lrV2 P c () s = .error ()) ∧ orderedCursors[0]? ≠ some c

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.done, rfl, fun P s => planStepR_done lrV2 P () s, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.DriveRunRJ
