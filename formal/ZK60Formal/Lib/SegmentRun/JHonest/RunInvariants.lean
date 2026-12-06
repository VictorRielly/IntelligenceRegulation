/-
`EmittedRunAccept`, piece 3: the run invariants of a completed run of the installed 28-frame dispatcher.

* `step_keeps`: every step of a plan (`WireRun.Plan.step`: IN-C's `Bookends.emitJIn`, a block's `WireRun.emitBlock`,
  OUT-C's `Bookends.emitJOut`) that returns a state keeps the binding and the sealed source;
* `step_done`: the plan has no step after OUT-C (negative control);
* `cursor_inC`, `cursor_block`, `cursor_outC`: the installed order places IN-C at position 0, block `k` at `k + 1`,
  OUT-C at `outIndex`;
* `drive_run`: a completed run (`EmittedRunSteps.drive_steps`) together with the invariants: at every position up to
  `segments` the visited state has the start's binding and sealed source.

No premise beyond the completed run.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the installed order's positions 0, 1 and 27 are IN-C, block 0 and OUT-C,
and position 28 is empty; negative control `step_done`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunSteps

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.RunInvariants

open ZK60.Exec ZK60.J
open JRunInterface (Cursor Frame State orderedCursors)

/-! ## `Except` adapters -/

theorem mapError_ok {ε ε' α : Type} (f : ε → ε') (e : Except ε α) (a : α) (h : e.mapError f = .ok a) :
    e = .ok a := by
  cases e with
  | error x => simp [Except.mapError] at h
  | ok y => simpa [Except.mapError] using h

theorem exMap_ok {ε α β : Type} (f : α → β) (e : Except ε α) (b : β) (h : e.map f = .ok b) :
    ∃ a, e = .ok a ∧ f a = b := by
  cases e with
  | error x => simp [Except.map] at h
  | ok y => exact ⟨y, rfl, by simpa [Except.map] using h⟩

/-! ## The installed order -/

theorem orderedCursors_length : orderedCursors.length = segments := rfl

theorem cursor_inC : orderedCursors[0]? = some Cursor.inC := rfl

theorem cursor_block : ∀ k : Fin blocks, orderedCursors[k.val + 1]? = some (Cursor.block k) := by
  decide +kernel

theorem cursor_outC : orderedCursors[outIndex]? = some Cursor.outC := by
  decide +kernel

/-! ## One step keeps the binding and the sealed source -/

section Step

variable {Ω Source Wide : Type}

/-- **A returning step keeps the binding and the sealed source.** -/
theorem step_keeps (P : WireRun.Plan Ω Source Wide) (c : Cursor) (ω : Ω) (s s' : WireRun.RunState Source)
    (f : Frame) (h : P.step c ω s = .ok (s', f)) :
    s'.binding = s.binding ∧ s'.owner.sourceSeal = s.owner.sourceSeal := by
  cases c with
  | inC =>
    have h1 := mapError_ok _ _ _ h
    unfold Bookends.emitJIn at h1
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h1
    obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, -, raw, -, hEq⟩ := h1
    obtain ⟨-, -, -, hB, hO, -⟩ := Bookends.enterJIn_cuts _ _ s opened hEnter
    cases hEq
    exact ⟨hB, (show _ = opened.state.owner.sourceSeal from rfl).trans (congrArg Bookends.Owner.sourceSeal hO)⟩
  | block k =>
    have h1 := mapError_ok _ _ _ h
    obtain ⟨-, -, -, -, -, -, hB, -, hO, -, -⟩ := WireRun.emitBlock_cuts _ _ _ _ _ _ k s s' f h1
    exact ⟨hB, hO⟩
  | outC =>
    have h1 := mapError_ok _ _ _ h
    obtain ⟨out, hOut, hEq⟩ := exMap_ok _ _ _ h1
    obtain ⟨seg, pairs, claims, ending, -, hW⟩ := Bookends.emitJOut_local _ _ _ _ _ _ _ s out hOut
    obtain ⟨-, -, -, hO, -, -, hB, -⟩ := Bookends.writeJOutFrame_cuts _ _ _ _ _ _ s seg pairs claims ending out hW
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, -⟩ := hEq
    exact ⟨hB, hO⟩
  | done => simp [WireRun.Plan.step, Except.mapError] at h

/-- Negative control: the plan has no step after OUT-C. -/
theorem step_done (P : WireRun.Plan Ω Source Wide) (ω : Ω) (s : WireRun.RunState Source) :
    P.step .done ω s = .error () := rfl

end Step

/-! ## A completed run with its invariants -/

section Drive

variable {Ω Source Wide Θ : Type}

/-- **A completed run, step by step, with its invariants**: `EmittedRunSteps.drive_steps`, and at every position up
to `segments` the visited state carries the start's binding and sealed source. -/
theorem drive_run (P : WireRun.Plan Ω Source Wide) (L : ∀ c, WireRun.LocalReady Θ P c) (ω : Ω)
    (start : WireRun.RunState Source) (frames : List Frame)
    (h : JRunInterface.completedFrames (WireRun.drive P L ω start) = .ok frames) :
    ∃ st : ℕ → WireRun.RunState Source, st 0 = start ∧ frames.length = segments ∧
      (∀ (i : ℕ) (c : Cursor) (f : Frame), orderedCursors[i]? = some c → frames[i]? = some f →
        (st i).cursor = c ∧ ∃ s', P.step c ω (st i) = .ok (s', f) ∧ st (i + 1) = { s' with cursor := c.next }) ∧
      ∀ i, i ≤ segments → (st i).binding = start.binding ∧ (st i).owner.sourceSeal = start.owner.sourceSeal := by
  obtain ⟨st, h0, hlen, hstep⟩ := EmittedRunSteps.drive_steps P L ω start frames h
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
    obtain ⟨hb, ho⟩ := step_keeps P _ ω _ _ _ hs
    obtain ⟨ib, io⟩ := ih (Nat.le_of_succ_le hn)
    rw [he]
    exact ⟨hb.trans ib, ho.trans io⟩

end Drive

/-! ## Non-vacuity -/

theorem order_fixture : orderedCursors[0]? = some Cursor.inC ∧
    orderedCursors[1]? = some (Cursor.block ⟨0, by decide⟩) ∧ orderedCursors[outIndex]? = some Cursor.outC ∧
    orderedCursors[segments]? = none :=
  ⟨cursor_inC, cursor_block ⟨0, by decide⟩, cursor_outC, by decide +kernel⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = segments
  honestAccepts n := orderedCursors[0]? = some Cursor.inC ∧ orderedCursors[outIndex]? = some Cursor.outC ∧
    orderedCursors[n]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨segments, rfl, order_fixture.1, order_fixture.2.2.1, order_fixture.2.2.2⟩

end ZK60.Lib.SegmentRun.JHonest.RunInvariants
