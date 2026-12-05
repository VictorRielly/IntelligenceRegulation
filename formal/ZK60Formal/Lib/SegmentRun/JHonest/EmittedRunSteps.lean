/-
`EmittedRunAccept`, piece 1: the per-step equations of a completed honest run.

A completed trace of the installed 28-frame dispatcher (`WireRun.drive`) is a chain of the plan's own steps:

* `runTrace_steps` (generic): a completed `runTrace` over segments `as` from `s` publishing `frames` has states
  `st` with `st 0 = s`, `frames.length = as.length`, and segment `i`'s step at `st i` returning
  `(st (i + 1), frames[i])`;
* `drive_steps`: at `WireRun.drive P L ω start`, the visited states `st` start at `start`, there are 28 frames, and
  for each position `i` with cursor `c = orderedCursors[i]` the state `st i` sits at `c` and the plan's step
  `P.step c ω (st i)` returns `(s', frames[i])` with `st (i + 1)` equal to `s'` at cursor `c.next`.

No premise on the plan: the equations are read off the run itself. Later pieces feed each step to the endpoint and
block readback theorems.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-segment toy run (each step adds one and emits the old value)
from `0` completes with frames `[0, 1]`, and `runTrace_steps` applies to it; failure fixture `toyRefused`: the same
run with a refusing second segment publishes nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.WireRun

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.EmittedRunSteps

open ZK60.Exec ZK60.J
open JRunInterface (Cursor Frame State orderedCursors)

section Generic

variable {Ω St Fr Θ : Type}

/-- **A completed run is the chain of its own steps.** -/
theorem runTrace_steps (ω : Ω) :
    ∀ (as : List (TracedSegment Ω St Fr Θ)) (s : St) (frames : List Fr),
      (runTrace ω as s).publicView = .ok frames →
      ∃ st : ℕ → St, st 0 = s ∧ frames.length = as.length ∧
        ∀ (i : ℕ) (hi : i < as.length) (hf : i < frames.length),
          as[i].step ω (st i) = .ok (st (i + 1), frames[i])
  | [], s, frames, h => by
    have hf : frames = [] := by
      simpa [runTrace, Trace.publicView, Trace.outcome, Except.map] using h.symm
    subst hf
    exact ⟨fun _ => s, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | a :: as, s, frames, h => by
    cases hs : a.step ω s with
    | error e =>
      simp [runTrace, hs, Trace.publicView, Trace.outcome, Except.map] at h
    | ok p =>
      obtain ⟨t, f⟩ := p
      have hr : runTrace ω (a :: as) s = .next s f (runTrace ω as t) := by simp [runTrace, hs]
      rw [hr] at h
      cases ho : (runTrace ω as t).outcome with
      | error e =>
        simp [Trace.publicView, Trace.outcome, ho, Except.map] at h
      | ok q =>
        obtain ⟨fs, e⟩ := q
        have hfr : frames = f :: fs := by
          simpa [Trace.publicView, Trace.outcome, ho, Except.map] using h.symm
        have hrest : (runTrace ω as t).publicView = .ok fs := by
          simp [Trace.publicView, ho, Except.map]
        obtain ⟨st', h0, hlen, hstep⟩ := runTrace_steps ω as t fs hrest
        subst hfr
        refine ⟨fun i => match i with | 0 => s | j + 1 => st' j, rfl, by simp [hlen], ?_⟩
        intro i hi hf
        match i with
        | 0 =>
          change a.step ω s = .ok (st' 0, f)
          rw [hs, h0]
        | j + 1 =>
          exact hstep j (by simpa using hi) (by simpa using hf)

end Generic

section Drive

variable {Ω Source Wide Θ : Type}

/-- **The installed dispatcher's completed run, step by step**: 28 frames; at each position the visited state sits at
that position's cursor and the plan's own step there returns the frame and (up to the cursor's successor) the next
visited state. -/
theorem drive_steps (P : WireRun.Plan Ω Source Wide) (L : ∀ c, WireRun.LocalReady Θ P c) (ω : Ω)
    (start : WireRun.RunState Source) (frames : List Frame)
    (h : JRunInterface.completedFrames (WireRun.drive P L ω start) = .ok frames) :
    ∃ st : ℕ → WireRun.RunState Source, st 0 = start ∧ frames.length = segments ∧
      ∀ (i : ℕ) (c : Cursor) (f : Frame), orderedCursors[i]? = some c → frames[i]? = some f →
        (st i).cursor = c ∧ ∃ s', P.step c ω (st i) = .ok (s', f) ∧ st (i + 1) = { s' with cursor := c.next } := by
  obtain ⟨st, h0, hlen, hstep⟩ := runTrace_steps ω _ start frames h
  have hn : (ScheduledTrace.scheduledParts (fun c => WireRun.part P c (L c))).length = segments :=
    ScheduledTrace.scheduledParts_length _
  refine ⟨st, h0, hlen.trans hn, ?_⟩
  intro i c f hc hf
  have hiO : i < orderedCursors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hiF : i < frames.length := (List.getElem?_eq_some_iff.mp hf).1
  have hiP : i < (ScheduledTrace.scheduledParts (fun c => WireRun.part P c (L c))).length := by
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

/-! ## Non-vacuity -/

private def toySeg (ok : Bool) : TracedSegment Unit ℕ ℕ Unit :=
  ⟨fun _ n => if ok then .ok (n + 1, n) else .error (), fun _ _ => False, [], fun _ _ h _ => h.elim⟩

/-- The toy two-segment run completes with frames `[0, 1]`. -/
theorem toyRun : (runTrace () [toySeg true, toySeg true] 0).publicView = .ok [0, 1] := rfl

/-- Failure fixture: a refusing second segment publishes nothing. -/
theorem toyRefused : (runTrace () [toySeg true, toySeg false] 0).publicView = .error () := rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises ok := ok = true
  honestAccepts ok := (runTrace () [toySeg true, toySeg ok] 0).publicView = .ok [0, 1] ∧
    ∃ st : ℕ → ℕ, st 0 = 0 ∧ (toySeg ok).step () (st 1) = .ok (st 2, 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨true, rfl, toyRun, ?_⟩
  obtain ⟨st, h0, _, hstep⟩ := runTrace_steps () [toySeg true, toySeg true] 0 [0, 1] toyRun
  exact ⟨st, h0, hstep 1 (by decide) (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedRunSteps
