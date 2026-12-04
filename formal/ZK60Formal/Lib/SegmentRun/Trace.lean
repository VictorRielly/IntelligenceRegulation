/-
D102 step 6. The shared trace seam: one execution yields both the next
state and the emitted frame. The private trace retains visited states.
Its public receipt projection exposes only completed frames or refusal;
profiles separately prove any additional observation they expose.
-/
import ZK60Formal.Lib.SegmentRun

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun

open scoped ENNReal

/-- A segment whose honest execution emits one frame on success. -/
structure TracedSegment (Ω St Frame Θ : Type) where
  step : Ω → St → Except Unit (St × Frame)
  ready : Ω → St → Prop
  events : List (RefusalEvent Ω Θ)
  cover : ∀ ω s, ready ω s → step ω s = .error () →
    ∃ e ∈ events, e.fires ω

namespace TracedSegment

variable {Ω St Frame Θ : Type}

/-- Forget frame emission, retaining the actual successor and site budget. -/
def erase (a : TracedSegment Ω St Frame Θ) : Segment Ω St Θ where
  step ω s := (a.step ω s).map Prod.fst
  ready := a.ready
  events := a.events
  cover := by
    intro ω s ready refused
    change (a.step ω s).map Prod.fst = .error () at refused
    cases h : a.step ω s with
    | error e => cases e; exact a.cover ω s ready h
    | ok p => simp [h, Except.map] at refused

end TracedSegment

/-- An internal trace. A refused branch has no successor or fabricated frame. -/
inductive Trace (St Frame : Type)
  | done (state : St)
  | refused (state : St)
  | next (input : St) (frame : Frame) (rest : Trace St Frame)

namespace Trace

variable {St Frame : Type}

def start : Trace St Frame → St
  | .done s | .refused s | .next s _ _ => s

/-- Last reached state, even on a refused trace. This is an internal value. -/
def endState : Trace St Frame → St
  | .done s | .refused s => s
  | .next _ _ tail => tail.endState

/-- Frames generated in the internal prefix, including before a refusal. -/
def frames : Trace St Frame → List Frame
  | .done _ | .refused _ => []
  | .next _ f tail => f :: tail.frames

def visitedStates : Trace St Frame → List St
  | .done s | .refused s => [s]
  | .next s _ rest => s :: rest.visitedStates

def finished : Trace St Frame → Bool
  | .done _ => true
  | .refused _ => false
  | .next _ _ rest => rest.finished

/-- The receipt and final state exist only if the run finishes. -/
def outcome : Trace St Frame → Except Unit (List Frame × St)
  | .done s => .ok ([], s)
  | .refused _ => .error ()
  | .next _ f rest => rest.outcome.map (fun p => (f :: p.1, p.2))

theorem visitedStates_length (tr : Trace St Frame) :
    tr.visitedStates.length = tr.frames.length + 1 := by
  induction tr with
  | done s => rfl
  | refused s => rfl
  | next s f rest ih => simp [visitedStates, frames, ih]

/-- Internal prefix frames become observable only when the result completes. -/
theorem outcome_eq (tr : Trace St Frame) :
    tr.outcome = if tr.finished = true then .ok (tr.frames, tr.endState) else .error () := by
  induction tr with
  | done s => rfl
  | refused s => rfl
  | next s f rest ih =>
    by_cases h : rest.finished = true <;>
      simp [outcome, finished, frames, endState, ih, h, Except.map]

/-- Forget frame emission. -/
def result (tr : Trace St Frame) : Except Unit St := tr.outcome.map Prod.snd

/-- By default neither internal state nor incomplete prefix frames are exposed. -/
def publicView (tr : Trace St Frame) : Except Unit (List Frame) := tr.outcome.map Prod.fst

/-- Append an execution at the actual final state, only when reached. -/
def resume (tr : Trace St Frame) (k : St → Trace St Frame) : Trace St Frame :=
  match tr with
  | .done s => k s
  | .refused s => .refused s
  | .next s f rest => .next s f (rest.resume k)

/-- The actual continuation receives the final state only on success. -/
theorem outcome_resume (tr : Trace St Frame) (k : St → Trace St Frame) :
    (tr.resume k).outcome = tr.outcome.bind
      (fun p => (k p.2).outcome.map (fun q => (p.1 ++ q.1, q.2))) := by
  induction tr with
  | done t =>
    cases h : (k t).outcome with
    | error e => simp [resume, outcome, Except.bind, Except.map, h]
    | ok p => cases p; simp [resume, outcome, Except.bind, Except.map, h]
  | refused t => rfl
  | next input f rest ih =>
    simp only [resume, outcome, ih]
    cases h : rest.outcome with
    | error e => cases e; simp [Except.bind, Except.map]
    | ok p =>
      rcases p with ⟨fs, state⟩
      cases hk : (k state).outcome with
      | error e => cases e; simp [hk, Except.bind, Except.map]
      | ok q => cases q; simp [hk, Except.bind, Except.map]

end Trace

variable {Ω St Frame Θ : Type}

/-- Run the actual ordered transitions and capture their frames. -/
def runTrace (ω : Ω) : List (TracedSegment Ω St Frame Θ) → St → Trace St Frame
  | [], s => .done s
  | a :: as, s =>
    match a.step ω s with
    | .error _ => .refused s
    | .ok (t, f) => .next s f (runTrace ω as t)

@[simp] theorem runTrace_start (ω : Ω) (as : List (TracedSegment Ω St Frame Θ)) (s : St) :
    (runTrace ω as s).start = s := by
  cases as with
  | nil => rfl
  | cons a as =>
    cases h : a.step ω s with
    | error e => simp [runTrace, Trace.start, h]
    | ok p => cases p; simp [runTrace, Trace.start, h]

/-- The next trace starts at the successor returned by the very same step. -/
theorem runTrace_of_step (ω : Ω) (a : TracedSegment Ω St Frame Θ)
    (as : List (TracedSegment Ω St Frame Θ)) {s t : St} {f : Frame}
    (h : a.step ω s = .ok (t,f)) :
    runTrace ω (a :: as) s = .next s f (runTrace ω as t) ∧ (runTrace ω as t).start = t := by
  exact ⟨by simp [runTrace, h], runTrace_start ω as t⟩

/-- Splitting the list preserves the exact state and abort position. -/
theorem runTrace_append (ω : Ω) (as bs : List (TracedSegment Ω St Frame Θ)) (s : St) :
    runTrace ω (as ++ bs) s = (runTrace ω as s).resume (runTrace ω bs) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases h : a.step ω s with
    | error e => simp [runTrace, Trace.resume, h]
    | ok p =>
      rcases p with ⟨t, f⟩
      simp [runTrace, Trace.resume, h, ih t]

/-- Append preserves the emitted frames, but not incomplete prefix frames
on a failed continuation. -/
theorem publicView_append (ω : Ω) (as bs : List (TracedSegment Ω St Frame Θ)) (s : St) :
    (runTrace ω (as ++ bs) s).publicView = (runTrace ω as s).outcome.bind
      (fun p => (runTrace ω bs p.2).publicView.map (fun fs => p.1 ++ fs)) := by
  rw [runTrace_append]
  unfold Trace.publicView
  rw [Trace.outcome_resume]
  cases h : (runTrace ω as s).outcome with
  | error e => cases e; simp [Except.bind, Except.map]
  | ok p =>
    rcases p with ⟨fs, t⟩
    cases hk : (runTrace ω bs t).outcome with
    | error e => cases e; simp [hk, Except.bind, Except.map]
    | ok q => cases q; simp [hk, Except.bind, Except.map]

/-- Agreement of step functions only where execution actually reaches them.
The two runs may be driven by different sorts of draws or budget parameters. -/
def StepAgreement {Ω' Θ' : Type} (ω : Ω) (ω' : Ω') :
    List (TracedSegment Ω St Frame Θ) → List (TracedSegment Ω' St Frame Θ') → St → Prop
  | [], [], _ => True
  | a :: as, b :: bs, s =>
    a.step ω s = b.step ω' s ∧
      ∀ t f, a.step ω s = .ok (t, f) → StepAgreement ω ω' as bs t
  | _, _, _ => False

theorem runTrace_eq_of_step_eq {Ω' Θ' : Type} (ω : Ω) (ω' : Ω')
    (as : List (TracedSegment Ω St Frame Θ)) (bs : List (TracedSegment Ω' St Frame Θ'))
    (s : St) (h : StepAgreement ω ω' as bs s) :
    runTrace ω as s = runTrace ω' bs s := by
  induction as generalizing bs s with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [StepAgreement] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [StepAgreement] at h
    | cons b bs =>
      obtain ⟨hstep, hrest⟩ := h
      cases ha : a.step ω s with
      | error e => simp [runTrace, ← hstep, ha]
      | ok p =>
        rcases p with ⟨t, f⟩
        have ht := ih bs t (hrest t f ha)
        simp [runTrace, ← hstep, ha, ht]

/-- The richer trace has exactly the verified refusal-only execution. -/
theorem runTrace_result_erase (ω : Ω) (as : List (TracedSegment Ω St Frame Θ)) (s : St) :
    (runTrace ω as s).result = run ω (as.map TracedSegment.erase) s := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases h : a.step ω s with
    | error e =>
      cases e
      simp [runTrace, run, Trace.outcome, Trace.result, TracedSegment.erase, h, Except.map]
    | ok p =>
      rcases p with ⟨t, f⟩
      have hs := ih t
      cases hk : (runTrace ω as t).outcome with
      | error e =>
        cases e
        simpa [runTrace, run, Trace.outcome, Trace.result, TracedSegment.erase, h, hk, Except.map] using hs
      | ok q =>
        cases q
        simpa [runTrace, run, Trace.outcome, Trace.result, TracedSegment.erase, h, hk, Except.map] using hs

/-- Every accepting trace emits exactly one frame per listed segment. -/
theorem runTrace_frames_of_finished (ω : Ω) (as : List (TracedSegment Ω St Frame Θ))
    (s : St) (hf : (runTrace ω as s).finished = true) :
    (runTrace ω as s).frames.length = as.length := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases h : a.step ω s with
    | error e => simp [runTrace, Trace.finished, h] at hf
    | ok p =>
      rcases p with ⟨t, f⟩
      have hf' : (runTrace ω as t).finished = true := by
        simpa [runTrace, Trace.finished, h] using hf
      simp [runTrace, Trace.frames, h, ih t hf']

theorem erased_events (as : List (TracedSegment Ω St Frame Θ)) :
    events (as.map TracedSegment.erase) = as.flatMap TracedSegment.events := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [events, TracedSegment.erase, ih]

namespace Trace

/-! The actual trace instance emits two consecutive frames and threads state.
A separate witness shows a prefix frame before a refusal never escapes. -/

private noncomputable def tick (reject : Bool) : TracedSegment Unit ℕ ℕ ℕ where
  step _ s := if reject then .error () else .ok (s + 1, s)
  ready _ _ := True
  events := [⟨fun _ => reject = true, ⟨"refusal", fun n => (n : ℝ≥0∞)⁻¹⟩⟩]
  cover := by
    intro ω s _ he
    cases reject
    · simp at he
    · exact ⟨_, List.mem_cons_self, rfl⟩

theorem witness_refused_prefix :
    let tr := runTrace () [tick false, tick true] 7
    tr.frames = [7] ∧ tr.visitedStates = [7, 8] ∧ tr.publicView = .error () := by
  simp [runTrace, tick, frames, visitedStates, publicView, outcome, Except.map]

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises s := Ready () ([tick false, tick false].map TracedSegment.erase) s
  honestAccepts s :=
    let tr := runTrace () [tick false, tick false] s
    tr.outcome = .ok ([s, s + 1], s + 2) ∧ tr.visitedStates = [s, s + 1, s + 2]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(7 : ℕ), by simp [nonVacuitySpec, Ready, TracedSegment.erase, tick, Except.map], by
    simp [nonVacuitySpec, runTrace, tick, outcome, visitedStates, Except.map]⟩

end Trace

end ZK60.Lib.SegmentRun
