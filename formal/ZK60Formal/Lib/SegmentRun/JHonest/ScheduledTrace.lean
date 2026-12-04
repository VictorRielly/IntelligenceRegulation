import ZK60Formal.Lib.SegmentRun.JRunInterface

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ScheduledTrace

open ZK60.Exec ZK60.J


/-! ## Installed frame order over the shared trace -/

section ScheduledFrames

open JRunInterface (Cursor Frame State orderedCursors)

variable {Ω Owner Θ : Type}

/-- The scheduled part only runs on its own cursor. A reached successful
edge advances that cursor by the installed successor, not by a supplied
claim about the final state. A mismatch is outside this part's readiness,
which will be established at the concrete run entry. -/
def scheduledPart (c : Cursor) (part : TracedSegment Ω (State Owner) Frame Θ) :
    TracedSegment Ω (State Owner) Frame Θ where
  step ω st := if st.cursor = c then
      (part.step ω st).map (fun p => ({ p.1 with cursor := c.next }, p.2))
    else .error ()
  ready ω st := st.cursor = c ∧ part.ready ω st
  events := part.events
  cover ω st hr he := by
    cases hh : part.step ω st with
    | error e => cases e; exact part.cover ω st hr.2 hh
    | ok p => simp [hr.1, hh, Except.map] at he

theorem scheduledPart_next (c : Cursor) (part : TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s next : State Owner) (f : Frame) (h : (scheduledPart c part).step ω s = .ok (next, f)) :
    s.cursor = c ∧ next.cursor = c.next := by
  by_cases hc : s.cursor = c
  · cases hs : part.step ω s with
    | error e => cases e; simp [scheduledPart, hc, hs, Except.map] at h
    | ok r =>
      have hn : { r.1 with cursor := c.next } = next := by
        have ht : ({ r.1 with cursor := c.next }, r.2) = (next, f) := by
          simpa [scheduledPart, hc, hs, Except.map] using h
        exact congrArg Prod.fst ht
      exact ⟨hc, by rw [← hn]⟩
  · simp [scheduledPart, hc] at h

/-- The cursor schedule supplies exactly one IN-C, the ordered blocks,
and one OUT-C. The joint finish belongs to the OUT-C implementation;
there is no additional frame argument after it. -/
def scheduledParts (p : Cursor → TracedSegment Ω (State Owner) Frame Θ) :
    List (TracedSegment Ω (State Owner) Frame Θ) :=
  orderedCursors.map fun c => scheduledPart c (p c)

theorem scheduledParts_length (p : Cursor → TracedSegment Ω (State Owner) Frame Θ) :
    (scheduledParts p).length = 28 := by
  simp only [scheduledParts, List.length_map]
  decide

private theorem scheduledOutc_last (last : TracedSegment Ω (State Owner) Frame Θ) (ω : Ω)
    (front : List (TracedSegment Ω (State Owner) Frame Θ)) (s final : State Owner) (frames : List Frame)
    (h : (runTrace ω (front ++ [scheduledPart .outC last]) s).outcome = .ok (frames, final)) :
    final.cursor = .done := by
  rw [runTrace_append, Trace.outcome_resume] at h
  cases hpre : (runTrace ω front s).outcome with
  | error e => cases e; simp [hpre, Except.bind] at h
  | ok ret =>
    obtain ⟨pre, atOut⟩ := ret
    cases hlast : (scheduledPart .outC last).step ω atOut with
    | error e => cases e; simp [hpre, hlast, runTrace, Trace.outcome, Except.bind, Except.map] at h
    | ok ret =>
      obtain ⟨after, frame⟩ := ret
      have hp : (pre ++ [frame], after) = (frames, final) := by
        simpa [hpre, hlast, runTrace, Trace.outcome, Except.bind, Except.map] using h
      have he : after = final := congrArg Prod.snd hp
      exact he ▸ (scheduledPart_next .outC last ω atOut after frame hlast).2

/-- A successful execution of the installed *schedule* has 28 emitted
frames and reaches `done`. This claim alone does not establish that the
per-cursor producers implement J's wire or describe the observation boundary on refusal. -/
theorem scheduledTrace_length_done (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s final : State Owner) (frames : List Frame)
    (h : (runTrace ω (scheduledParts p) s).outcome = .ok (frames, final)) :
    frames.length = 28 ∧ final.cursor = .done := by
  let tr := runTrace ω (scheduledParts p) s
  have hf : tr.finished = true := by
    by_contra hn
    have he : tr.outcome = .error () := by simp [Trace.outcome_eq, hn]
    change tr.outcome = .ok (frames, final) at h
    rw [he] at h
    cases h
  have hpair : (tr.frames, tr.endState) = (frames, final) := by
    change tr.outcome = .ok (frames, final) at h
    simpa [Trace.outcome_eq, hf] using h
  have hframes : tr.frames = frames := congrArg Prod.fst hpair
  have hlen : tr.frames.length = 28 :=
    (runTrace_frames_of_finished ω (scheduledParts p) s hf).trans (scheduledParts_length p)
  rw [hframes] at hlen
  refine ⟨hlen, ?_⟩
  have hsplit : scheduledParts p =
      (([.inC] : List Cursor) ++ (List.finRange blocks).map Cursor.block).map
        (fun c => scheduledPart c (p c)) ++ [scheduledPart .outC (p .outC)] := by
    simp [scheduledParts, orderedCursors, List.map_append]
  rw [hsplit] at h
  exact scheduledOutc_last (p .outC) ω _ s final frames h

/-- The public receipt form of the structural claim used by J9. The
final private state is obtained from the same successful trace. -/
theorem scheduledCompletedFrames_length_done (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s : State Owner) (frames : List Frame)
    (h : JRunInterface.completedFrames (runTrace ω (scheduledParts p) s) = .ok frames) :
    frames.length = 28 ∧ ∃ final, (runTrace ω (scheduledParts p) s).outcome = .ok (frames, final) ∧
      final.cursor = .done := by
  cases hh : (runTrace ω (scheduledParts p) s).outcome with
  | error e => cases e; simp [JRunInterface.completedFrames, Trace.publicView, hh, Except.map] at h
  | ok ret =>
    obtain ⟨actual, final⟩ := ret
    have hf : actual = frames := by
      simpa [JRunInterface.completedFrames, Trace.publicView, hh, Except.map] using h
    subst actual
    obtain ⟨hlen, hd⟩ := scheduledTrace_length_done p ω s final frames hh
    exact ⟨hlen, final, rfl, hd⟩


/-- A finished trace keeps the real visited cursor at every frame
boundary. This rules out completing with 28 frames but silently using
the same cursor twice or skipping a scheduled cursor. -/
private theorem scheduledVisited (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) :
    ∀ (cs : List Cursor) (s : State Owner),
      let t := runTrace ω (cs.map fun c => scheduledPart c (p c)) s
      t.finished = true → t.visitedStates.map State.cursor = cs ++ [t.endState.cursor]
  | [], _, _ => rfl
  | c :: cs, s, hf => by
    cases hs : (scheduledPart c (p c)).step ω s with
    | error e => cases e; simp [runTrace, hs, Trace.finished] at hf
    | ok r =>
      obtain ⟨next, frame⟩ := r
      have hc := (scheduledPart_next c (p c) ω s next frame hs).1
      have ht := (runTrace_of_step ω (scheduledPart c (p c))
        (cs.map fun c => scheduledPart c (p c)) hs).1
      change (runTrace ω ((c :: cs).map fun c => scheduledPart c (p c)) s).finished = true at hf
      rw [List.map_cons, ht] at hf
      change (runTrace ω (cs.map fun c => scheduledPart c (p c)) next).finished = true at hf
      change (runTrace ω ((c :: cs).map fun c => scheduledPart c (p c)) s).visitedStates.map State.cursor =
        (c :: cs) ++ [(runTrace ω ((c :: cs).map fun c => scheduledPart c (p c)) s).endState.cursor]
      simp only [List.map_cons, ht, Trace.visitedStates, Trace.endState, List.cons_append, hc,
        scheduledVisited p ω cs next hf]

/-- The exact structural postcondition for the separate J9 privacy
predicate. Its state and cursor list come from this same trace, and no
claims about emitted bytes are needed for this frame-count statement. -/
theorem scheduledCompletedFrames_structural (p : Cursor → TracedSegment Ω (State Owner) Frame Θ)
    (ω : Ω) (s : State Owner) (frames : List Frame)
    (h : JRunInterface.completedFrames (runTrace ω (scheduledParts p) s) = .ok frames) :
    let t := runTrace ω (scheduledParts p) s
    frames.length = segments ∧ t.endState.cursor = .done ∧
      t.visitedStates.map State.cursor = orderedCursors ++ [.done] := by
  obtain ⟨hlen, final, hout, hd⟩ := scheduledCompletedFrames_length_done p ω s frames h
  let t := runTrace ω (scheduledParts p) s
  change frames.length = segments ∧ t.endState.cursor = .done ∧
    t.visitedStates.map State.cursor = orderedCursors ++ [.done]
  have hf : t.finished = true := by
    change t.outcome = .ok (frames, final) at hout
    by_contra hn
    simp [Trace.outcome_eq, hn] at hout
  have hState : t.endState = final := by
    change t.outcome = .ok (frames, final) at hout
    have hp : (t.frames, t.endState) = (frames, final) := by
      simpa [Trace.outcome_eq, hf] using hout
    exact congrArg Prod.snd hp
  have hCursor : t.endState.cursor = .done := by rw [hState]; exact hd
  have hSegments : segments = 28 := by decide
  refine ⟨by rw [hSegments]; exact hlen, hCursor, ?_⟩
  have hv : t.visitedStates.map State.cursor = orderedCursors ++ [t.endState.cursor] :=
    scheduledVisited p ω orderedCursors s hf
  simpa only [hCursor] using hv

end ScheduledFrames

open JRunInterface (Cursor Frame State)

private def fixtureDig : Dig := ⟨List.replicate 32 0, by simp⟩
private def fixtureStart : State Unit := ⟨.inC, ⟨fixtureDig, 0, none⟩, fixtureDig, none, ⟨0, []⟩, ()⟩

private noncomputable def fixtureOutcEvent : RefusalEvent Bool Unit :=
  ⟨fun reject => reject = true, ⟨"J8 schedule fixture: OUT-C refusal", fun _ => 1⟩⟩

/-- A structural fixture only. Each successful scheduled step emits its
index as a byte. The reject draw refuses only the last step. -/
private noncomputable def fixturePart (c : Cursor) : TracedSegment Bool (State Unit) Frame Unit where
  step reject s := if reject = true ∧ c = .outC then .error () else
    .ok (s, [UInt8.ofNat (c.wireIndex.getD 255)])
  ready _ _ := True
  events := [fixtureOutcEvent]
  cover reject s _ he := by
    by_cases h : reject = true
    · exact ⟨fixtureOutcEvent, List.mem_cons_self, h⟩
    · simp [h] at he

private noncomputable def fixtureTrace (reject : Bool) : Trace (State Unit) Frame :=
  runTrace reject (scheduledParts fixturePart) fixtureStart

private def fixtureFrames : List Frame := (List.range 28).map fun i => [UInt8.ofNat i]

set_option maxRecDepth 8192 in
private theorem fixture_complete :
    JRunInterface.completedFrames (fixtureTrace false) = .ok fixtureFrames := by
  rfl

set_option maxRecDepth 8192 in
/-- The successful 27-step prefix is present in the private trace after
OUT-C refuses, but absent from the completed receipt. -/
theorem fixture_outc_refusal_withholds_prefix :
    (fixtureTrace true).frames.length = 27 ∧
    JRunInterface.completedFrames (fixtureTrace true) = .error () := by
  exact ⟨rfl, rfl⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises reject := reject = false
  honestAccepts reject := JRunInterface.completedFrames (fixtureTrace reject) = .ok fixtureFrames

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, fixture_complete⟩

end ZK60.Lib.SegmentRun.JHonest.ScheduledTrace
