/-
The refusal cover of the installed release, first piece: a refusal of the installed release path
(`WireVerify.shieldReceipt`) on a sample whose producer start exists is a refusal of the honest run itself (never
of the verifier's readback, by `EmittedRunAccept.shieldReceipt_emitted`), hence a fired event of the 28 scheduled
parts' covers.

* `publicView_error_result`, **`trace_refusal_cover`**: a refused trace over traced segments that are ready on every
  reached edge fires one of the segments' events (from `refusal_cover` through `runTrace_result_erase`);
* **`trace_refusal_le`**: the probability that a ready trace refuses is at most the total of its events' bounds;
* **`release_refusal_cover`**: at a deployed `ShieldInstance`, for a sample meeting the DATA premise, under the
  public entry and statement checks, if the producer's start exists and the 28 parts of a `LocalReady` family are
  ready on every reached edge, a refusal of the installed release fires an event of those parts.

What stays open (the per-step covers): the events and `cover` laws of a concrete `LocalReady` family for the
installed plan (IN-C, the 26 blocks, OUT-C with its attachment), and the start's commitment (`jointCommit`), which
the statement keeps as the existence of the start.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-segment trace over the uniform law on `Fin 4` that refuses at
`ω = 1`: it accepts at `ω = 0` and `trace_refusal_le` bounds its refusal by `1/4`. Failure fixture
(`fx_refusal_positive`): the refusal set is exactly `{1}`, of probability `1/4 > 0`, and the evaluated bound `1/4` is
below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunAccept

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal

open scoped ENNReal
open ZK60.Exec ZK60.J
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData shieldPublic)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)

/-! ## 1. Generic: a refused ready trace fires an event -/

section Generic

variable {Ω St Fr Θ : Type}

theorem publicView_error_result (tr : Trace St Fr) (h : tr.publicView = .error ()) : tr.result = .error () := by
  unfold Trace.publicView at h
  unfold Trace.result
  cases ho : tr.outcome with
  | error e => cases e; rfl
  | ok p => rw [ho] at h; simp [Except.map] at h

/-- **A refused trace that is ready on every reached edge fires one of its segments' events.** -/
theorem trace_refusal_cover (ω : Ω) (parts : List (TracedSegment Ω St Fr Θ)) (s : St)
    (hr : Ready ω (parts.map TracedSegment.erase) s) (h : (runTrace ω parts s).publicView = .error ()) :
    ∃ e ∈ parts.flatMap TracedSegment.events, e.fires ω := by
  have hres := publicView_error_result _ h
  rw [runTrace_result_erase] at hres
  obtain ⟨e, he, hf⟩ := refusal_cover ω _ s hr hres
  rw [erased_events] at he
  exact ⟨e, he, hf⟩

/-- **The probability that a ready trace refuses is at most the total of its events' bounds.** -/
theorem trace_refusal_le (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ) (parts : List (TracedSegment Ω St Fr Θ))
    (start : Ω → St) (hb : ∀ e ∈ parts.flatMap TracedSegment.events, μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | Ready ω (parts.map TracedSegment.erase) (start ω) ∧ (runTrace ω parts (start ω)).publicView = .error ()}
      ≤ Budget.total ((parts.flatMap TracedSegment.events).map RefusalEvent.term) θ :=
  (MeasureTheory.measure_mono (s := {ω | Ready ω (parts.map TracedSegment.erase) (start ω) ∧
      (runTrace ω parts (start ω)).publicView = .error ()}) (t := {ω | ∃ e ∈ parts.flatMap TracedSegment.events,
      e.fires ω}) (fun ω h => trace_refusal_cover ω parts (start ω) h.1 h.2)).trans (event_union_le μ θ _ hb)

end Generic

/-! ## 2. The installed release -/

/-- The 28 scheduled parts of the installed plan under a `LocalReady` family. -/
noncomputable def releaseParts {Θ : Type} (P : NativeWiring.ShieldInstance)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) :
    List (TracedSegment NativeWiring.NativeSample (WireRun.RunState ProverTower.Committed) JRunInterface.Frame Θ) :=
  ScheduledTrace.scheduledParts (fun c => WireRun.part (NativeWiring.shieldPlan P) c (L c))

/-- The installed producer's start on a sample, at the entry transcript `t`. -/
noncomputable def startOf (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t : Tr) :
    Option (WireRun.RunState ProverTower.Committed) :=
  InstalledProducer.start (NativeWiring.algorithms (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U
    ZK60.ProtocolClassify.shdP_hbij) s t.state t s.prepared s.unusedJoint

/-- **A refusal of the installed release on a ready sample with a start is a fired event of the 28 parts.** -/
theorem release_refusal_cover {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (st0 : WireRun.RunState ProverTower.Committed)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hst0 : startOf P s t = some st0) (hr : Ready s ((releaseParts P L).map TracedSegment.erase) st0)
    (h : WireVerify.shieldReceipt P R L s = .error ()) :
    ∃ e ∈ (releaseParts P L).flatMap TracedSegment.events, e.fires s := by
  have hRun : NativeWiring.shieldTrace P L s t = some (WireRun.drive (NativeWiring.shieldPlan P) L s st0) := by
    unfold NativeWiring.shieldTrace NativeWiring.trace InstalledProducer.produceTrace
    unfold startOf at hst0
    rw [hst0]
    rfl
  cases hp : (WireRun.drive (NativeWiring.shieldPlan P) L s st0).publicView with
  | ok frames =>
    have hok := EmittedRunAccept.shieldReceipt_emitted P R L s t _ frames hInA hInH hTok hOutA hOutH hEntry hStart
      hIO hStmt hLayout hRun hp
    rw [hok] at h
    cases h
  | error e =>
    cases e
    exact trace_refusal_cover s (releaseParts P L) st0 hr hp

/-! ## Non-vacuity and failure fixture -/

/-- One segment over `Fin 4`: refuses exactly at `ω = 1`. -/
noncomputable def fxSeg : TracedSegment (Fin 4) ℕ ℕ Unit where
  step ω n := if ω = 1 then .error () else .ok (n + 1, n)
  ready _ _ := True
  events := [⟨fun ω => ω = 1, ⟨"refusal at 1", fun _ => (4 : ℝ≥0∞)⁻¹⟩⟩]
  cover := by
    intro ω s _ he
    by_cases h : ω = 1
    · exact ⟨_, List.mem_cons_self, h⟩
    · simp [h] at he

theorem fx_ready (ω : Fin 4) (s : ℕ) : Ready ω ([fxSeg].map TracedSegment.erase) s := by
  simp [Ready, TracedSegment.erase, fxSeg]

theorem fx_accepts : (runTrace (0 : Fin 4) [fxSeg] 0).publicView = .ok [0] := by
  simp [runTrace, fxSeg, Trace.publicView, Trace.outcome, Except.map]

theorem fx_refusal_set : {ω : Fin 4 | Ready ω ([fxSeg].map TracedSegment.erase) 0 ∧
    (runTrace ω [fxSeg] 0).publicView = .error ()} = {ω | ω = 1} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [and_iff_right (fx_ready ω 0)]
  by_cases h : ω = 1
  · subst h
    simp [runTrace, fxSeg, Trace.publicView, Trace.outcome, Except.map]
  · simp [runTrace, fxSeg, Trace.publicView, Trace.outcome, Except.map, h]

theorem fx_refusal_le : ZK60.Lib.SegmentRun.fixtureProb {ω | Ready ω ([fxSeg].map TracedSegment.erase) 0 ∧
    (runTrace ω [fxSeg] 0).publicView = .error ()} ≤ (4 : ℝ≥0∞)⁻¹ := by
  have h := trace_refusal_le ZK60.Lib.SegmentRun.fixtureProb () [fxSeg] (fun _ => 0) (by
    intro e he
    simp [fxSeg] at he
    subst e
    exact (ZK60.Lib.SegmentRun.fixtureProb_singleton 1).le)
  simpa [fxSeg, Budget.total] using h

/-- **Failure fixture**: the refusal set is `{1}`, a member of positive probability `1/4`, and the evaluated bound
`1/4` is below `1`. -/
theorem fx_refusal_positive :
    (1 : Fin 4) ∈ {ω : Fin 4 | Ready ω ([fxSeg].map TracedSegment.erase) 0 ∧
      (runTrace ω [fxSeg] 0).publicView = .error ()} ∧
    0 < ZK60.Lib.SegmentRun.fixtureProb {ω | Ready ω ([fxSeg].map TracedSegment.erase) 0 ∧
      (runTrace ω [fxSeg] 0).publicView = .error ()} ∧ (4 : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨by rw [fx_refusal_set]; rfl, ?_, ENNReal.inv_lt_one.mpr (by norm_num)⟩
  rw [fx_refusal_set, ZK60.Lib.SegmentRun.fixtureProb_singleton]
  exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises ω := Ready ω ([fxSeg].map TracedSegment.erase) 0
  honestAccepts ω := (runTrace ω [fxSeg] 0).publicView = .ok [0] ∧
    ZK60.Lib.SegmentRun.fixtureProb {q | Ready q ([fxSeg].map TracedSegment.erase) 0 ∧
      (runTrace q [fxSeg] 0).publicView = .error ()} ≤ (4 : ℝ≥0∞)⁻¹

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : Fin 4), fx_ready 0 0, fx_accepts, fx_refusal_le⟩

end ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
