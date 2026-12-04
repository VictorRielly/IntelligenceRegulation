/-
D102 step 6, honest lane. Transport actual framed classifier segments to
the shared run trace. No protocol, privacy or soundness assumptions are
added by the transport. Site covers are proved per profile in its adapter.
-/
import ZK60Formal.Lib.SegmentRun.Trace

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.Honest

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.ProtocolClassify

abbrev State := Carry × Tr
abbrev Frame := List UInt8

/-- Public statement and input resolved at the same oracle/coin draw that
runs the concrete prover. The carry/transcript is not resampled. -/
structure Environment (Ω St X Coins : Type) where
  hash : Ω → HIn → Dig
  stmt : Ω → St
  input : Ω → X
  coins : Ω → Coins
  binding : Ω → Dig

namespace Environment

variable {Ω St X Coins : Type}

/-- Exactly one call to the installed segment producer with its START tag. -/
def step (env : Environment Ω St X Coins) (p : SegP St X Coins) (ω : Ω) (s : State) :
    Except Unit ((Dig → Frame) × Carry × Tr) :=
  p.run (env.hash ω) (env.stmt ω) (env.input ω) (env.coins ω) (env.binding ω)
    (ZK60.Exec.Block.posTag (env.hash ω) s.2) s.1 s.2

/-- Frame the returned encoder with the END tag of its actual transcript. -/
def frame (env : Environment Ω St X Coins) (ω : Ω) (r : (Dig → Frame) × Carry × Tr) :
    State × Frame :=
  (r.2, r.1 (ZK60.Exec.Block.posTag (env.hash ω) r.2.2))

end Environment

/-- A concrete producer and its independently proved per-segment refusal
cover. This contains no whole-run completeness or privacy premise. -/
structure Part {Ω St X Coins Θ : Type} (env : Environment Ω St X Coins) where
  prover : SegP St X Coins
  ready : Ω → State → Prop
  events : List (RefusalEvent Ω Θ)
  cover : ∀ ω s, ready ω s → env.step prover ω s = .error () →
    ∃ e ∈ events, e.fires ω

variable {Ω St X Coins Θ : Type} {env : Environment Ω St X Coins}

private theorem frame_error_iff {A B : Type} (p : Except Unit A) (f : A → B) :
    p.map f = .error () ↔ p = .error () := by
  cases p with
  | error e => cases e; simp [Except.map]
  | ok a => simp [Except.map]

def Part.traced (p : Part (Θ := Θ) env) : TracedSegment Ω State Frame Θ where
  step ω s := (env.step p.prover ω s).map (env.frame ω)
  ready := p.ready
  events := p.events
  cover ω s ready refused :=
    p.cover ω s ready ((frame_error_iff (env.step p.prover ω s) (env.frame ω)).mp refused)

/-- Exact byte, abort, carry and transcript transport. The old and new
folds are compared by induction on the list and a case split on each
shared call, not by definitional equality of the two folds. -/
theorem outcome_eq_proveSegs (ω : Ω) (ps : List (Part (Θ := Θ) env)) (s : State) :
    (runTrace ω (ps.map Part.traced) s).outcome =
      proveSegs (env.hash ω) (env.stmt ω) (env.input ω) (env.coins ω) (env.binding ω)
        (ps.map Part.prover) s.1 s.2 := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rcases s with ⟨cr, t⟩
    cases hp : env.step p.prover ω (cr, t) with
    | error e =>
      cases e
      have hp' := hp
      unfold Environment.step at hp'
      simp only [List.map_cons, runTrace, Part.traced, hp, Except.map, Trace.outcome,
        proveSegs, hp']
      rfl
    | ok r =>
      rcases r with ⟨enc, cr', t'⟩
      have hp' := hp
      unfold Environment.step at hp'
      simp only [List.map_cons, runTrace, Part.traced, hp, Except.map, Environment.frame,
        Trace.outcome, ih (cr', t'), proveSegs, hp']
      let rest := proveSegs (env.hash ω) (env.stmt ω) (env.input ω) (env.coins ω) (env.binding ω)
        (ps.map Part.prover) cr' t'
      let prepend := fun r : List Frame × State => (enc (ZK60.Exec.Block.posTag (env.hash ω) t') :: r.1, r.2)
      change rest.map prepend = rest.bind (fun r => .ok (prepend r))
      cases rest <;> rfl

/-- Per-segment verifier completeness gives acceptance of the exact traced frames.
This calls the existing verifier concatenation theorem with the transported
old prover result, rather than postulating the result in Part. -/
theorem runSegs_accepts_trace {Γ : Type} (adm : X → Prop) (hOf : Γ → HIn → Dig)
    (stOf : Γ → X → Coins → St)
    (ω : Ω) (ps : List (Part (Θ := Θ) env)) (vs : List (SegV St)) (s : State)
    (g : Γ) (eqHash : env.hash ω = hOf g)
    (eqStmt : env.stmt ω = stOf g (env.input ω) (env.coins ω))
    (hx : adm (env.input ω))
    (hparts : List.Forall₂ (SegComplete adm hOf stOf) (ps.map Part.prover) vs)
    (bs : List Frame) (last : State)
    (h : (runTrace ω (ps.map Part.traced) s).outcome = .ok (bs, last)) :
    runSegs (env.hash ω) (env.stmt ω) (env.binding ω) vs bs s.1 s.2 = .ok last := by
  have hp := (outcome_eq_proveSegs ω ps s).symm.trans h
  rw [eqHash, eqStmt] at hp ⊢
  exact runSegs_of_proveSegs adm hOf stOf g (env.input ω) (env.coins ω) (env.binding ω)
    hx _ vs hparts s.1 s.2 bs last.1 last.2 hp

/-- The symbolic sites bound refusal of the original framed prover, on
the same adaptive start draw. Readiness is a separate premise at every
reached edge and must be produced by the concrete profile. -/
theorem proveSegs_refusal_le (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (ps : List (Part (Θ := Θ) env)) (start : Ω → State)
    (hb : ∀ e ∈ events ((ps.map Part.traced).map TracedSegment.erase),
      μ {ω | e.fires ω} ≤ e.term.bound θ) :
    μ {ω | Ready ω ((ps.map Part.traced).map TracedSegment.erase) (start ω) ∧
      proveSegs (env.hash ω) (env.stmt ω) (env.input ω) (env.coins ω) (env.binding ω)
        (ps.map Part.prover) (start ω).1 (start ω).2 = .error ()} ≤
      Budget.total (budget ((ps.map Part.traced).map TracedSegment.erase)) θ := by
  have he : {ω | Ready ω ((ps.map Part.traced).map TracedSegment.erase) (start ω) ∧
      proveSegs (env.hash ω) (env.stmt ω) (env.input ω) (env.coins ω) (env.binding ω)
        (ps.map Part.prover) (start ω).1 (start ω).2 = .error ()} =
      {ω | Ready ω ((ps.map Part.traced).map TracedSegment.erase) (start ω) ∧
        run ω ((ps.map Part.traced).map TracedSegment.erase) (start ω) = .error ()} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← runTrace_result_erase ω (ps.map Part.traced) (start ω),
      Trace.result, outcome_eq_proveSegs ω ps (start ω), frame_error_iff]
  rw [he]
  exact refusal_le_from μ θ _ start hb

/-! A finite honest framed run with an actual second-step refusal.
The successful draw exposes both bytes. The refusing draw keeps its first
frame internally, exposes no receipt, and contributes exactly mass 1/4
through the same framed refusal-bound theorem. -/

private def sampleEnv : Environment (Fin 4) Unit Unit (Fin 4) where
  hash _ _ := zeroDig
  stmt _ := ()
  input _ := ()
  coins ω := ω
  binding _ := zeroDig

private noncomputable def sampleEvent : RefusalEvent (Fin 4) ℕ where
  fires ω := ω = 1
  term := ⟨"second framed producer refuses", fun n => (n : ℝ≥0∞)⁻¹⟩

private def sampleFirst : Part (Θ := ℕ) sampleEnv where
  prover := ⟨fun _ _ _ _ _ _ cr t => .ok (fun _ => [7], cr, t)⟩
  ready _ _ := True
  events := []
  cover := by
    intro ω st _ err
    simp [Environment.step] at err

private noncomputable def sampleSecond : Part (Θ := ℕ) sampleEnv where
  prover := ⟨fun _ _ _ c _ _ cr t =>
    if c = 1 then .error () else .ok (fun _ => [11], cr, t)⟩
  ready _ _ := True
  events := [sampleEvent]
  cover := by
    intro ω st _ err
    by_cases h : ω = 1
    · exact ⟨sampleEvent, List.mem_cons_self, h⟩
    · simp [Environment.step, sampleEnv, h] at err

private def sampleStart : State :=
  (carry0, Tr.newKeyed (sampleEnv.hash 0) [] none)

private noncomputable def sampleParts : List (Part (Θ := ℕ) sampleEnv) :=
  [sampleFirst, sampleSecond]

private theorem sampleReady (ω : Fin 4) :
    Ready ω ((sampleParts.map Part.traced).map TracedSegment.erase) sampleStart := by
  simp [sampleParts, sampleFirst, sampleSecond, Ready, Part.traced, TracedSegment.erase]

private theorem sampleAccepts :
    (runTrace 0 (sampleParts.map Part.traced) sampleStart).outcome =
      .ok ([[7], [11]], sampleStart) := by
  simp [sampleParts, sampleFirst, sampleSecond, runTrace, Part.traced,
    Environment.step, Environment.frame, sampleEnv, Trace.outcome, Except.map]

private theorem sampleWorstCase :
    fixtureProb {ω | proveSegs (sampleEnv.hash ω) (sampleEnv.stmt ω) (sampleEnv.input ω)
      (sampleEnv.coins ω) (sampleEnv.binding ω) (sampleParts.map Part.prover)
      sampleStart.1 sampleStart.2 = .error ()} ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hb : ∀ e ∈ events ((sampleParts.map Part.traced).map TracedSegment.erase),
      fixtureProb {ω | e.fires ω} ≤ e.term.bound 4 := by
    intro e he
    simp [sampleParts, sampleFirst, sampleSecond, Part.traced, TracedSegment.erase, events] at he
    subst e
    exact (fixtureProb_singleton 1).le
  have h := proveSegs_refusal_le fixtureProb 4 sampleParts (fun _ => sampleStart) hb
  simp only [sampleReady, true_and] at h
  simpa [budget, sampleParts, sampleFirst, sampleSecond,
    Part.traced, TracedSegment.erase, events, sampleEvent] using h

/-- The positive and negative branches run real framed producers. The
negative branch reaches the second producer before it refuses and so
leaves one internal frame, while the public view default divulges none. -/
theorem sampleRefuses :
    let tr := runTrace 1 (sampleParts.map Part.traced) sampleStart
    tr.frames = [[7]] ∧ tr.publicView = .error () ∧
      fixtureProb {ω | (runTrace ω (sampleParts.map Part.traced) sampleStart).outcome =
        .error ()} = (4 : ℝ≥0∞)⁻¹ := by
  dsimp only
  have he : {ω | (runTrace ω (sampleParts.map Part.traced) sampleStart).outcome = .error ()} =
      {ω | ω = (1 : Fin 4)} := by
    ext ω
    by_cases h : ω = 1 <;>
      simp [sampleParts, sampleFirst, sampleSecond, runTrace, Part.traced,
        Environment.step, Environment.frame, sampleEnv, Trace.outcome, Except.map, h]
  rw [he, fixtureProb_singleton]
  simp [sampleParts, sampleFirst, sampleSecond, runTrace, Part.traced,
    Environment.step, Environment.frame, sampleEnv, Trace.frames, Trace.publicView,
    Trace.outcome, Except.map]

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises ω := Ready ω ((sampleParts.map Part.traced).map TracedSegment.erase) sampleStart
  honestAccepts ω := (runTrace ω (sampleParts.map Part.traced) sampleStart).outcome =
      .ok ([[7], [11]], sampleStart) ∧
    fixtureProb {q | proveSegs (sampleEnv.hash q) (sampleEnv.stmt q) (sampleEnv.input q)
      (sampleEnv.coins q) (sampleEnv.binding q) (sampleParts.map Part.prover)
      sampleStart.1 sampleStart.2 = .error ()} ≤ (4 : ℝ≥0∞)⁻¹

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 4), sampleReady 0, sampleAccepts, sampleWorstCase⟩

end ZK60.Lib.SegmentRun.Honest
