/-
Order b2 (foundation) of the J8 lane record (FINDING 12 ruling (a)): **the canonical trace state of the corrected
leaf-rule plan**, the base the per-cursor site extractors at rule `lr` read (twins of
`InstalledCover28Base.traceStateFrom` / `traceStateAt` / `traceStateAt_of_traceReachable` /
`traceStateAt_inC_of_start`, and of `cfgAlgs` / `inInstanceV` / `outInstanceV`).

* `traceStateFromRC`, **`traceStateAtRC`**: the state the corrected plan `shieldPlanRC lr P` reaches at cursor `c` from
  `RefusalFrameRJ.startOfRC lr P s t0`, by re-running `planStepR lr` along the ordered cursors;
* **`traceStateAtRC_of_traceReachable`**: every `TraceReachableRC` state (cursor not `.done`) is that state;
* **`traceStateAtRC_inC_of_start`**: at a sample with `JointCoinsOk`, the IN-C state exists
  (`CensusReadyRJ.startOfRC_total`);
* `cfgAlgsRC`, `inInstanceVR`, `outInstanceVR`: the corrected producer's algorithms at `shieldConfigR lr P` and its
  stage verifiers.

The proofs are the originals' with `NativeWiring.shieldPlan P`'s step replaced by `planStepR lr (shieldPlanRC lr P)`;
the leaf-free cursor-order facts of `InstalledCover28Base` are used as they are (`open private`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on the empty cursor list the trace state is absent, and on a list headed
by the target cursor it is the start state (failure control: a list not containing the target, at the `.done` step,
gives none).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.TraceStateRJ

open ZK60.Exec ZK60.Exec.StageV ZK60.J
open JRunInterface (Cursor Frame)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (startOfRC TraceReachableRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private orderedCursors_split_pair from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

variable (lr : LeafRule)

/-- The state the corrected plan reaches at cursor `c`, re-running `planStepR lr` along `cs` from `st`. -/
noncomputable def traceStateFromRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    List Cursor → WireRun.RunState ProverTower.Committed → Cursor →
      Option (WireRun.RunState ProverTower.Committed)
  | [], _, _ => none
  | c' :: cs, st, c =>
    if c' = c then some st
    else
      match planStepR lr (shieldPlanRC lr P) c' s st with
      | .ok (st', _) => traceStateFromRC P s cs st' c
      | .error () => none

/-- **The canonical state of the corrected plan at cursor `c`** from `startOfRC lr P s t0`. -/
noncomputable def traceStateAtRC (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (c : Cursor) : Option (WireRun.RunState ProverTower.Committed) :=
  match startOfRC lr P s t0 with
  | none => none
  | some st0 => traceStateFromRC lr P s JRunInterface.orderedCursors st0 c

theorem traceStateFromRC_step_next (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    ∀ (pfx rest : List Cursor) (c₁ c₂ : Cursor)
      (stA st₁ st₂ : WireRun.RunState ProverTower.Committed) (f : Frame),
      c₁ ∉ pfx → c₂ ∉ pfx → c₁ ≠ c₂ →
      planStepR lr (shieldPlanRC lr P) c₁ s st₁ = .ok (st₂, f) →
      traceStateFromRC lr P s (pfx ++ c₁ :: c₂ :: rest) stA c₁ = some st₁ →
      traceStateFromRC lr P s (pfx ++ c₁ :: c₂ :: rest) stA c₂ = some st₂ := by
  intro pfx
  induction pfx with
  | nil =>
    intro rest c₁ c₂ stA st₁ st₂ f _ _ hne hstep hfrom
    simp only [List.nil_append, traceStateFromRC, ↓reduceIte] at hfrom
    have hstEq : stA = st₁ := Option.some.inj hfrom
    subst hstEq
    simp only [List.nil_append, traceStateFromRC, ite_eq_right hne, hstep, ↓reduceIte]
  | cons hd tl ih =>
    intro rest c₁ c₂ stA st₁ st₂ f hnin₁ hnin₂ hne hstep hfrom
    have hhd₁ : hd ≠ c₁ := fun h => hnin₁ (by simp [h])
    have hhd₂ : hd ≠ c₂ := fun h => hnin₂ (by simp [h])
    have hnin₁' : c₁ ∉ tl := fun h => hnin₁ (by simp [h])
    have hnin₂' : c₂ ∉ tl := fun h => hnin₂ (by simp [h])
    simp only [List.cons_append, traceStateFromRC, ite_eq_right hhd₁] at hfrom
    simp only [List.cons_append, traceStateFromRC, ite_eq_right hhd₂]
    cases hst : planStepR lr (shieldPlanRC lr P) hd s stA with
    | error e => rw [hst] at hfrom; cases hfrom
    | ok p =>
      rw [hst] at hfrom
      exact ih rest c₁ c₂ p.1 st₁ st₂ f hnin₁' hnin₂' hne hstep hfrom

/-- **Every `TraceReachableRC` state (cursor not `.done`) is the canonical state** `traceStateAtRC`. -/
theorem traceStateAtRC_of_traceReachable {P : NativeWiring.ShieldInstance} {s : NativeWiring.NativeSample}
    {t0 : Tr} : ∀ {c : Cursor} {st : WireRun.RunState ProverTower.Committed},
    c ≠ .done → TraceReachableRC lr P s t0 c st → traceStateAtRC lr P s t0 c = some st := by
  have hRec : ∀ {c : Cursor} {st : WireRun.RunState ProverTower.Committed},
      TraceReachableRC lr P s t0 c st →
      ∃ st0, startOfRC lr P s t0 = some st0 ∧
        (c ≠ .done → traceStateFromRC lr P s JRunInterface.orderedCursors st0 c = some st) := by
    intro c st htr
    induction htr with
    | @start st0 hst0 =>
      refine ⟨st0, hst0, fun _ => ?_⟩
      change traceStateFromRC lr P s (.inC :: _) st0 .inC = some st0
      simp [traceStateFromRC]
    | @step c₁ c₂ st₁ st₂ f hne₁ hcEq htr₁ hstep₁ ih =>
      obtain ⟨st0, hst0, hfrom₁⟩ := ih
      refine ⟨st0, hst0, fun hne₂ => ?_⟩
      subst hcEq
      obtain ⟨heq, hnin₁, hnin₂, hne⟩ := orderedCursors_split_pair c₁ hne₁ hne₂
      rw [heq]
      exact traceStateFromRC_step_next lr P s _ _ c₁ c₁.next st0 st₁ st₂ f hnin₁ hnin₂ hne hstep₁
        (by rw [← heq]; exact hfrom₁ hne₁)
  intro c st hne htr
  obtain ⟨st0, hst0, hfrom⟩ := hRec htr
  unfold traceStateAtRC
  rw [hst0]
  exact hfrom hne

/-- At a sample with `JointCoinsOk`, the corrected plan's IN-C state exists and is its start. -/
theorem traceStateAtRC_inC_of_start {P : NativeWiring.ShieldInstance} {s : NativeWiring.NativeSample}
    {t0 : Tr} (hcoins : JointCoinsOk s) :
    ∃ st0, startOfRC lr P s t0 = some st0 ∧ traceStateAtRC lr P s t0 .inC = some st0 := by
  obtain ⟨st0, hst0, -⟩ := CensusReadyRJ.startOfRC_total lr P s t0 hcoins
  exact ⟨st0, hst0, traceStateAtRC_of_traceReachable lr (by decide) (TraceReachableRC.start hst0)⟩

/-! ## The corrected producer's algorithms and stage verifiers -/

/-- The corrected producer's algorithms (those `shieldPlanRC lr P` runs). -/
noncomputable def cfgAlgsRC (P : NativeWiring.ShieldInstance) :=
  algorithmsR lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij

/-- The corrected producer's IN-C verifier record. -/
noncomputable def inInstanceVR (P : NativeWiring.ShieldInstance) : IncV := (cfgAlgsRC lr P).input

/-- The corrected producer's OUT-C verifier record. -/
noncomputable def outInstanceVR (P : NativeWiring.ShieldInstance) : OutcV := (cfgAlgsRC lr P).output

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a cursor list; premise: it is `[.inC]`; conclusion: at every rule, instance, sample and
start the trace state at `.inC` is the start state, and (failure control) at `.outC` there is none (the list does not
reach it, and the empty list gives none). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Cursor
  premises cs := cs = [.inC]
  honestAccepts cs := ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed),
    traceStateFromRC lr P s cs st .inC = some st ∧ traceStateFromRC lr P s [] st .outC = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[.inC], rfl, fun lr P s st => ⟨by simp [traceStateFromRC], rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.TraceStateRJ
