/-
The shared query-log model of the honest prover, part 27: the driver (the J8 interface).

* `schedStepOC` (`ScheduledTrace.scheduledPart c`'s step: the cursor test, then the part's step with the cursor
  advanced) and `schedStepOC_run`;
* `runTraceOC` (`Trace.runTrace` over a list of step computations) with **`runTraceOC_run`**: its run is
  `runTrace` whenever the steps' runs are the parts' steps, pointwise (`List.Forall₂`);
* `planStepOC` (`LeafRuleRun.planStepR lr`: the IN-C, block and OUT-C emitters by queries, with the refusal string
  erased) and **`driveOC`** with **`driveOC_run`**: `driveOC` runs to `LeafRuleRun.driveR lr P L ω start` whenever the
  three emitter computations' runs are the spine's emitters at `P` (premises `hIn`, `hBlk`, `hOut`, discharged by
  `QLEmit.emitJInOC_run`, `QLEmit.emitBlockOC_run` and the OUT-C emitter).

The per-cursor prefix interface (J8): `driveOC` is `runTraceOC` over the 28 scheduled steps (`orderedCursors`), so the
log of the run is the concatenation of the steps' logs in cursor order (`runTraceOC_queries_cons`: the first step's
log, then on `.ok` the rest's log from its successor state).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a scheduled step at a state whose cursor differs refuses with no query
(`ncSched_wrong`), and the empty step list ends at its start with no query (`ncTrace_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmit
import ZK60Formal.Lib.SegmentRun.JHonest.ScheduledTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLDrive

open ZK60 ZK60.Exec ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ScheduledTrace (scheduledPart scheduledParts)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (ite_congr')
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR partR driveR LocalReadyR emitJInR emitBlockR emitJOutR)

/-! ## 1. Scheduled steps and the trace -/

section Trace

variable {L : ℕ} {Ω Owner Θ : Type}

/-- **The scheduled step at cursor `c` by queries.** -/
def schedStepOC (c : Cursor) (stepOC : State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))
    (st : State Owner) : OC (QB L) Dig (Except Unit (State Owner × Frame)) :=
  if st.cursor = c then (stepOC st).bind fun r => .ret (r.map fun p => ({ p.1 with cursor := c.next }, p.2))
  else .ret (.error ())

theorem schedStepOC_run (G : QB L → Dig) (c : Cursor)
    (stepOC : State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))
    (part : TracedSegment Ω (State Owner) Frame Θ) (ω : Ω) (hs : ∀ st, (stepOC st).run G = part.step ω st)
    (st : State Owner) : (schedStepOC c stepOC st).run G = (scheduledPart c part).step ω st := by
  unfold schedStepOC scheduledPart
  dsimp only
  rw [apply_ite (OC.run G)]
  refine ite_congr' rfl (fun _ => ?_) fun _ => rfl
  rw [OC.run_bind, hs]
  rfl

/-- **The trace by queries**: each step, then on `.ok` the rest from its successor. -/
def runTraceOC : List (State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame))) → State Owner →
    OC (QB L) Dig (Trace (State Owner) Frame)
  | [], s => .ret (.done s)
  | a :: as, s => (a s).bind fun r => match r with
    | .error _ => .ret (.refused s)
    | .ok (t, f) => (runTraceOC as t).bind fun tr => .ret (.next s f tr)

/-- **The trace's run is `runTrace`** when the steps' runs are the parts' steps. -/
theorem runTraceOC_run (G : QB L → Dig) (ω : Ω) :
    ∀ (steps : List (State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame))))
      (parts : List (TracedSegment Ω (State Owner) Frame Θ)),
      List.Forall₂ (fun a p => ∀ st, (a st).run G = TracedSegment.step p ω st) steps parts →
      ∀ s, (runTraceOC steps s).run G = runTrace ω parts s
  | [], [], _, s => rfl
  | a :: as, p :: ps, .cons h hs, s => by
    rw [runTraceOC, OC.run_bind, h s, runTrace]
    cases p.step ω s with
    | error e => rfl
    | ok r =>
      obtain ⟨t, f⟩ := r
      show (OC.bind _ _).run G = _
      rw [OC.run_bind, runTraceOC_run G ω as ps hs t]
      rfl

/-- **The trace's log** (J8's per-cursor prefixes): the first step's log, then on `.ok` the rest's log from the
successor state. -/
theorem runTraceOC_queries_cons (G : QB L → Dig)
    (a : State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))
    (as : List (State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame)))) (s : State Owner) :
    OC.queries G (runTraceOC (a :: as) s) = OC.queries G (a s) ++ (match (a s).run G with
      | .error _ => []
      | .ok (t, _) => OC.queries G (runTraceOC as t)) := by
  rw [runTraceOC, OC.queries_bind]
  congr 1
  cases (a s).run G with
  | error e => rfl
  | ok r =>
    obtain ⟨t, f⟩ := r
    show OC.queries G (OC.bind _ _) = _
    rw [OC.queries_bind, queries_ret, List.append_nil]

end Trace

/-! ## 2. The plan's step and the driver -/

section Drive

variable {lr : LeafRule} {L : ℕ} {Ω Source Wide Θ : Type}

/-- **`planStepR lr` by queries**, at the three emitter computations. -/
def planStepOC (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (c : Cursor) (ω : Ω) (s : WireRun.RunState Source) :
    OC (QB L) Dig (Except Unit (WireRun.RunState Source × Frame)) :=
  match c with
  | .inC => (emitIn ω s).bind fun r => .ret (r.mapError fun _ => ())
  | .block k => (emitBlk ω k s).bind fun r => .ret (r.mapError fun _ => ())
  | .outC => (emitOut ω s).bind fun r =>
    .ret ((r.map fun (out : Bookends.FinalOut Source Wide) => (out.state, out.frame)).mapError fun _ => ())
  | .done => .ret (.error ())

theorem planStepOC_run (G : QB L → Dig) (P : WireRun.Plan Ω Source Wide)
    (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (hIn : ∀ ω s, (emitIn ω s).run G = emitJInR lr P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s)
    (hBlk : ∀ ω k s, (emitBlk ω k s).run G
      = emitBlockR lr P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s)
    (hOut : ∀ ω s, (emitOut ω s).run G = emitJOutR lr P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
      P.evalClaims (P.attach ω) (P.makeOut ω) s)
    (c : Cursor) (ω : Ω) (s : WireRun.RunState Source) :
    (planStepOC emitIn emitBlk emitOut c ω s).run G = planStepR lr P c ω s := by
  unfold planStepOC planStepR
  cases c with
  | inC => rw [OC.run_bind, hIn]; rfl
  | block k => rw [OC.run_bind, hBlk]; rfl
  | outC => rw [OC.run_bind, hOut]; rfl
  | done => rfl

/-- **The driver by queries**: the 28 scheduled steps in cursor order. -/
def driveOC (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (ω : Ω) (start : WireRun.RunState Source) : OC (QB L) Dig (Trace (WireRun.RunState Source) Frame) :=
  runTraceOC (orderedCursors.map fun c => schedStepOC c (planStepOC emitIn emitBlk emitOut c ω)) start

/-- **The driver's run is `driveR lr P L ω start`** whenever the emitter computations' runs are the spine's
emitters at `P`. -/
theorem driveOC_run (G : QB L → Dig) (P : WireRun.Plan Ω Source Wide) (Lr : ∀ c, LocalReadyR lr Θ P c)
    (emitIn : Ω → State (Bookends.Owner Source) →
      OC (QB L) Dig (Except String (State (Bookends.Owner Source) × Frame)))
    (emitBlk : Ω → Fin blocks → WireRun.RunState Source →
      OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)))
    (emitOut : Ω → WireRun.RunState Source → OC (QB L) Dig (Except String (Bookends.FinalOut Source Wide)))
    (hIn : ∀ ω s, (emitIn ω s).run G = emitJInR lr P.H P.stmtD P.tag P.inGeom (P.makeIn ω) s)
    (hBlk : ∀ ω k s, (emitBlk ω k s).run G
      = emitBlockR lr P.H P.tag P.blockDigest P.blockGeom P.blockRev2 (P.makeBlock ω) k s)
    (hOut : ∀ ω s, (emitOut ω s).run G = emitJOutR lr P.H P.tag P.outGeom OutWire.shield3bOutJointGeo
      P.evalClaims (P.attach ω) (P.makeOut ω) s)
    (ω : Ω) (start : WireRun.RunState Source) :
    (driveOC emitIn emitBlk emitOut ω start).run G = driveR lr P Lr ω start := by
  unfold driveOC driveR scheduledParts
  refine runTraceOC_run G ω _ _ ?_ start
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun c _ st => ?_
  exact schedStepOC_run G c _ (partR lr P c (Lr c)) ω
    (fun s => planStepOC_run G P emitIn emitBlk emitOut hIn hBlk hOut c ω s) st

end Drive

/-! ## 3. Non-vacuity -/

section NonVac

variable {L : ℕ} {Owner : Type}

/-- **Failure fixture**: a scheduled step at a state whose cursor differs refuses with no query. -/
theorem ncSched_wrong (stepOC : State Owner → OC (QB L) Dig (Except Unit (State Owner × Frame))) (st : State Owner)
    (h : st.cursor ≠ .inC) : schedStepOC .inC stepOC st = .ret (.error ()) := by
  unfold schedStepOC
  exact ite_eq_right h

/-- **Fixture**: the empty step list ends at its start with no query. -/
theorem ncTrace_nil (s : State Owner) : runTraceOC (L := L) [] s = .ret (.done s) := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Cursor
  premises c := c = .outC
  honestAccepts c := (∀ (stepOC : State Unit → OC (QB 64) Dig (Except Unit (State Unit × Frame))) (st : State Unit),
      st.cursor = c → schedStepOC .inC stepOC st = .ret (.error ()))
    ∧ ∀ s : State Unit, runTraceOC (L := 64) [] s = .ret (.done s)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨.outC, rfl, fun stepOC st hst => ncSched_wrong stepOC st (by rw [hst]; decide), fun s => ncTrace_nil s⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLDrive
