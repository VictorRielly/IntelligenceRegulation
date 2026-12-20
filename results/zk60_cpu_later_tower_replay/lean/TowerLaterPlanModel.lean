import TowerLaterGeometryExec
import TowerLaterFoldSizes

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 155000

namespace TowerLater

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (Trans Batch LaterP canon drawField laterT0 padded foldRounds)
open SlotVerify (modelTr)
open SlotIrEval (toWord)

def laterPlanResult (result : core.result.Result later_rung.PlannedLater later_rung.Refusal) : Option LaterSchedule :=
  match result with
  | .Err _ => none
  | .Ok plan =>
    some (toWord plan.epsilon, plan.point.val.map toWord, toWord plan.target, plan.folded.val.map toWord,
      plan.positions.val.map UScalar.val, modelTr plan.tr)

def laterEpsilon (H : HIn → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Option (Fp2 × Tr) := do
  guard (canon p.fold.maskSum = true)
  drawField H (laterT0 H T root b p) b.allowZero

def laterPreparedWeights (source : ZK60.B6b.TowerExec.Shp) (b : Batch) : Option (List Fp2) := do
  guard (b.weights.length = source.rows * source.width)
  some (padded source b.weights)

def finishSchedule (H : HIn → Dig) (T : Trans) (root : Dig) (eps : Fp2)
    (folded : List Fp2 × Fp2 × Tr × List Fp2) : Option LaterSchedule := do
  let (point, target, ending, coeff) := folded
  let (positions, ending) ← (ending.absorb H (ascii "b6b-later-bind-next-before-old-positions") root.toList).challengeIndices H T.src.checks T.src.domain
  some (eps, point, target, coeff, positions, ending)

def scheduleAfterDraw (H : HIn → Dig) (T : Trans) (b : Batch) (p : LaterP) (eps : Fp2) (t : Tr) :
    Option LaterSchedule := do
  let words ← laterPreparedWeights T.src b
  let folded ← foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t words
  finishSchedule H T p.nextRoot eps folded

theorem later_schedule_factor (H : HIn → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    laterSchedule H T root b p = (do
      guard (laterGeometry T b p)
      let (eps, t) ← laterEpsilon H T root b p
      scheduleAfterDraw H T b p eps t) := by
  by_cases rounds : p.fold.rounds.length = T.src.rowVars <;>
  by_cases width : b.width = T.src.width <;>
  by_cases rows : b.rows = T.src.rows <;>
    simp [laterSchedule, laterGeometry, guard, rounds, width, rows, laterEpsilon, scheduleAfterDraw,
      laterPreparedWeights, finishSchedule, Option.bind_eq_bind, Option.bind_assoc]

theorem schedule_positions_factor (H : HIn → Dig) (T : Trans) (root : Dig) (eps : Fp2)
    (point : List Fp2) (target : Fp2) (t : Tr) (coeff : List Fp2) :
    finishSchedule H T root eps (point, target, t, coeff) =
      ((t.absorb H (ascii "b6b-later-bind-next-before-old-positions") root.toList).challengeIndices H T.src.checks T.src.domain).map
        (fun (positions, ending) => (eps, point, target, coeff, positions, ending)) := by
  simp only [finishSchedule, Option.bind_eq_bind]
  generalize h : (t.absorb H (ascii "b6b-later-bind-next-before-old-positions") root.toList).challengeIndices
    H T.src.checks T.src.domain = query
  cases query <;> rfl

#print axioms later_schedule_factor
#print axioms schedule_positions_factor

end TowerLater
