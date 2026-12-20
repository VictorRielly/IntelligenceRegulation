import TowerLaterShrink
import TowerFoldLoop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (advance foldRounds shrink)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord next_index slice_read spec_success)
open TowerFold (modelRound advance_refines roundView)
open alloc.vec (Vec)

def foldResult (r : core.result.Result (Vec field.Fp2 × field.Fp2 × Vec field.Fp2) later_rung.Refusal)
    (t : Transcript) : Option (List Fp2 × Fp2 × Tr × List Fp2) :=
  match r with
  | .Ok (point, target, coeff) => some (point.val.map toWord, toWord target, modelTr t, coeff.val.map toWord)
  | .Err _ => none

/-- The later round loop advances the scalar and folds the incoming coefficient slice at each challenge. -/
theorem fold_later_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (rounds : Slice (field.Fp2 × field.Fp2)) (target : field.Fp2) (input : Vec field.Fp2)
    (room : tr.counter.val + rounds.length ≤ U64.max) :
    ∃ result ending,
      later_rung.fold_later step hash tr rounds target input = ok (result, ending) ∧
      ending.counter.val ≤ tr.counter.val + rounds.length ∧
      foldResult result ending =
        foldRounds H (rounds.val.map modelRound) [] (toWord target) (modelTr tr) (input.val.map toWord) := by
  have go (remaining : Nat) : ∀ (start : Transcript) (aim : field.Fp2)
      (coeff point : Vec field.Fp2) (i : Usize),
      i.val + remaining = rounds.length → point.length = i.val →
      start.counter.val + remaining ≤ U64.max →
      ∃ result ending,
        later_rung.fold_later_loop step hash start rounds aim coeff point i = ok (result, ending) ∧
        ending.counter.val ≤ start.counter.val + remaining ∧
        foldResult result ending = foldRounds H ((rounds.val.drop i.val).map modelRound)
          (point.val.map toWord) (toWord aim) (modelTr start) (coeff.val.map toWord) := by
    induction remaining with
    | zero =>
      intro start aim coeff point i remainingEq _ _
      have stop : ¬ i < rounds.len := by change ¬ i.val < rounds.length; omega
      have empty : rounds.val.drop i.val = [] :=
        List.drop_eq_nil_of_le (by change rounds.length ≤ i.val; omega)
      refine ⟨.Ok (point, aim, coeff), start, ?_, by omega, by simp [foldResult, foldRounds, empty]⟩
      unfold later_rung.fold_later_loop
      rw [loop]
      simp [later_rung.fold_later_loop.body, stop]
    | succ remaining ih =>
      intro start aim coeff point i remainingEq pointSize reserve
      have active : i.val < rounds.length := by omega
      have live : i < rounds.len := active
      let row := rounds.val[i.val]
      have read : Slice.index_usize rounds i = ok row := slice_read rounds i active
      obtain ⟨decision, after, advanced, count, view⟩ :=
        advance_refines step hash H agrees start row.1 row.2 aim (by omega)
      have peel : rounds.val.drop i.val = row :: rounds.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      cases decision with
      | Err reason =>
        have refused : advance H (modelRound row) (toWord aim) (modelTr start) = none := view.symm
        refine ⟨.Err .Fold, after, ?_, by omega, by simp [peel, foldResult, foldRounds, refused]⟩
        generalize row = message at read advanced
        obtain ⟨constant, quadratic⟩ := message
        unfold later_rung.fold_later_loop
        rw [loop]
        simp [later_rung.fold_later_loop.body, live, read, advanced]
      | Ok pair =>
        obtain ⟨x, next⟩ := pair
        have modelAdvance : advance H (modelRound row) (toWord aim) (modelTr start) =
            some (toWord x, toWord next, modelTr after) := view.symm
        obtain ⟨newCoeff, coeffRan, _, coeffView⟩ := shrink_refines coeff.deref x
        have piece : newCoeff.val.map toWord = shrink (coeff.val.map toWord) (toWord x) := by
          simpa only [Vec.deref, Slice.from_val] using coeffView
        have roomForPoint : point.length < Usize.max := by
          have limit : rounds.length ≤ Usize.max := rounds.length_ineq
          omega
        obtain ⟨extended, pushed, pushedView⟩ := spec_success (Vec.push_spec point x roomForPoint)
        obtain ⟨j, increment, jVal⟩ := next_index i rounds.length active rounds.length_ineq
        have more : extended.length = j.val := by simp [Vec.length, pushedView, pointSize, jVal]
        obtain ⟨result, ending, finished, finishCount, finishView⟩ :=
          ih after next newCoeff extended j (by omega) more (by omega)
        refine ⟨result, ending, ?_, by omega, ?_⟩
        · have body : later_rung.fold_later_loop.body step hash rounds start aim coeff point i =
              ok (cont (after, next, newCoeff, extended, j)) := by
            generalize row = message at read advanced
            obtain ⟨constant, quadratic⟩ := message
            simp [later_rung.fold_later_loop.body, live, read, advanced, coeffRan, pushed, increment]
          unfold later_rung.fold_later_loop
          rw [loop]
          simp only [body, bind_ok]
          exact finished
        · rw [finishView, peel, List.map_cons, foldRounds, modelAdvance, jVal, pushedView, List.map_append,
            List.map_singleton, piece]
  let empty := Vec.with_capacity field.Fp2 rounds.len
  obtain ⟨result, ending, ran, count, view⟩ := go rounds.length tr target input empty 0#usize (by simp) rfl room
  refine ⟨result, ending, ran, count, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, show empty.val = [] from rfl, List.map_nil] using view

#print axioms fold_later_refines

end TowerLater
