import TowerFoldRound
import TowerFoldModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerFold

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (advance foldRounds shrink)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord next_index slice_read)
open alloc.vec (Vec)

def modelRound (r : field.Fp2 × field.Fp2) : Fp2 × Fp2 :=
  (toWord r.1, toWord r.2)

def roundsView (r : core.result.Result (Vec field.Fp2 × field.Fp2) first_fold.Refusal)
    (tr : Transcript) : Option (List Fp2 × Fp2 × Tr × List Fp2) :=
  match r with
  | .Ok (point, target) => some (point.val.map toWord, toWord target, modelTr tr, [])
  | .Err _ => none

theorem replay_rounds_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (rounds : Slice (field.Fp2 × field.Fp2)) (target : field.Fp2)
    (room : tr.counter.val + rounds.length ≤ U64.max) :
    ∃ result ending,
      first_fold.replay_rounds step hash tr rounds target = ok (result, ending) ∧
      ending.counter.val ≤ tr.counter.val + rounds.length ∧
      roundsView result ending = foldRounds H (rounds.val.map modelRound) [] (toWord target) (modelTr tr) [] := by
  have go (remaining : Nat) : ∀ (start : Transcript) (aim : field.Fp2) (point : Vec field.Fp2) (i : Usize),
      i.val + remaining = rounds.length → point.length = i.val →
      start.counter.val + remaining ≤ U64.max →
      ∃ result ending,
        first_fold.replay_rounds_loop step hash start rounds aim point i = ok (result, ending) ∧
        ending.counter.val ≤ start.counter.val + remaining ∧
        roundsView result ending = foldRounds H ((rounds.val.drop i.val).map modelRound)
          (point.val.map toWord) (toWord aim) (modelTr start) [] := by
    induction remaining with
    | zero =>
      intro start aim point i count _ _
      have stop : ¬ i < rounds.len := by
        change ¬ i.val < rounds.length
        omega
      have empty : rounds.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using count.ge)
      refine ⟨.Ok (point, aim), start, ?_, by omega, by simp [roundsView, foldRounds, empty]⟩
      unfold first_fold.replay_rounds_loop
      rw [loop]
      simp [first_fold.replay_rounds_loop.body, stop]
    | succ remaining ih =>
      intro start aim point i count pointCount reserve
      have active : i.val < rounds.length := by omega
      have live : i < rounds.len := active
      let row := rounds.val[i.val]
      have read : Slice.index_usize rounds i = ok row := slice_read rounds i active
      obtain ⟨out, after, execRound, ctrLimit, modelAdvance⟩ :=
        advance_refines step hash H agrees start row.1 row.2 aim (by omega)
      have rows : rounds.val.drop i.val = row :: rounds.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      cases out with
      | Err error =>
        have stopped : advance H (modelRound row) (toWord aim) (modelTr start) = none :=
          modelAdvance.symm
        refine ⟨.Err error, after, ?_, by omega, ?_⟩
        · generalize row = msg at read execRound
          obtain ⟨constant, quadratic⟩ := msg
          unfold first_fold.replay_rounds_loop
          rw [loop]
          simp [first_fold.replay_rounds_loop.body, live, read, execRound,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · simp [rows, foldRounds, stopped, roundsView]
      | Ok pair =>
        obtain ⟨x, next⟩ := pair
        have stepped : advance H (modelRound row) (toWord aim) (modelTr start) =
            some (toWord x, toWord next, modelTr after) := modelAdvance.symm
        have available : point.length < Usize.max := by
          have bound : rounds.length ≤ Usize.max := rounds.length_ineq
          omega
        obtain ⟨appended, pushed, newContent⟩ := SlotVerify.spec_success (Vec.push_spec point x available)
        obtain ⟨j, increment, jVal⟩ := next_index i rounds.length active rounds.length_ineq
        have size : appended.length = j.val := by
          simp [Vec.length, newContent, pointCount, jVal]
        obtain ⟨result, ending, exec, ctr, modeled⟩ :=
          ih after next appended j (by omega) size (by omega)
        refine ⟨result, ending, ?_, by omega, ?_⟩
        · have body : first_fold.replay_rounds_loop.body step hash rounds start aim point i =
              ok (cont (after, next, appended, j)) := by
            generalize row = msg at read execRound
            obtain ⟨constant, quadratic⟩ := msg
            simp [first_fold.replay_rounds_loop.body, live, read, execRound, pushed, increment,
              core.result.Result.Insts.CoreOpsTry.branch]
          unfold first_fold.replay_rounds_loop
          rw [loop]
          simp only [body, bind_ok]
          exact exec
        · rw [modeled, rows, List.map_cons, foldRounds, stepped, jVal]
          simp [newContent, shrink]
  let empty := Vec.with_capacity field.Fp2 rounds.len
  obtain ⟨result, ending, run, ctr, modeled⟩ := go rounds.length tr target empty 0#usize (by simp) rfl room
  refine ⟨result, ending, ?_, ctr, ?_⟩
  · exact run
  · have emptyVal : empty.val = [] := rfl
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, emptyVal, List.map_nil] using modeled

#print axioms replay_rounds_refines

end TowerFold
