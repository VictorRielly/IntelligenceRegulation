import TowerWirePairedModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success next_index slice_read)
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

theorem paired_loop_refines (aShape hShape : tower_read.Columns) (positions : Slice Usize)
    (aDepth : aShape.depth.val ≤ 30) (hDepth : hShape.depth.val ≤ 30)
    (remaining : Nat) (a h : Slice U8) (out : alloc.vec.Vec tower_first.OldColumn) (i : Usize)
    (distance : i.val + remaining = positions.val.length) (size : out.val.length = i.val) :
    ∃ result, tower_first.paired_loop aShape hShape positions a h out i = ok result ∧
      pairedView result = prependPaired (out.val.map oldColumnOf)
        (pairedModel (colsOf aShape) (colsOf hShape) ((positions.val.drop i.val).map UScalar.val)
          (toExecBytes a.val) (toExecBytes h.val)) := by
  let body := fun state : Slice U8 × Slice U8 × alloc.vec.Vec tower_first.OldColumn × Usize =>
    tower_first.paired_loop.body aShape hShape positions state.1 state.2.1 state.2.2.1 state.2.2.2
  induction remaining generalizing a h out i with
  | zero =>
    have ended : i.val = positions.val.length := by omega
    have stop : ¬ i < positions.len := by change ¬ i.val < positions.val.length; omega
    refine ⟨.Ok (out, a, h), ?_, ?_⟩
    · change loop body (a, h, out, i) = _
      have step : body (a, h, out, i) = ok (done (.Ok (out, a, h))) := by
        simp only [body, tower_first.paired_loop.body, stop, ↓reduceIte]
      rw [loop, step, bind_ok]
    · simp only [pairedView, observe, ended, List.drop_length, List.map_nil,
        pairedModel, prependPaired, List.append_nil]
  | succ remaining ih =>
    have inside : i.val < positions.val.length := by omega
    have more : i < positions.len := inside
    let wanted := positions.val[i.val]'inside
    have wantedRun : Slice.index_usize positions i = ok wanted := slice_read positions i inside
    obtain ⟨aOut, aRun, aModel⟩ := record_refines aShape wanted aDepth a
    simp only [wanted] at aModel
    cases aOut with
    | Err reason =>
      refine ⟨.Err reason, ?_, ?_⟩
      · change loop body (a, h, out, i) = _
        have step : body (a, h, out, i) = ok (done (.Err reason)) := by
          simp only [body, tower_first.paired_loop.body, more, ↓reduceIte, wantedRun, aRun,
            bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        rw [loop, step, bind_ok]
      · rw [List.drop_eq_getElem_cons inside, List.map_cons, pairedModel]
        dsimp only
        rw [← aModel]
        rfl
    | Ok pair =>
      rcases pair with ⟨aColumn, aRest⟩
      obtain ⟨hOut, hRun, hModel⟩ := record_refines hShape wanted hDepth h
      simp only [wanted] at hModel
      cases hOut with
      | Err reason =>
        refine ⟨.Err reason, ?_, ?_⟩
        · change loop body (a, h, out, i) = _
          have step : body (a, h, out, i) = ok (done (.Err reason)) := by
            simp only [body, tower_first.paired_loop.body, more, ↓reduceIte, wantedRun, aRun,
              hRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
          rw [loop, step, bind_ok]
        · rw [List.drop_eq_getElem_cons inside, List.map_cons, pairedModel]
          dsimp only
          rw [← aModel]
          simp only [readView, observe, Bind.bind, Option.bind]
          rw [← hModel]
          rfl
      | Ok pair =>
        rcases pair with ⟨hColumn, hRest⟩
        let column : tower_first.OldColumn := ⟨wanted, aColumn, hColumn⟩
        have room : out.val.length < Usize.max := by
          have bound := positions.length_ineq
          omega
        obtain ⟨next, pushed, nextValues⟩ := spec_success (alloc.vec.Vec.push_spec out column room)
        dsimp only [column] at pushed
        obtain ⟨j, inc, moved⟩ := next_index i positions.val.length inside positions.length_ineq
        have nextSize : next.val.length = j.val := by
          simp only [nextValues, List.length_append, List.length_singleton, size, moved]
        obtain ⟨result, ran, same⟩ := ih aRest hRest next j (by omega) nextSize
        refine ⟨result, ?_, ?_⟩
        · change loop body (a, h, out, i) = _
          have step : body (a, h, out, i) = ok (cont (aRest, hRest, next, j)) := by
            simp only [body, tower_first.paired_loop.body, more, ↓reduceIte, wantedRun, aRun,
              hRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
              pushed, inc]
          rw [loop, step, bind_ok]
          exact ran
        · rw [same, nextValues, moved]
          rw [List.drop_eq_getElem_cons inside, List.map_cons, pairedModel]
          dsimp only
          rw [← aModel]
          simp only [readView, observe, Bind.bind, Option.bind]
          rw [← hModel]
          simp only [readView, observe, Bind.bind, Option.bind, List.map_append, List.map_singleton]
          simpa only [column, oldColumnOf, wanted, Bind.bind, Option.bind] using
            prependPaired_cons (out.val.map oldColumnOf) (oldColumnOf column)
              (pairedModel (colsOf aShape) (colsOf hShape)
                ((positions.val.drop (i.val + 1)).map UScalar.val)
                (toExecBytes aRest.val) (toExecBytes hRest.val))

theorem paired_refines (aShape hShape : tower_read.Columns) (positions : Slice Usize)
    (aDepth : aShape.depth.val ≤ 30) (hDepth : hShape.depth.val ≤ 30) (a h : Slice U8) :
    ∃ result, tower_first.paired aShape hShape positions a h = ok result ∧
      pairedView result = pairedModel (colsOf aShape) (colsOf hShape) (positions.val.map UScalar.val)
        (toExecBytes a.val) (toExecBytes h.val) := by
  obtain ⟨result, ran, same⟩ := paired_loop_refines aShape hShape positions aDepth hDepth positions.val.length
    a h (alloc.vec.Vec.new tower_first.OldColumn) 0#usize (by simp) (by rfl)
  refine ⟨result, ran, ?_⟩
  simpa only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.drop_zero,
    show (0#usize).val = 0 from rfl, prependPaired_nil] using same

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.paired_loop_refines
#print axioms SlotVerify.TowerWire.paired_refines
