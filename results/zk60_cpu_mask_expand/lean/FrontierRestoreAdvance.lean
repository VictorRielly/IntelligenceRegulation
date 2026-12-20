import FrontierRestoreBounds

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)
open FrontierTables
open FrontierInitial (RecordsSized)
open D102.TranscriptBridge (toExecBytes toExecBytes_length)
open private Records Nodes from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem restore_body_advance (count rows : Nat) (depth : Usize) (positions : Slice Usize)
    (records : Slice NativeRecord) (nodes : Slice NativeNode) (modelRecords : Records) (tree : Nodes)
    (recordsSame : RecordsMatch (records.val.map recordView) modelRecords)
    (nodesSame : NodesMatch (nodes.val.map nodeView) tree)
    (sized : RecordsSized (8 * rows + 32) modelRecords)
    (room : positions.val.length * recordWidth rows depth.val ≤ Usize.max)
    (index : Nat) (state : RestoreState) (bytes : List UInt8)
    (within : index < positions.val.length) (valid : RestoreInv (recordWidth rows depth.val) index state bytes) :
    (∃ error, frontier_expand.restore_loop.body depth positions records nodes state.1 state.2 =
        ok (done (.Err error)) ∧
      restoreStep ⟨count, rows, depth.val⟩ modelRecords tree bytes positions.val[index].val =
        .error (FrontierRead.message error)) ∨
    (∃ next newBytes, frontier_expand.restore_loop.body depth positions records nodes state.1 state.2 =
        ok (cont next) ∧
      restoreStep ⟨count, rows, depth.val⟩ modelRecords tree bytes positions.val[index].val = .ok newBytes ∧
      RestoreInv (recordWidth rows depth.val) (index + 1) next newBytes) := by
  rcases valid with ⟨indexEq, bytesEq, sizeEq⟩
  let position := positions.val[index]
  have inside : state.2.val < positions.val.length := by omega
  have more : state.2 < positions.len := inside
  have readCurrent : Slice.index_usize positions state.2 = ok position := by
    simpa only [indexEq] using slice_read positions state.2 inside
  obtain ⟨found, recordRun, recordModel⟩ := record_get_refines records position modelRecords recordsSame
  change found.map (fun payload => toExecBytes payload.val) = modelRecords.get? position.val at recordModel
  cases found with
  | none =>
    have missing : modelRecords.get? position.val = none := recordModel.symm
    refine Or.inl ⟨.MissingColumn, ?_, ?_⟩
    · simp only [frontier_expand.restore_loop.body, more, ↓reduceIte, readCurrent, bind_ok, recordRun]
    · exact restoreStep_missing _ _ _ _ _ missing
  | some payload =>
    have foundModel : modelRecords.get? position.val = some (toExecBytes payload.val) := recordModel.symm
    have payloadSize : payload.val.length = 8 * rows + 32 := by
      simpa only [toExecBytes_length] using sized position.val (toExecBytes payload.val) foundModel
    have recordRoom : state.1.val.length + recordWidth rows depth.val ≤ Usize.max :=
      next_record_room Usize.max (recordWidth rows depth.val) positions.val.length index state.1.val.length
        within sizeEq room
    have headRoom : state.1.val.length + 8 + payload.val.length ≤ Usize.max := by
      rw [payloadSize]
      dsimp only [recordWidth] at recordRoom
      omega
    obtain ⟨middle, head, firstRun, headRun, headView, headSize⟩ := append_record_head state.1 position payload headRoom
    have pathRoom : head.val.length + 32 * depth.val ≤ Usize.max := by
      rw [headSize, payloadSize]
      dsimp only [recordWidth] at recordRoom
      omega
    obtain ⟨path, pathRun, pathRelation⟩ := restore_path_refines depth position nodes tree nodesSame head pathRoom
    rw [headView, bytesEq] at pathRelation
    have modelStep := restoreStep_present ⟨count, rows, depth.val⟩ modelRecords tree bytes
      (toExecBytes payload.val) position.val foundModel
    cases path with
    | Err error =>
      refine Or.inl ⟨error, ?_, modelStep.trans pathRelation⟩
      simp only [frontier_expand.restore_loop.body, more, ↓reduceIte, readCurrent, bind_ok, recordRun,
        lift, firstRun, headRun, pathRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok out =>
      rcases pathRelation with ⟨newBytes, pathModel, outView, outSize⟩
      change out.val.length = head.val.length + 32 * depth.val at outSize
      obtain ⟨j, inc, moved⟩ := next_index state.2 positions.val.length inside positions.length_ineq
      refine Or.inr ⟨(out, j), newBytes, ?_, modelStep.trans pathModel, ?_⟩
      · simp only [frontier_expand.restore_loop.body, more, ↓reduceIte, readCurrent, bind_ok, recordRun,
          lift, firstRun, headRun, pathRun, core.result.Result.Insts.CoreOpsTry.branch, inc]
      · refine ⟨by change j.val = index + 1; omega, outView, ?_⟩
        change out.val.length = (index + 1) * recordWidth rows depth.val
        rw [Nat.add_mul, Nat.one_mul, outSize, headSize, payloadSize, sizeEq]
        dsimp only [recordWidth]
        omega

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.restore_body_advance
