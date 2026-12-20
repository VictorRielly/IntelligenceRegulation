import FrontierExpandModel
import FrontierPositionLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierExpand

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierRestore (recordWidth)
open D102.TranscriptBridge (toExecBytes)
open private rdPosition rdManyNative_len posNative_len from
  ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem geometry_success (count rows depth payload total : Usize)
    (accepted : frontier_read.geometry count rows depth = ok (.Ok (payload, total))) :
    depth.val ≤ 30 ∧ payload.val = 8 * rows.val + 32 ∧
      total.val = count.val * recordWidth rows.val depth.val ∧ total.val ≤ Usize.max ∧
      count.val * (1 + 2 * depth.val) ≤ Usize.max := by
  obtain ⟨out, ran, same⟩ := FrontierGeometry.geometry_refines count rows depth
  have value : out = .Ok (payload, total) := Result.ok_injective (ran.symm.trans accepted)
  rw [value] at same
  have model : FrontierGeometry.extent Usize.max count.val rows.val depth.val = .ok (payload.val, total.val) := same.symm
  obtain ⟨_, _, depthBound, payloadValue, totalValue, totalBound, _, storageBound⟩ :=
    FrontierGeometry.accepted_bounds Usize.max count.val rows.val depth.val payload.val total.val model
  have payloadEq : payload.val = 8 * rows.val + 32 := by
    simpa only [Nat.mul_comm rows.val 8] using payloadValue
  refine ⟨depthBound, payloadEq, ?_, totalBound, le_trans storageBound totalBound⟩
  rw [totalValue, payloadEq]
  rfl

theorem position_count (count depth : Usize) (rows : Nat) (supported : depth.val ≤ 30)
    (wire rest : Slice U8) (positions : alloc.vec.Vec Usize)
    (accepted : frontier_position_read.positions wire count depth = ok (.Ok (positions, rest))) :
    positions.val.length = count.val := by
  obtain ⟨out, ran, same⟩ := FrontierPositionRead.positions_refines wire count depth supported rows
  have value : out = .Ok (positions, rest) := Result.ok_injective (ran.symm.trans accepted)
  rw [value] at same
  have parsed : ZK60.Exec.Block.rdMany (rdPosition ⟨count.val, rows, depth.val⟩) count.val
      (toExecBytes wire.val) = .ok (positions.val.map UScalar.val, toExecBytes rest.val) := same.symm
  have lengths := rdManyNative_len (rdPosition ⟨count.val, rows, depth.val⟩) 8
    (fun _ _ _ run => posNative_len ⟨count.val, rows, depth.val⟩ run)
    count.val (toExecBytes wire.val) (toExecBytes rest.val) (positions.val.map UScalar.val) parsed
  simpa only [List.length_map] using lengths.1

end SlotVerify.FrontierExpand

#print axioms SlotVerify.FrontierExpand.geometry_success
#print axioms SlotVerify.FrontierExpand.position_count
