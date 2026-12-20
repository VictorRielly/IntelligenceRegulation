import FrontierPositionNative
import FrontierInsertStep

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPositionRead

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (next_index)
open FrontierRead (observe message)
open FrontierPositions (push_value)
open D102.TranscriptBridge (toExecBytes)
open ZK60.Exec.Block (rdMany)
open private rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def prependPositions (accumulated : List Nat) :
    Except String (List Nat × List UInt8) → Except String (List Nat × List UInt8)
  | .error e => .error e
  | .ok (positions, rest) => .ok (accumulated ++ positions, rest)

theorem prependPositions_nil (result : Except String (List Nat × List UInt8)) :
    prependPositions [] result = result := by
  cases result with
  | error e => rfl
  | ok pair => rcases pair with ⟨positions, rest⟩; rfl

theorem positions_loop_refines (count depth : Usize) (supported : depth.val ≤ 30)
    (rows remaining : Nat) (wire : Slice U8) (out : alloc.vec.Vec Usize) (i : Usize)
    (distance : i.val + remaining = count.val) (size : out.val.length = i.val) :
    ∃ result, frontier_position_read.positions_loop wire count depth out i = ok result ∧
      observe (fun p => (p.1.val.map UScalar.val, toExecBytes p.2.val)) result =
        prependPositions (out.val.map UScalar.val)
          (rdMany (rdPosition ⟨count.val, rows, depth.val⟩) remaining (toExecBytes wire.val)) := by
  let body := fun state : Slice U8 × alloc.vec.Vec Usize × Usize =>
    frontier_position_read.positions_loop.body count depth state.1 state.2.1 state.2.2
  induction remaining generalizing wire out i with
  | zero =>
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨.Ok (out, wire), ?_, ?_⟩
    · change loop body (wire, out, i) = _
      have step : body (wire, out, i) = ok (done (.Ok (out, wire))) := by
        simp only [body, frontier_position_read.positions_loop.body, stop, ↓reduceIte]
      rw [loop, step, bind_ok]
    · simp only [observe, rdMany, ZK60.Exec.Block.Rd.ret, prependPositions, List.append_nil]
  | succ remaining ih =>
    have inside : i.val < count.val := by omega
    have more : i < count := inside
    obtain ⟨parsed, parsedRun, parsedModel⟩ := position_refines wire depth supported count.val rows
    cases parsed with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · change loop body (wire, out, i) = _
        have step : body (wire, out, i) = ok (done (.Err error)) := by
          simp only [body, frontier_position_read.positions_loop.body, more, ↓reduceIte,
            parsedRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        rw [loop, step, bind_ok]
      · rw [rdMany, ZK60.Exec.Block.Rd.bnd, ← parsedModel]
        rfl
    | Ok pair =>
      rcases pair with ⟨value, rest⟩
      have room : out.val.length < Usize.max := by
        have bound : count.val ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨next, pushed, nextValues⟩ := push_value out value room
      obtain ⟨j, inc, moved⟩ := next_index i count.val inside (by scalar_tac)
      have nextSize : next.val.length = j.val := by
        simp only [nextValues, List.length_append, List.length_singleton, size, moved]
      obtain ⟨result, ran, same⟩ := ih rest next j (by omega) nextSize
      refine ⟨result, ?_, ?_⟩
      · change loop body (wire, out, i) = _
        have step : body (wire, out, i) = ok (cont (rest, next, j)) := by
          simp only [body, frontier_position_read.positions_loop.body, more, ↓reduceIte,
            parsedRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            uncurry_apply_pair, pushed, inc]
        rw [loop, step, bind_ok]
        exact ran
      · rw [same, nextValues]
        rw [rdMany, ZK60.Exec.Block.Rd.bnd, ← parsedModel]
        simp only [observe]
        cases tailRun : rdMany (rdPosition ⟨count.val, rows, depth.val⟩) remaining
            (toExecBytes rest.val) with
        | error e => simp only [prependPositions, ZK60.Exec.Block.Rd.bnd, tailRun]
        | ok pair =>
          rcases pair with ⟨positions, ending⟩
          simp only [prependPositions, ZK60.Exec.Block.Rd.bnd, tailRun, ZK60.Exec.Block.Rd.ret,
            List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]

theorem positions_refines (wire : Slice U8) (count depth : Usize)
    (supported : depth.val ≤ 30) (rows : Nat) :
    ∃ result, frontier_position_read.positions wire count depth = ok result ∧
      observe (fun p => (p.1.val.map UScalar.val, toExecBytes p.2.val)) result =
        rdMany (rdPosition ⟨count.val, rows, depth.val⟩) count.val (toExecBytes wire.val) := by
  obtain ⟨result, ran, same⟩ := positions_loop_refines count depth supported rows count.val wire
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (by rfl)
  refine ⟨result, ran, ?_⟩
  simpa only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil,
    prependPositions_nil] using same

end SlotVerify.FrontierPositionRead

#print axioms SlotVerify.FrontierPositionRead.positions_loop_refines
#print axioms SlotVerify.FrontierPositionRead.prependPositions_nil
#print axioms SlotVerify.FrontierPositionRead.positions_refines
