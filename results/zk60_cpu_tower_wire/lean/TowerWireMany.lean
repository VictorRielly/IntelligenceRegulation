import TowerWireOption
import SlotIrEvalBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (spec_success next_index)
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

theorem many_loop_refines {R V A : Type} (inst : tower_read.Reader R V) (reader : R)
    (view : V → A) (rd : Rd A)
    (refines : ∀ wire, ∃ result, inst.read reader wire = ok result ∧
      readView view result = rd (toExecBytes wire.val))
    (count : Usize) (remaining : Nat) (wire : Slice U8) (out : alloc.vec.Vec V) (i : Usize)
    (distance : i.val + remaining = count.val) (size : out.val.length = i.val) :
    ∃ result, tower_read.many_loop inst reader wire count out i = ok result ∧
      readView (fun values : alloc.vec.Vec V => values.val.map view) result =
        prependRead (out.val.map view) (rdMany rd remaining (toExecBytes wire.val)) := by
  let body := fun state : Slice U8 × alloc.vec.Vec V × Usize =>
    tower_read.many_loop.body inst reader count state.1 state.2.1 state.2.2
  induction remaining generalizing wire out i with
  | zero =>
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨.Ok (out, wire), ?_, ?_⟩
    · change loop body (wire, out, i) = _
      have step : body (wire, out, i) = ok (done (.Ok (out, wire))) := by
        simp only [body, tower_read.many_loop.body, stop, ↓reduceIte]
      rw [loop, step, bind_ok]
    · simp only [readView, observe, rdMany, prependRead, List.append_nil]
  | succ remaining ih =>
    have inside : i.val < count.val := by omega
    have more : i < count := inside
    obtain ⟨parsed, parsedRun, parsedModel⟩ := refines wire
    cases parsed with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · change loop body (wire, out, i) = _
        have step : body (wire, out, i) = ok (done (.Err error)) := by
          simp only [body, tower_read.many_loop.body, more, ↓reduceIte, parsedRun,
            bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        rw [loop, step, bind_ok]
      · rw [rdMany, ← parsedModel]
        rfl
    | Ok pair =>
      rcases pair with ⟨value, rest⟩
      have room : out.val.length < Usize.max := by
        have bound : count.val ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨next, pushed, nextValues⟩ := spec_success (alloc.vec.Vec.push_spec out value room)
      obtain ⟨j, inc, moved⟩ := next_index i count.val inside (by scalar_tac)
      have nextSize : next.val.length = j.val := by
        simp only [nextValues, List.length_append, List.length_singleton, size, moved]
      obtain ⟨result, ran, same⟩ := ih rest next j (by omega) nextSize
      refine ⟨result, ?_, ?_⟩
      · change loop body (wire, out, i) = _
        have step : body (wire, out, i) = ok (cont (rest, next, j)) := by
          simp only [body, tower_read.many_loop.body, more, ↓reduceIte, parsedRun,
            bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, pushed, inc]
        rw [loop, step, bind_ok]
        exact ran
      · rw [same, nextValues]
        rw [rdMany, ← parsedModel]
        simp only [readView, observe, List.map_append, List.map_singleton]
        exact prependRead_cons _ _ _

theorem many_refines {R V A : Type} (inst : tower_read.Reader R V) (reader : R)
    (view : V → A) (rd : Rd A)
    (refines : ∀ wire, ∃ result, inst.read reader wire = ok result ∧
      readView view result = rd (toExecBytes wire.val))
    (wire : Slice U8) (count : Usize) :
    ∃ result, tower_read.many inst reader wire count = ok result ∧
      readView (fun values : alloc.vec.Vec V => values.val.map view) result =
        rdMany rd count.val (toExecBytes wire.val) := by
  obtain ⟨result, ran, same⟩ := many_loop_refines inst reader view rd refines count count.val wire
    (alloc.vec.Vec.new V) 0#usize (by simp) (by rfl)
  refine ⟨result, ran, ?_⟩
  simpa only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, prependRead_nil] using same

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.many_loop_refines
#print axioms SlotVerify.TowerWire.many_refines
