import FrontierReadModel
import ZK60Formal.B6bTowerExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_length toExecDig_toList)
open ZK60.B6b.TowerExec

def observe {A B : Type} (f : A → B) : core.result.Result A frontier_read.Refusal → Option B
  | .Ok value => some (f value)
  | .Err _ => none

def readView {A B : Type} (f : A → B)
    (result : core.result.Result (A × Slice U8) frontier_read.Refusal) : Option (B × List UInt8) :=
  observe (fun pair => (f pair.1, toExecBytes pair.2.val)) result

theorem take_refines (wire : Slice U8) (len : Usize) :
    ∃ out, frontier_read.take wire len = ok out ∧
      readView (fun bytes : Slice U8 => toExecBytes bytes.val) out =
        rdTake len.val (toExecBytes wire.val) := by
  by_cases enough : len.val ≤ wire.length
  · obtain ⟨head, rest, ran, headValues, restValues, _⟩ := FrontierRead.take_success wire len enough
    refine ⟨.Ok (head, rest), ran, ?_⟩
    have enoughModel : len.val ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    rw [rdTake, if_pos enoughModel]
    simp only [readView, observe, headValues, restValues,
      toExecBytes, List.map_take, List.map_drop]
  · refine ⟨.Err .Truncated, FrontierRead.take_refused wire len (by omega), ?_⟩
    have short : ¬ len.val ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    simp only [readView, observe, rdTake, short, ↓reduceIte]

theorem digest_refines (wire : Slice U8) :
    ∃ out, frontier_read.digest wire = ok out ∧
      readView toExecDig out = rdDig (toExecBytes wire.val) := by
  by_cases enough : 32 ≤ wire.length
  · obtain ⟨value, rest, ran, values, restValues⟩ := FrontierRead.digest_success wire enough
    refine ⟨.Ok (value, rest), ran, ?_⟩
    have taken : rdTake 32 (toExecBytes wire.val) =
        some ((toExecDig value).toList, toExecBytes rest.val) := by
      have enoughModel : 32 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using enough
      rw [rdTake, if_pos enoughModel]
      simp only [toExecDig_toList,
        values, restValues, toExecBytes, List.map_take, List.map_drop]
    simp only [rdDig, taken, FrontierRead.digOf_toExecDig, Option.map_some, readView, observe]
  · refine ⟨.Err .Truncated, FrontierRead.digest_refused wire (by omega), ?_⟩
    have short : ¬ 32 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    simp only [rdDig, rdTake, short, ↓reduceIte, readView, observe]

theorem u64_refines (wire : Slice U8) :
    ∃ out, frontier_read.word wire = ok out ∧
      readView UScalar.val out = rdU64 (toExecBytes wire.val) := by
  by_cases enough : 8 ≤ wire.length
  · obtain ⟨value, rest, ran, values, restValues⟩ := FrontierRead.word_success wire enough
    refine ⟨.Ok (value, rest), ran, ?_⟩
    have enoughModel : 8 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    rw [rdU64, rdTake, if_pos enoughModel]
    simp only [Option.map_some, readView, observe,
      values, restValues, toExecBytes, List.map_take, List.map_drop]
  · refine ⟨.Err .Truncated, FrontierRead.word_refused wire (by omega), ?_⟩
    have short : ¬ 8 ≤ (toExecBytes wire.val).length := by
      simpa only [toExecBytes_length] using enough
    simp only [rdU64, rdTake, short, ↓reduceIte, Option.map_none, readView, observe]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.take_refines
#print axioms SlotVerify.TowerWire.digest_refines
#print axioms SlotVerify.TowerWire.u64_refines
