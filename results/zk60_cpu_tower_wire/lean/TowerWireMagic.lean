import TowerWireReadBase
import CpuMerkleAuthenticateBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes ofExecBytes toExecBytes_length)
open ZK60.B6b.TowerExec
open private CpuMerkleAuthenticate.equal_byte_lists from CpuMerkleAuthenticateBridge

theorem array_ne (n : Usize) (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      ok (decide (toExecBytes a.val ≠ toExecBytes b.val)) := by
  have valLen : a.val.length = b.val.length := by rw [a.property, b.property]
  have sameLen : a.length = b.length := valLen
  have valEq : a.val = b.val ↔ toExecBytes a.val = toExecBytes b.val := by
    constructor
    · exact congrArg toExecBytes
    · intro same
      simpa only [D102.TranscriptBridge.ofExecBytes_toExecBytes] using congrArg ofExecBytes same
  simp [core.array.equality.PartialEqArray.ne, core.array.equality.PartialEqArray.eq,
    sameLen, CpuMerkleAuthenticate.equal_byte_lists a.val b.val valLen, valEq]

def magicModel (expected : List UInt8) (wire : List UInt8) : Option (List UInt8) :=
  match rdTake 8 wire with
  | none => none
  | some (version, rest) => if version = expected then some rest else none

theorem magic_refines (wire : Slice U8) (expected : Array U8 8#usize) :
    ∃ out, tower_read.magic wire expected = ok out ∧
      observe (fun rest : Slice U8 => toExecBytes rest.val) out =
        magicModel (toExecBytes expected.val) (toExecBytes wire.val) := by
  have eight : (8#usize).val = 8 := by scalar_tac
  by_cases enough : 8 ≤ wire.length
  · obtain ⟨head, rest, taken, headValues, restValues, headLength⟩ :=
      FrontierRead.take_success wire 8#usize enough
    obtain ⟨actual, copied, values⟩ := FrontierRead.copy_array 8#usize head headLength
    have takeModel : rdTake 8 (toExecBytes wire.val) =
        some (toExecBytes actual.val, toExecBytes rest.val) := by
      have enoughModel : 8 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using enough
      rw [rdTake, if_pos enoughModel]
      simp only [values, headValues, restValues, toExecBytes, List.map_take, List.map_drop, eight]
    by_cases same : toExecBytes actual.val = toExecBytes expected.val
    · refine ⟨.Ok rest, ?_, ?_⟩
      · simp only [tower_read.magic, taken, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, copied, array_ne, same, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        simp [same]
      · simp only [magicModel, takeModel, same, ↓reduceIte, observe]
    · refine ⟨.Err .Geometry, ?_, ?_⟩
      · simp only [tower_read.magic, taken, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, copied, array_ne, same, not_false_eq_true, decide_true, ↓reduceIte]
        simp [same]
      · simp only [magicModel, takeModel, same, ↓reduceIte, observe]
  · refine ⟨.Err .Truncated, ?_, ?_⟩
    · simp only [tower_read.magic, FrontierRead.take_refused wire 8#usize (by rw [eight]; omega),
        bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · have short : ¬ 8 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using enough
      simp only [magicModel, rdTake, short, ↓reduceIte, observe]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.array_ne
#print axioms SlotVerify.TowerWire.magic_refines
