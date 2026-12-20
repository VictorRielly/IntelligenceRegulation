import TowerWireReadBase

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_length)
open ZK60.B6b.TowerExec
open private D102.TranscriptBridge.bitvec_fromLEBytes_toNat from TranscriptBridge

theorem u32_value (value : Array U8 4#usize) :
    (core.num.U32.from_le_bytes value).val = ZK60.Exec.leNat (toExecBytes value.val) := by
  unfold core.num.U32.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, D102.TranscriptBridge.bitvec_fromLEBytes_toNat,
    List.map_map]
  rfl

theorem cast_u32_value (value : U32) : (UScalar.cast .Usize value).val = value.val := by
  have width : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    change 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize value width

theorem u32_length_refines (wire : Slice U8) :
    ∃ out, tower_read.u32_length wire = ok out ∧
      readView UScalar.val out = rdU32 (toExecBytes wire.val) := by
  have four : (4#usize).val = 4 := by scalar_tac
  by_cases enough : 4 ≤ wire.length
  · obtain ⟨head, rest, taken, headValues, restValues, headLength⟩ :=
      FrontierRead.take_success wire 4#usize enough
    obtain ⟨bytes, copied, values⟩ := FrontierRead.copy_array 4#usize head headLength
    refine ⟨.Ok (UScalar.cast .Usize (core.num.U32.from_le_bytes bytes), rest), ?_, ?_⟩
    · simp only [tower_read.u32_length, taken, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair, copied, lift]
    · have enoughModel : 4 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using enough
      rw [rdU32, rdTake, if_pos enoughModel]
      simp only [Option.map_some, readView, observe,
        cast_u32_value, u32_value, values, headValues, restValues,
        toExecBytes, List.map_take, List.map_drop, four]
  · refine ⟨.Err .Truncated, ?_, ?_⟩
    · simp only [tower_read.u32_length, FrontierRead.take_refused wire 4#usize (by rw [four]; omega),
        bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · have short : ¬ 4 ≤ (toExecBytes wire.val).length := by
        simpa only [toExecBytes_length] using enough
      simp only [rdU32, rdTake, short, ↓reduceIte, Option.map_none, readView, observe]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.u32_value
#print axioms SlotVerify.TowerWire.cast_u32_value
#print axioms SlotVerify.TowerWire.u32_length_refines
