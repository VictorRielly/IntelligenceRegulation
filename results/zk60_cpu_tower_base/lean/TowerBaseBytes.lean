import TowerBaseDraw

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes toExecBytes_append u64_to_le_bytes_eq)
open ZK60.Exec (le64)
open private cast_usize from SlotVerifyBytes

private theorem append_word (buffer : alloc.vec.Vec U8) (word : U64)
    (fits : buffer.length + 8 ≤ Usize.max) : ∃ out,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buffer
        (core.num.U64.to_le_bytes word).to_slice = ok out ∧
      out.length = buffer.length + 8 ∧
      toExecBytes out.val = toExecBytes buffer.val ++ le64 (UInt64.ofBitVec word.bv) := by
  let bytes := (core.num.U64.to_le_bytes word).to_slice
  have size : bytes.length = 8 := Array.length_to_slice _
  obtain ⟨out, run, values⟩ := extend_bytes buffer bytes (by omega)
  refine ⟨out, run, ?_, ?_⟩
  · change out.val.length = buffer.val.length + 8
    rw [values, List.length_append]
    change buffer.val.length + bytes.length = buffer.val.length + 8
    rw [size]
  · rw [values, toExecBytes_append]
    simp only [bytes, Array.val_to_slice, u64_to_le_bytes_eq]

private theorem cast_u32 (x : U32) :
    UInt64.ofBitVec (UScalar.cast .U64 x).bv = UInt64.ofNat x.val := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  have cast : (UScalar.cast .U64 x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by decide)
  have room : x.val < 2^64 := lt_of_lt_of_le x.bv.isLt (by decide : 2^32 ≤ 2^64)
  exact cast.trans (Nat.mod_eq_of_lt room).symm

theorem shape_bytes_refines (shape : base_check.Shape) : ∃ bytes,
    base_check.shape_bytes shape = ok bytes ∧ bytes.length = 40 ∧
      toExecBytes bytes.val = (shapeOf shape).bytes := by
  let empty := alloc.vec.Vec.with_capacity U8 40#usize
  have emptySize : empty.length = 0 := rfl
  have capacity : 40 ≤ Usize.max := by scalar_tac
  obtain ⟨one, first, oneSize, oneView⟩ := append_word empty (UScalar.cast .U64 shape.rows) (by omega)
  obtain ⟨two, second, twoSize, twoView⟩ := append_word one (UScalar.cast .U64 shape.width) (by omega)
  obtain ⟨three, third, threeSize, threeView⟩ := append_word two (UScalar.cast .U64 shape.pads) (by omega)
  obtain ⟨four, fourth, fourSize, fourView⟩ := append_word three (UScalar.cast .U64 shape.checks) (by omega)
  obtain ⟨five, fifth, fiveSize, fiveView⟩ := append_word four (UScalar.cast .U64 shape.code_log) (by omega)
  dsimp only [empty] at first
  refine ⟨five, ?_, by omega, ?_⟩
  · simp only [base_check.shape_bytes, lift, bind_ok, first, second, third, fourth, fifth]
  · rw [fiveView, fourView, threeView, twoView, oneView, cast_usize, cast_usize,
      cast_usize, cast_usize, cast_u32]
    simp only [empty, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      toExecBytes, List.map_nil, List.nil_append, shapeOf, ZK60.B6b.TowerExec.Shp.bytes]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.shape_bytes_refines
