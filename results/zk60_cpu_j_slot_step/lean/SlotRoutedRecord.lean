import SlotRoutedPrivate

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.J (TermClaim)
open ZK60.J.Blk (w2 mulW recordOf)
open SlotIrEval (toWord fromWord toWord_fromWord mul_run)
open SlotVerify.Accumulate (modelPrivate vec_read)

def modelRecord (record : routed_step.TermClaim) : TermClaim :=
  ⟨record.offset.val, record.log_size.val, w2 (toWord record.coefficient),
    record.point.val.map (fun word => w2 (toWord word)), w2 (toWord record.mask), w2 (toWord record.value)⟩

private theorem word_mul (a b : Fp2) : mulW (w2 a) (w2 b) = w2 (a.mul b) := by
  cases a
  cases b
  simp only [mulW, w2, UInt64.ofNat_toNat]

theorem record_refines (table : accumulator.PrivateTable) (point : alloc.vec.Vec field.Fp2)
    (cd cm value : field.Fp2) :
    ∃ out, routed_step.record table point cd cm value = ok out ∧
      out.map modelRecord =
        recordOf (modelPrivate table) (point.val.map toWord) (toWord cd) (toWord cm) (toWord value) := by
  by_cases size : table.slices.length = 1
  · rcases List.length_eq_one_iff.mp size with ⟨entry, single⟩
    obtain ⟨offset, coefficient⟩ := entry
    have dataIndex : (0#usize).val < table.slices.length := by simp [size]
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) table.slices 0#usize =
        ok (offset, coefficient) := by
      simpa only [single, List.getElem_cons_zero, UScalar.ofNatCore_val_eq] using vec_read table.slices 0#usize dataIndex
    have sameLength : alloc.vec.Vec.len table.slices = 1#usize :=
      UScalar.eq_of_val_eq (by simpa only [alloc.vec.Vec.len_val, UScalar.ofNatCore_val_eq] using size)
    have wideBound : table.log_size.val ≤ UScalar.max .U64 := by
      have h := table.log_size.hmax
      rw [UScalarTy.Usize_numBits_eq] at h
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      rcases System.Platform.numBits_eq with width | width <;> rw [width] at h <;> omega
    have limitBound : (core.num.U32.MAX : U32).val ≤ UScalar.max .U64 := by
      rw [show (core.num.U32.MAX : U32).val = 4294967295 from by decide +kernel,
        UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      decide
    obtain ⟨width, castWidth, widthValue⟩ := spec_success
      (UScalar.cast_inBounds_spec .U64 table.log_size wideBound)
    obtain ⟨limit, castLimit, limitValue⟩ := spec_success
      (UScalar.cast_inBounds_spec .U64 core.num.U32.MAX limitBound)
    have limitNat : limit.val = 2 ^ 32 - 1 := limitValue.trans (by decide +kernel)
    by_cases small : table.log_size.val < 2 ^ 32
    · have bound : table.log_size.val ≤ UScalar.max .U32 := by
        rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
        omega
      obtain ⟨log, narrowed, logVal⟩ := spec_success (UScalar.cast_inBounds_spec .U32 table.log_size bound)
      have fits : ¬ width > limit := by
        change ¬ limit.val < width.val
        rw [limitNat, widthValue]
        omega
      let coef := fromWord ((toWord coefficient).mul (toWord cd))
      let recorded : routed_step.TermClaim := ⟨offset, log, coef, point, cm, value⟩
      refine ⟨some recorded, ?_, ?_⟩
      · simp only [routed_step.record, sameLength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, castWidth,
          castLimit, bind_ok, fits, read, narrowed, mul_run, coef, recorded]
        rfl
      · have compact : table.log_size.val < 4294967296 := small
        simp [modelRecord, recorded, recordOf, ZK60.J.record, modelPrivate, single, compact, logVal,
          coef, toWord_fromWord, word_mul, List.map_map, Function.comp_def]
    · have large : width > limit := by
        change limit.val < width.val
        rw [limitNat, widthValue]
        omega
      have compact : ¬table.log_size.val < 4294967296 := small
      exact ⟨none, by simp only [routed_step.record, sameLength, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, castWidth, castLimit, bind_ok, large],
        by simp [recordOf, ZK60.J.record, modelPrivate, single, compact]⟩
  · have different : alloc.vec.Vec.len table.slices ≠ 1#usize := by
      intro same
      apply size
      simpa only [alloc.vec.Vec.len_val, UScalar.ofNatCore_val_eq] using congrArg UScalar.val same
    have differentList : table.slices.val.length ≠ 1 := size
    refine ⟨none, by simp [routed_step.record, different], ?_⟩
    cases slices : table.slices.val with
    | nil => simp [recordOf, ZK60.J.record, modelPrivate, slices]
    | cons first rest =>
      cases rest with
      | nil => simp [slices] at differentList
      | cons => simp [recordOf, ZK60.J.record, modelPrivate, slices, List.map_cons]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.record_refines
