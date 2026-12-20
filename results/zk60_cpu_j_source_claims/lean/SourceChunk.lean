import DyadicBits
import SlotIrEval.Loop

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open private boundedTz from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

private theorem platform_width_small : System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits]
  all_goals omega

theorem usize_BITS_value : core.num.Usize.BITS.val = Usize.numBits := by
  have exactValue : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := rfl
  simpa only [Usize.numBits] using exactValue

private theorem usize_BITS_platform : core.num.Usize.BITS.val = System.Platform.numBits := by
  rw [usize_BITS_value, Usize.numBits, UScalarTy.Usize_numBits_eq]

private theorem leading_bounded (x : Usize) :
    Aeneas.Std.BitVec.leadingZeros x.bv ≤ System.Platform.numBits := by
  unfold Aeneas.Std.BitVec.leadingZeros
  split
  · exact Nat.le_refl _
  · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

private theorem usize_leading_value (x : Usize) :
    (core.num.Usize.leading_zeros x).val = Aeneas.Std.BitVec.leadingZeros x.bv := by
  have small := leading_bounded x
  have platform := platform_width_small
  change Aeneas.Std.BitVec.leadingZeros x.bv % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_trailing_view (x : Usize) :
    ∃ count, core.num.Usize.trailing_zeros x = ok count ∧ count.val = x.bv.ctz.toNat := by
  have limitRaw := BitVec.clz_le (x := x.bv.reverse)
  have limit : x.bv.ctz.toNat ≤ System.Platform.numBits := by
    simpa [BitVec.ctz, BitVec.le_def] using limitRaw
  have platform := platform_width_small
  let value : U32 := ⟨BitVec.ofNat 32 x.bv.ctz.toNat⟩
  refine ⟨value, rfl, ?_⟩
  change x.bv.ctz.toNat % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- The native minimum is the model's dyadic chunk exponent. -/
theorem native_chunk_log (packed : U32) (remaining logical physical : Usize)
    (positive : 0 < remaining.val) (wordFits : packed.val ≤ Usize.numBits) :
    ∃ chunk, source_prepare.chunk_log packed remaining logical physical = ok chunk ∧
      chunk.val = min packed.val (min remaining.val.log2
        (min (boundedTz packed.val logical.val) (boundedTz packed.val physical.val))) := by
  let zeros := core.num.Usize.leading_zeros remaining
  have leading : zeros.val = Aeneas.Std.BitVec.leadingZeros remaining.bv := usize_leading_value remaining
  have bitLen := remaining_log_eq_log2 remaining.bv positive
  have bits : zeros.val ≤ core.num.Usize.BITS.val := by
    rw [leading, usize_BITS_platform]
    exact leading_bounded remaining
  obtain ⟨digits, digitsRun, digitsVal, _⟩ := SlotIrEval.spec_success
    (U32.sub_spec (x := core.num.Usize.BITS) (y := zeros) bits)
  have nonempty : (1#u32).val ≤ digits.val := by
    have wordPositive : remaining.bv ≠ (0 : BitVec System.Platform.numBits) := by
      intro zero
      change 0 < remaining.bv.toNat at positive
      simp [zero] at positive
    have logBound : remaining.val.log2 < System.Platform.numBits :=
      (Nat.log2_lt (Nat.ne_of_gt positive)).2 remaining.bv.isLt
    rw [digitsVal, leading, usize_BITS_platform]
    simp only [Aeneas.Std.BitVec.leadingZeros, wordPositive, ↓reduceIte, ← Nat.log2_eq_log_two]
    change 1 ≤ System.Platform.numBits - (System.Platform.numBits - remaining.val.log2 - 1)
    omega
  obtain ⟨restLog, restLogRun, restLogVal, _⟩ := SlotIrEval.spec_success
    (U32.sub_spec (x := digits) (y := 1#u32) nonempty)
  have restEq : restLog.val = remaining.val.log2 := by
    rw [restLogVal, digitsVal, leading, usize_BITS_platform]
    exact bitLen
  obtain ⟨tzLogical, tzLogicalRun, tzLogicalVal⟩ := usize_trailing_view logical
  obtain ⟨tzPhysical, tzPhysicalRun, tzPhysicalVal⟩ := usize_trailing_view physical
  let low := core.cmp.impls.OrdU32.min
  let chunk := low (low (low packed restLog) tzLogical) tzPhysical
  refine ⟨chunk, ?_, ?_⟩
  · simp only [source_prepare.chunk_log, ← show zeros = core.num.Usize.leading_zeros remaining from rfl,
      digitsRun, restLogRun, tzLogicalRun, tzPhysicalRun, lift, bind_ok, chunk, low]
  · simp only [chunk, low, core.cmp.impls.OrdU32.min_val, restEq, tzLogicalVal, tzPhysicalVal]
    have inPlatform : packed.val ≤ System.Platform.numBits := by
      simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using wordFits
    have logicalEq := boundedTz_eq_ctz logical.bv packed.val inPlatform
    have physicalEq := boundedTz_eq_ctz physical.bv packed.val inPlatform
    change boundedTz packed.val logical.val = _ at logicalEq
    change boundedTz packed.val physical.val = _ at physicalEq
    rw [logicalEq, physicalEq]
    omega

end ClaimSource

#print axioms ClaimSource.native_chunk_log
