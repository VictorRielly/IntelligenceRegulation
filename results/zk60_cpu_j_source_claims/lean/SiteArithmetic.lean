import SlotIrEval.Funs
import SlotIrEval.Loop

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval

private theorem bounded_word (value : Usize) : value.val ≤ Usize.max := by
  simpa only [UScalar.rMax_eq_max, UScalar.max, Usize.max, Usize.numBits] using value.hrBounds

/-- An overflowing legacy stride cannot end at a representable imaginary offset. -/
theorem native_stride_eq (realOffset stride imagOffset : Usize) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      (Usize.checked_add realOffset stride) (some imagOffset) =
        ok (decide (imagOffset.val = realOffset.val + stride.val)) := by
  have arithmetic := Usize.checked_add_bv_spec realOffset stride
  cases added : Usize.checked_add realOffset stride with
  | none =>
    rw [added] at arithmetic
    change Usize.max < realOffset.val + stride.val at arithmetic
    have := bounded_word imagOffset
    have different : imagOffset.val ≠ realOffset.val + stride.val := by omega
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, different]
  | some value =>
    rw [added] at arithmetic
    have valueExact : value.val = realOffset.val + stride.val := arithmetic.2.1
    by_cases inStride : imagOffset.val = realOffset.val + stride.val
    · have same : value = imagOffset := UScalar.eq_of_val_eq (valueExact.trans inStride.symm)
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, inStride, same]
    · have different : value.val ≠ imagOffset.val := by omega
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, inStride, different]

/-- The checked span check refuses an overflowing or out-of-row endpoint. -/
theorem native_span_test (column span width : Usize) :
    (match Usize.checked_add column span with
    | none => ok false
    | some endpoint => ok (decide (endpoint ≤ width))) =
      ok (decide (column.val + span.val ≤ width.val)) := by
  have arithmetic := Usize.checked_add_bv_spec column span
  cases added : Usize.checked_add column span with
  | none =>
    rw [added] at arithmetic
    change Usize.max < column.val + span.val at arithmetic
    have := bounded_word width
    have outside : ¬ column.val + span.val ≤ width.val := by omega
    simp [outside]
  | some endpoint =>
    rw [added] at arithmetic
    have value : endpoint.val = column.val + span.val := arithmetic.2.1
    simp [value]

end ClaimSource

#print axioms ClaimSource.native_stride_eq
#print axioms ClaimSource.native_span_test
