import SlotVerifyField
import ZK60Formal.ExecSumcheck

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 ScErr)
open SlotIrEval (fromWord toWord toWord_fromWord values next_index slice_read add_run)

def modelRefusal : Refusal → ScErr
  | .RoundCount expected got => .rounds expected.val got.val
  | .RoundWidth round degree got => .len round.val degree.val got.val
  | .RoundSum round => .sum round.val

/-- The two checks that occur before `sc-round` is absorbed. -/
def roundRefusal (degree index : Nat) (row : List Fp2) (claim : Fp2) : Option ScErr :=
  if row.length ≠ degree + 1 then some (.len index degree row.length)
  else if (row.getD 0 Fp2.zero).add (row.getD 1 Fp2.zero) ≠ claim then some (.sum index)
  else none

theorem check_round_refines (row : Slice field.Fp2) (claim : field.Fp2) (i degree : Std.Usize)
    (pos : 1 ≤ degree.val) (degreeCap : degree.val < Usize.max) :
    ∃ refusal, slot_ir_eval.check_round row claim i degree = ok refusal ∧
      refusal.map modelRefusal = roundRefusal degree.val i.val (values row) (toWord claim) := by
  obtain ⟨width, inc, widthVal⟩ := next_index degree Usize.max degreeCap le_rfl
  have length : (values row).length = row.length := by simp [values]
  by_cases h : row.length = degree.val + 1
  · have heq : row.len = width := by
      apply D102.FieldBridge.uscalar_eq_of_bv
      apply BitVec.eq_of_toNat_eq
      change row.len.val = width.val
      rw [Slice.len_val, widthVal, h]
    have firstBound : (0#usize).val < row.length := by change 0 < row.length; omega
    have secondBound : (1#usize).val < row.length := by change 1 < row.length; omega
    let first := row.val[0]
    let second := row.val[1]
    have firstRead : Slice.index_usize row 0#usize = ok first := slice_read row 0#usize firstBound
    have secondRead : Slice.index_usize row 1#usize = ok second := slice_read row 1#usize secondBound
    have firstWord : (values row).getD 0 Fp2.zero = toWord first := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    have secondWord : (values row).getD 1 Fp2.zero = toWord second := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map]
    by_cases good : (toWord first).add (toWord second) = toWord claim
    · refine ⟨none, ?_, by simp only [roundRefusal, length, h, ne_eq, not_true_eq_false, ↓reduceIte,
        firstWord, secondWord, good, Option.map_none]⟩
      simp [slot_ir_eval.check_round, inc, heq, firstRead, secondRead, add_run,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        eq_run, good]
    · refine ⟨some (.RoundSum i), ?_, by simp only [roundRefusal, length, h, ne_eq, not_true_eq_false,
        ↓reduceIte, firstWord, secondWord, good, not_false_eq_true, Option.map_some, modelRefusal]⟩
      simp [slot_ir_eval.check_round, inc, heq, firstRead, secondRead, add_run,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        eq_run, good]
  · have hne : row.len ≠ width := by
      intro eq
      apply h
      rw [← Slice.len_val, eq, widthVal]
    refine ⟨some (.RoundWidth i degree row.len), ?_, ?_⟩
    · have different : (row.len != width) = true := bne_iff_ne.mpr hne
      simp only [slot_ir_eval.check_round, inc, bind_ok, different, ↓reduceIte]
    · simp [roundRefusal, length, h, modelRefusal]

end SlotVerify

#print axioms SlotVerify.check_round_refines
