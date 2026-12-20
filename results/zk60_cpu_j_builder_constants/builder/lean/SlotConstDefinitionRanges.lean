import SlotConstCheckedCodec
import SlotConstEvalRead

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (spec_success)

def expressionWords (words : Slice U64) (expression : definition.Expression) : List U64 :=
  words.val.slice expression.start.val expression.end.val

structure ExpressionWithin (words : Slice U64) (expression : definition.Expression) : Prop where
  ordered : expression.start.val ≤ expression.end.val
  inside : expression.end.val ≤ words.length

theorem take_index_run (words : Slice U64) (cursor : Usize)
    (inside : cursor.val < words.length) (fits : words.val[cursor.val].val ≤ Usize.max) :
    ∃ value next, definition.take_index words cursor = ok (some value, next) ∧
      value.val = words.val[cursor.val].val ∧ next.val = cursor.val + 1 := by
  obtain ⟨next, read, progress⟩ := take_run words cursor inside
  have maxValue : core.num.Usize.MAX.val = Usize.max := by
    simp [core.num.Usize.MAX]
  have maxFits : core.num.Usize.MAX.val ≤ UScalar.max .U64 := by
    rw [maxValue, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> simp [U64.max, U64.numBits, UScalarTy.numBits]
  obtain ⟨limit, castLimit, exactLimit⟩ :=
    spec_success (UScalar.cast_inBounds_spec .U64 core.num.Usize.MAX maxFits)
  have within : words.val[cursor.val].val ≤ limit.val := by
    rw [exactLimit, maxValue]
    omega
  obtain ⟨value, castValue, same⟩ :=
    spec_success (UScalar.cast_inBounds_spec .Usize words.val[cursor.val] (by
      rw [UScalar.max_USize_eq]
      exact fits))
  refine ⟨value, next, ?_, same, progress⟩
  simp [definition.take_index, read, castLimit, within, castValue]

theorem read_expression_run (words : Slice U64) (cursor start size : Usize)
    (sizeWord : definition.take_index words cursor = ok (some size, start))
    (available : start.val + size.val ≤ words.length) :
    ∃ finish, definition.read_expression words cursor = ok (some ⟨start, finish⟩, finish) ∧
      finish.val = start.val + size.val ∧ ExpressionWithin words ⟨start, finish⟩ := by
  have startFits : start.val ≤ (Slice.len words).val := by
    rw [Slice.len_val]
    omega
  have endFits : start.val + size.val ≤ Usize.max := available.trans words.property
  obtain ⟨left, subtract, count⟩ := spec_success (Usize.sub_spec startFits)
  obtain ⟨finish, advance, landed⟩ := spec_success (Usize.add_spec endFits)
  have fits : size.val ≤ left.val := by
    rw [count.1, Slice.len_val]
    omega
  refine ⟨finish, ?_, landed, ⟨?_, ?_⟩⟩
  · simp [definition.read_expression, sizeWord, subtract, fits, advance]
  · change start.val ≤ finish.val
    omega
  · change finish.val ≤ words.length
    omega

theorem expression_slice (words : Slice U64) (expression : definition.Expression)
    (valid : ExpressionWithin words expression) :
    ∃ code : Slice U64,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) words
        ⟨expression.start, expression.end⟩ = ok code ∧
      code.val = expressionWords words expression ∧
      code.length = expression.end.val - expression.start.val := by
  exact spec_success (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨expression.start, expression.end⟩ words valid.ordered valid.inside)

theorem evaluate_expression_checked (words : Slice U64) (expression : definition.Expression)
    (inputs : Inputs) (buffer : Slice field.Fp2) (calibration : Calibration)
    (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (layout : DrawBufferMatches buffer hist slot draws) (canonical : HistCanon hist draws)
    (valid : ExpressionWithin words expression)
    (sym : Sym) (checked : checkedProgram calibration (expression.end.val - expression.start.val)
      ((expressionWords words expression).map UScalar.val) [] = some sym) :
    definition.evaluate_expression words expression inputs buffer =
      ok (.Ok (fromWord (sym.eval hist slot draws))) := by
  obtain ⟨code, read, viewed, length⟩ := expression_slice words expression valid
  have order : ¬ expression.start > expression.end := Nat.not_lt.mpr valid.ordered
  have inside : ¬ expression.end > Slice.len words := by
    change ¬ (Slice.len words).val < expression.end.val
    rw [Slice.len_val]
    exact Nat.not_lt.mpr valid.inside
  have run := evaluate_checked code inputs buffer calibration hist slot draws fields layout canonical
    sym (by simpa only [length, viewed] using checked)
  simp only [definition.evaluate_expression, order, inside, ↓reduceIte, read, bind_ok,
    evaluate_required, run]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.expression_slice
#print axioms SlotVerify.TableBuilder.Native.evaluate_expression_checked

#print axioms SlotVerify.TableBuilder.Native.read_expression_run

#print axioms SlotVerify.TableBuilder.Native.take_index_run
