import FrameHeaderModel
import WireFieldReaderBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace JointFrame

open Aeneas Aeneas.Std Result ControlFlow wire_field_reader
open private WireFieldReader.spec_success from WireFieldReaderBridge

private theorem next_byte (i n : Usize) (below : i.val < n.val) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  have limit : n.val ≤ Usize.max := by scalar_tac
  have fits : i.val + (1#usize).val ≤ Usize.max := by change i.val + 1 ≤ Usize.max; omega
  exact WireFieldReader.spec_success (Usize.add_spec fits)

private theorem header_equal_false {n : Usize} (head : Slice U8) (expected : Array U8 n) (i : Usize) :
    equal_header_bytes_loop head expected i false = ok false := by
  unfold equal_header_bytes_loop
  rw [loop]
  by_cases more : i < n <;> simp [equal_header_bytes_loop.body, more]

private theorem header_equal_from {n : Usize} (head : Slice U8) (expected : Array U8 n)
    (length : head.length = n.val) (remaining : Nat) :
    ∀ i : Usize, i.val + remaining = n.val →
      equal_header_bytes_loop head expected i true =
        ok (decide (head.val.drop i.val = expected.val.drop i.val)) := by
  induction remaining with
  | zero =>
    intro i last
    have atEnd : i.val = n.val := by omega
    have stopped : ¬ i < n := by change ¬ i.val < n.val; omega
    have headEmpty : head.val.drop i.val = [] := List.drop_eq_nil_of_le (atEnd.trans length.symm).ge
    have expectedEmpty : expected.val.drop i.val = [] := List.drop_eq_nil_of_le
      (atEnd.trans (Array.length_eq expected).symm).ge
    unfold equal_header_bytes_loop
    rw [loop]
    simp [equal_header_bytes_loop.body, stopped, headEmpty, expectedEmpty]
  | succ k ih =>
    intro i before
    have inside : i.val < n.val := by omega
    have active : i < n := inside
    have headInside : i.val < head.length := length.symm ▸ inside
    have expectedInside : i.val < expected.val.length := (Array.length_eq expected).symm ▸ inside
    obtain ⟨left, readLeft, leftValue⟩ := WireFieldReader.spec_success (Slice.index_usize_spec head i headInside)
    obtain ⟨right, readRight, rightValue⟩ := WireFieldReader.spec_success (Array.index_usize_spec expected i expectedInside)
    obtain ⟨next, ranNext, nextValue⟩ := next_byte i n inside
    have leftDrop := List.drop_eq_getElem_cons headInside
    have rightDrop := List.drop_eq_getElem_cons expectedInside
    unfold equal_header_bytes_loop
    rw [loop]
    by_cases same : head.val[i.val] = expected.val[i.val]
    · have eq : left = right := leftValue.trans (same.trans rightValue.symm)
      simp only [equal_header_bytes_loop.body, active, ↓reduceIte, readLeft, readRight, ranNext, bind_ok,
        eq, decide_true]
      change equal_header_bytes_loop head expected next true = _
      rw [ih next (by omega), nextValue]
      have related : head.val.drop i.val = expected.val.drop i.val ↔
          head.val.drop (i.val + 1) = expected.val.drop (i.val + 1) := by
        constructor
        · intro equal
          exact (List.cons.inj (leftDrop.symm.trans (equal.trans rightDrop))).2
        · intro equal
          exact leftDrop.trans ((congrArg₂ List.cons same equal).trans rightDrop.symm)
      simp only [related]
    · have ne : left ≠ right := fun eq => same (leftValue.symm.trans (eq.trans rightValue))
      simp only [equal_header_bytes_loop.body, active, ↓reduceIte, readLeft, readRight, ranNext, bind_ok,
        ne, decide_false]
      change equal_header_bytes_loop head expected next false = _
      have different : head.val.drop i.val ≠ expected.val.drop i.val := by
        rw [leftDrop, rightDrop]
        intro equalLists
        exact same (List.cons.inj equalLists).1
      rw [header_equal_false]
      simp [different]

theorem native_header_bytes_equal {n : Usize} (head : Slice U8) (expected : Array U8 n)
    (length : head.length = n.val) :
    equal_header_bytes head expected = ok (decide (head.val = expected.val)) := by
  simpa [equal_header_bytes] using header_equal_from head expected length n.val 0#usize (by simp)

private theorem convert_header_truncated :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "truncated joint classifier frame") =
      ok "truncated joint classifier frame" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "truncated joint classifier frame")) =
      some "truncated joint classifier frame" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

private theorem convert_header_wrong :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "joint classifier frame header disagrees with run and transcript") =
      ok "joint classifier frame header disagrees with run and transcript" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "joint classifier frame header disagrees with run and transcript")) =
      some "joint classifier frame header disagrees with run and transcript" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

def headerField {n : Usize} (bytes : Slice U8) (expected : Array U8 n) :
    core.result.Result (Slice U8) String :=
  if n.val ≤ bytes.length then
    if (frameSlicePrefix bytes n).val = expected.val then .Ok (bytes.drop n)
    else .Err "joint classifier frame header disagrees with run and transcript"
  else .Err "truncated joint classifier frame"

theorem native_take_header_field {n : Usize} (bytes : Slice U8) (expected : Array U8 n) :
    take_header_field bytes expected = ok (headerField bytes expected) := by
  by_cases available : n.val ≤ bytes.length
  · have len : (frameSlicePrefix bytes n).length = n.val := by
      simp [frameSlicePrefix, Slice.from_val, Slice.length, Nat.min_eq_left available]
    rw [take_header_field]
    simp [core.slice.Slice.split_at_checked, available, native_header_bytes_equal _ _ len, headerField,
      core.result.Result.Insts.CoreOpsTry.branch, convert_header_wrong]
    split <;> rfl
  · simp [take_header_field, core.slice.Slice.split_at_checked, headerField, available,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      convert_header_truncated]

theorem header_field_ok {n : Usize} (bytes rest : Slice U8) (expected : Array U8 n) :
    headerField bytes expected = .Ok rest ↔ bytes.val = expected.val ++ rest.val := by
  constructor
  · intro parsed
    unfold headerField at parsed
    split at parsed
    · split at parsed
      · rename_i matched
        have tail : bytes.drop n = rest := by simpa only [core.result.Result.Ok.injEq] using parsed
        have front : bytes.val.take n.val = expected.val := by
          simpa only [frameSlicePrefix, Slice.from_val] using matched
        have suffix : bytes.val.drop n.val = rest.val := by
          simpa only [Slice.drop, Slice.from_val] using congrArg Slice.val tail
        rw [← front, ← suffix, List.take_append_drop]
      · cases parsed
    · cases parsed
  · intro layout
    have size : expected.val.length = n.val := Array.length_eq expected
    have inside : n.val ≤ bytes.length := by rw [Slice.length, layout, List.length_append, size]; omega
    have front : (frameSlicePrefix bytes n).val = expected.val := by
      simp only [frameSlicePrefix, Slice.from_val, layout, ← size, List.take_left]
    have tail : bytes.drop n = rest := by
      apply Slice.ext
      simp only [Slice.drop, Slice.from_val, layout, ← size, List.drop_left]
    simp only [headerField, inside, front, tail, ite_true]

end JointFrame

#print axioms JointFrame.native_header_bytes_equal
#print axioms JointFrame.native_take_header_field
