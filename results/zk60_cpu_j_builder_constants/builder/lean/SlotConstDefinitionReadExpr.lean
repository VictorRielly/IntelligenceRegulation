import SlotConstDefinitionRanges

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block

private theorem checked_read_parts (calibration : Calibration) (size : Nat) (rest tail : List Nat)
    (symbol : Sym) (parsed : readCheckedSym calibration (size :: rest) = some (symbol, tail)) :
    size ≤ rest.length ∧
      checkedProgram calibration size (rest.take size) [] = some symbol ∧ rest.drop size = tail := by
  simp only [readCheckedSym, List.splitAt_eq] at parsed
  change (if (rest.take size).length = size then
      (checkedProgram calibration size (rest.take size) []).bind (fun value => some (value, rest.drop size))
    else none) = some (symbol, tail) at parsed
  split at parsed
  · rename_i sameLength
    have sizeBound : size ≤ rest.length := by rw [List.length_take] at sameLength; omega
    obtain ⟨value, read, output⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨sameValue, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
    subst value
    exact ⟨sizeBound, read, sameTail⟩
  · contradiction

/-- A successful checked symbolic read uses the same bytes as the native
expression range and leaves the native cursor at the next model word. -/
theorem read_expression_view (calibration : Calibration) (words : Slice U64) (cursor : Usize)
    (symbol : Sym) (tail : List Nat)
    (parsed : readCheckedSym calibration (codeSuffix words cursor) = some (symbol, tail)) :
    ∃ expression finish,
      definition.read_expression words cursor = ok (some expression, finish) ∧
      ExpressionWithin words expression ∧
      checkedProgram calibration (expression.end.val - expression.start.val)
        ((expressionWords words expression).map UScalar.val) [] = some symbol ∧
      cursor.val < finish.val ∧ finish.val ≤ words.length ∧ codeSuffix words finish = tail := by
  have inside : cursor.val < words.length := by
    by_contra outside
    have nil : words.val.drop cursor.val = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    simp [codeSuffix, nil, readCheckedSym] at parsed
  let size := words.val[cursor.val].val
  let rest := (words.val.drop (cursor.val + 1)).map UScalar.val
  have source : codeSuffix words cursor = size :: rest := by
    unfold codeSuffix
    rw [List.drop_eq_getElem_cons inside, List.map_cons]
  obtain ⟨bound, checked, remainder⟩ :=
    checked_read_parts calibration size rest tail symbol (source ▸ parsed)
  have remaining : rest.length = words.length - (cursor.val + 1) := by
    simp [rest, Slice.length]
  have maxSize : size ≤ Usize.max := by
    have maxWords : words.length ≤ Usize.max := words.property
    omega
  obtain ⟨nativeSize, start, sizeWord, sizeVal, startVal⟩ :=
    take_index_run words cursor inside maxSize
  have available : start.val + nativeSize.val ≤ words.length := by
    change nativeSize.val = size at sizeVal
    omega
  obtain ⟨finish, read, finishVal, within⟩ := read_expression_run words cursor start nativeSize sizeWord available
  have actualSize : finish.val - start.val = size := by
    change nativeSize.val = size at sizeVal
    omega
  have range : (expressionWords words ⟨start, finish⟩).map UScalar.val = rest.take size := by
    change ((words.val.drop start.val).take (finish.val - start.val)).map UScalar.val = _
    rw [actualSize, startVal, List.map_take]
  refine ⟨⟨start, finish⟩, finish, read, within, ?_, by omega, by omega, ?_⟩
  · change checkedProgram calibration (finish.val - start.val)
      ((expressionWords words ⟨start, finish⟩).map UScalar.val) [] = some symbol
    rw [actualSize, range]
    exact checked
  · rw [← remainder]
    change nativeSize.val = size at sizeVal
    have position : finish.val = cursor.val + 1 + size := by omega
    change (words.val.drop finish.val).map UScalar.val = rest.drop size
    simp [rest, ← List.map_drop, List.drop_drop, position, Nat.add_comm]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.read_expression_view
