import SlotConstDefinitionLeaves

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec.Block

theorem read_bit_view (words : Slice U64) :
    ReaderImplements words (definition.take_bit words) readBool Eq := by
  intro start item tail parsed
  cases source : codeSuffix words start with
  | nil => simp [source, readBool, word, Bind.bind] at parsed
  | cons tag rest =>
    have head : word (codeSuffix words start) = some (tag, rest) := by simp [source, word]
    obtain ⟨opcode, finish, ran, asTag, progress, safe, next⟩ := take_word_view words start tag rest head
    rw [source] at parsed
    rcases tag with _ | _ | tag
    · have result : (false, rest) = (item, tail) := by
        simpa [readBool, word, Bind.bind, Pure.pure] using parsed
      have byte : opcode = (0#u64) := UScalar.eq_of_val_eq asTag
      refine ⟨false, finish, ?_, congrArg Prod.fst result, progress, safe,
        next.trans (congrArg Prod.snd result)⟩
      simp [definition.take_bit, ran, byte, UScalar.ofNatCore]
    · have result : (true, rest) = (item, tail) := by
        simpa [readBool, word, Bind.bind, Pure.pure] using parsed
      have byte : opcode = (1#u64) := UScalar.eq_of_val_eq asTag
      refine ⟨true, finish, ?_, congrArg Prod.fst result, progress, safe,
        next.trans (congrArg Prod.snd result)⟩
      simp [definition.take_bit, ran, byte, UScalar.ofNatCore]
    · simp [readBool, word, Bind.bind, reject] at parsed

def SliceModels (runtime : Usize × Bool) (model : Nat × Bool) : Prop :=
  runtime.1.val = model.1 ∧ runtime.2 = model.2

def readSliceModel : Reader (Nat × Bool) := do
  pure (← word, ← readBool)

theorem read_private_slice_view (words : Slice U64) (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_private_slice words) readSliceModel SliceModels := by
  intro start item tail parsed
  have equation : (do
    let (offset, rest) ← word (codeSuffix words start)
    let (imaginary, after) ← readBool rest
    pure ((offset, imaginary), after)) = some (item, tail) := parsed
  obtain ⟨⟨offset, rest⟩, head, following⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨⟨imaginary, after⟩, readBit, output⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
  subst item tail
  obtain ⟨nativeOffset, middle, ran, offsetEq, progress, _, view⟩ :=
    take_index_view words small start offset rest head
  obtain ⟨nativeImag, finish, bitRan, bitEq, advanced, safe, left⟩ :=
    read_bit_view words middle imaginary after (view.symm ▸ readBit)
  exact ⟨⟨nativeOffset, nativeImag⟩, finish, by simp [definition.read_private_slice, ran, bitRan],
    ⟨offsetEq, bitEq⟩, by omega, safe, left⟩

def readIndexedModel (calibration : Calibration) : Reader (Nat × Sym) := do
  pure (← word, ← readCheckedSym calibration)

theorem read_indexed_expression_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_indexed_expression words) (readIndexedModel calibration)
      (fun runtime model => runtime.1.val = model.1 ∧ ExpressionModels calibration words runtime.2 model.2) := by
  intro start item tail parsed
  have equation : (do
    let (index, rest) ← word (codeSuffix words start)
    let (expression, after) ← readCheckedSym calibration rest
    pure ((index, expression), after)) = some (item, tail) := parsed
  obtain ⟨⟨index, rest⟩, head, following⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨⟨expression, after⟩, readExpr, output⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
  subst item tail
  obtain ⟨nativeIndex, middle, ran, indexEq, progress, _, view⟩ :=
    take_index_view words small start index rest head
  obtain ⟨nativeExpr, finish, exprRan, related, advanced, safe, left⟩ :=
    expression_reader calibration words middle expression after (view.symm ▸ readExpr)
  exact ⟨⟨nativeIndex, nativeExpr⟩, finish, by simp [definition.read_indexed_expression, ran, exprRan],
    ⟨indexEq, related⟩, by omega, safe, left⟩

def readAffineEntryModel (calibration : Calibration) : Reader (Sym × Nat) := do
  let (index, expression) ← readIndexedModel calibration
  pure (expression, index)

theorem read_affine_entry_view (calibration : Calibration) (words : Slice U64)
    (small : ReaderWordsFit words) :
    ReaderImplements words (definition.read_affine_entry words) (readAffineEntryModel calibration)
      (fun runtime model => ExpressionModels calibration words runtime.1 model.1 ∧ runtime.2.val = model.2) := by
  intro start item tail parsed
  have equation : (do
    let ((index, value), rest) ← readIndexedModel calibration (codeSuffix words start)
    pure ((value, index), rest)) = some (item, tail) := parsed
  obtain ⟨⟨⟨index, expression⟩, rest⟩, first, output⟩ := Option.bind_eq_some_iff.mp equation
  obtain ⟨sameItem, sameTail⟩ := Prod.mk.inj (Option.some.inj output)
  subst item tail
  obtain ⟨⟨nativeIndex, nativeExpr⟩, finish, ran, related, advanced, safe, left⟩ :=
    read_indexed_expression_view calibration words small start (index, expression) rest first
  exact ⟨⟨nativeExpr, nativeIndex⟩, finish, by simp [definition.read_affine_entry, ran],
    ⟨related.2, related.1⟩, advanced, safe, left⟩

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.read_bit_view
#print axioms SlotVerify.TableBuilder.Native.read_private_slice_view
#print axioms SlotVerify.TableBuilder.Native.read_indexed_expression_view
#print axioms SlotVerify.TableBuilder.Native.read_affine_entry_view
