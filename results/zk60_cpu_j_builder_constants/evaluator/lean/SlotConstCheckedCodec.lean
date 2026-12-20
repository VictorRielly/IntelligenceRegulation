import SlotConstCodec
import SlotConstEvalValidated

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

def readCheckedSym (calibration : Calibration) : Reader Sym
  | size :: rest =>
    let (program, tail) := rest.splitAt size
    if program.length = size then do
      let value ← checkedProgram calibration size program []
      some (value, tail)
    else none
  | [] => none

def decodeCheckedSlot (stage : StageInputs) (words : List Nat) : Option SlotS := do
  let (slot, rest) ← readSlotWith stage (readCheckedSym stage.calibration) words
  if rest.isEmpty then some slot else none

/-- A successful expression read identifies a word slice that the extracted
Rust evaluator accepts, when its field inputs represent the checked block. -/
theorem checkedExpression_run (calibration : Calibration) (words : Slice U64)
    (inputs : Inputs) (buffer : Slice field.Fp2) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (layout : DrawBufferMatches buffer hist slot draws) (canonical : HistCanon hist draws)
    (more : List Nat) (value : Sym)
    (parsed : readCheckedSym calibration
      (words.length :: (words.val.map UScalar.val ++ more)) = some (value, more)) :
    evaluate words inputs buffer = ok (some (fromWord (value.eval hist slot draws))) := by
  have split : (words.val.map UScalar.val ++ more).splitAt words.length =
      (words.val.map UScalar.val, more) := by
    have len : (words.val.map UScalar.val).length = words.length := by simp [Slice.length]
    rw [← len, List.splitAt_eq, List.take_append_length, List.drop_append_length]
  have length : (words.val.map UScalar.val).length = words.length := by simp [Slice.length]
  simp [readCheckedSym, split, length] at parsed
  cases checked : checkedProgram calibration words.length (words.val.map UScalar.val) [] with
  | none => simp [checked] at parsed
  | some result =>
    have exactValue : result = value := by simpa [checked] using parsed
    exact evaluate_checked words inputs buffer calibration hist slot draws fields layout canonical value
      (exactValue ▸ checked)

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.checkedExpression_run
