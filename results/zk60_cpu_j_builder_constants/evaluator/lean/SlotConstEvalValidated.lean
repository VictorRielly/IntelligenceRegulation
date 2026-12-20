import SlotConstEvalDecode
import SlotConstEvalLoop

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

/-- A word list that parses within the evaluator's operand and stack limits. -/
def checkedProgram (calibration : Calibration) : Nat → List Nat → List Sym → Option Sym
  | _, [], [value] => some value
  | _, [], _ => none
  | 0, _ :: _, _ => none
  | fuel + 1, words, stack => do
    let (ins, rest) ← readInstr calibration words
    if InstructionFits ins then
      let next ← execInstr ins stack
      if next.length ≤ 16 then checkedProgram calibration fuel rest next else none
    else none

private theorem cursor_end (words : Slice U64) (cursor : Usize) (inside : cursor.val ≤ words.length)
    (view : codeSuffix words cursor = []) : cursor.val = words.length := by
  have absent : words.val.drop cursor.val = [] := by simpa [codeSuffix] using view
  have final : words.length ≤ cursor.val := List.drop_eq_nil_iff.mp absent
  omega

theorem checked_steps_of_program (nativeWords : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (layout : DrawBufferMatches buffer hist slot draws) (canonical : HistCanon hist draws)
    (fuel : Nat) (cursor : Usize) (inside : cursor.val ≤ nativeWords.length)
    (code : List Nat) (view : codeSuffix nativeWords cursor = code)
    (stack : List Sym) (result : Sym)
    (checked : checkedProgram calibration fuel code stack = some result) :
    CheckedSteps nativeWords inputs buffer hist slot draws cursor
      (stack.map (Sym.eval hist slot draws)) (result.eval hist slot draws) := by
  induction fuel generalizing cursor code stack with
  | zero =>
    cases code with
    | nil =>
      rcases stack with _ | ⟨value, _ | ⟨other, rest⟩⟩ <;>
        simp only [checkedProgram, reduceCtorEq, Option.some.injEq] at checked
      subst result
      exact .stop cursor (value.eval hist slot draws) (cursor_end nativeWords cursor inside view)
    | cons => simp [checkedProgram] at checked
  | succ fuel ih =>
    cases code with
    | nil =>
      rcases stack with _ | ⟨value, _ | ⟨other, rest⟩⟩ <;>
        simp only [checkedProgram, reduceCtorEq, Option.some.injEq] at checked
      subst result
      exact .stop cursor (value.eval hist slot draws) (cursor_end nativeWords cursor inside view)
    | cons word nextWords =>
      simp only [checkedProgram] at checked
      cases read : readInstr calibration (word :: nextWords) with
      | none => simp [read] at checked
      | some parsed =>
        obtain ⟨ins, remaining⟩ := parsed
        rw [read] at checked
        change (if InstructionFits ins then do
          let next ← execInstr ins stack
          if next.length ≤ 16 then checkedProgram calibration fuel remaining next else none
        else none) = some result at checked
        split at checked
        · rename_i operands
          cases applied : execInstr ins stack with
          | none => simp [applied] at checked
          | some next =>
            rw [applied] at checked
            change (if next.length ≤ 16 then checkedProgram calibration fuel remaining next else none) =
              some result at checked
            split at checked
            · rename_i fits
              obtain ⟨nextCursor, native, readNative, progress, safe, suffix, aligned⟩ :=
                instruction_of_decode nativeWords cursor inputs buffer hist slot draws calibration fields layout
                  (word :: nextWords) remaining ins view read operands
              have before : cursor.val < nativeWords.length := by omega
              have stackCanon : ∀ w ∈ stack.map (Sym.eval hist slot draws), w.Canon := by
                intro w member
                obtain ⟨sym, _, rfl⟩ := List.mem_map.mp member
                exact Sym.eval_canon canonical sym
              refine .step cursor nextCursor _ _ _ native ins before readNative aligned stackCanon
                (execValue_eq_of_execInstr hist slot draws ins stack next applied)
                (by simpa only [List.length_map]) ?_
              exact ih nextCursor safe remaining suffix next checked
            · contradiction
        · contradiction

theorem evaluate_checked (nativeWords : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (layout : DrawBufferMatches buffer hist slot draws) (canonical : HistCanon hist draws)
    (result : Sym) (accepts : checkedProgram calibration nativeWords.length
      (nativeWords.val.map UScalar.val) [] = some result) :
    evaluate nativeWords inputs buffer = ok (some (fromWord (result.eval hist slot draws))) := by
  apply evaluate_of_trace nativeWords inputs buffer calibration hist slot draws fields layout
  apply checked_steps_of_program nativeWords inputs buffer calibration hist slot draws fields layout canonical
    nativeWords.length 0#usize (by simp) (nativeWords.val.map UScalar.val) (by simp [codeSuffix])
    [] result accepts

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.evaluate_checked
