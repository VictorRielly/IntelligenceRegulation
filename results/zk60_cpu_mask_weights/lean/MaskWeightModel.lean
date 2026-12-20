import SlotIrEvalBridge
import ZK60Formal.ExecOpeningM

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskWeights

open Aeneas.Std slot_ir_eval
open SlotIrEval (toWord)
open ZK60.Exec (Fp2 addPrefix addRow cwStep combinedWeights mMsg)

def modelFunctional (f : accumulator.Functional) : ZK60.Exec.MaskFunctional :=
  ⟨f.weights.val.map (fun term => (term.1.val, term.2.val.map toWord)), toWord f.value⟩

/-- The native assertion concerns verifier-owned terms, before receipt guards run. -/
def FunctionalShape (specs : List (Nat × Nat)) (f : accumulator.Functional) : Prop :=
  ∀ term ∈ f.weights.val,
    ∃ nv degree, specs[term.1.val]? = some (nv, degree) ∧
      term.2.length = nv * degree + 2 ∧ nv * degree + 2 ≤ mMsg

theorem addPrefix_length (scale : Fp2) (row weights : List Fp2) :
    (addPrefix scale row weights).length = row.length := by
  induction row generalizing weights with
  | nil => cases weights <;> rfl
  | cons a row ih => cases weights <;> simp [addPrefix, ih]

theorem addPrefix_after (scale : Fp2) (row weights : List Fp2) (j : Nat)
    (after : weights.length ≤ j) (within : j < row.length) :
    (addPrefix scale row weights)[j]'(by rw [addPrefix_length]; exact within) = row[j] := by
  induction row generalizing weights j with
  | nil => simp at within
  | cons a row ih =>
    cases weights with
    | nil => rfl
    | cons x weights =>
      cases j with
      | zero => simp at after
      | succ j =>
        simp only [addPrefix, List.getElem_cons_succ]
        exact ih weights j (by simpa using after) (by simpa using within)

theorem addPrefix_take_next (scale : Fp2) (row weights : List Fp2) (j : Nat)
    (within : j < weights.length) (fits : weights.length ≤ row.length) :
    addPrefix scale row (weights.take (j + 1)) =
      (addPrefix scale row (weights.take j)).set j
        ((row[j]'(by omega)).add (scale.mul weights[j])) := by
  induction j generalizing row weights with
  | zero =>
    cases row with
    | nil => simp only [List.length_nil] at fits; omega
    | cons a row =>
      cases weights with
      | nil => simp at within
      | cons x weights => simp [addPrefix]
  | succ j ih =>
    cases row with
    | nil => simp only [List.length_nil] at fits; omega
    | cons a row =>
      cases weights with
      | nil => simp at within
      | cons x weights =>
        simpa [addPrefix] using congrArg (List.cons (a.add (scale.mul x)))
          (ih row weights (by simpa using within) (by simpa using fits))

theorem addRow_length (scale : Fp2) (weights : List Fp2) (rows : List (List Fp2)) (index : Nat) :
    (addRow scale weights rows index).length = rows.length := by
  induction rows generalizing index with
  | nil => rfl
  | cons row rows ih => cases index <;> simp [addRow, ih]

theorem addRow_set (scale : Fp2) (weights : List Fp2) (rows : List (List Fp2)) (index : Nat)
    (within : index < rows.length) :
    addRow scale weights rows index = rows.set index (addPrefix scale rows[index] weights) := by
  induction rows generalizing index with
  | nil => simp at within
  | cons row rows ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [addRow] using congrArg (List.cons row) (ih index (by simpa using within))

theorem addRow_width (scale : Fp2) (weights : List Fp2) (rows : List (List Fp2)) (index width : Nat)
    (shape : ∀ row ∈ rows, row.length = width) :
    ∀ row ∈ addRow scale weights rows index, row.length = width := by
  induction rows generalizing index with
  | nil => simp [addRow]
  | cons row rows ih =>
    have head := shape row (by simp)
    have tail : ∀ r ∈ rows, r.length = width := fun r mem => shape r (by simp [mem])
    cases index with
    | zero => simpa [addRow, addPrefix_length] using And.intro head tail
    | succ index => simpa [addRow] using And.intro head (ih index tail)

end SlotVerify.MaskWeights

#print axioms SlotVerify.MaskWeights.addPrefix_length
#print axioms SlotVerify.MaskWeights.addPrefix_after
#print axioms SlotVerify.MaskWeights.addPrefix_take_next
#print axioms SlotVerify.MaskWeights.addRow_length
#print axioms SlotVerify.MaskWeights.addRow_set
#print axioms SlotVerify.MaskWeights.addRow_width
