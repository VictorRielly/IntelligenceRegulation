import SlotConstEvalInputs

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result slot_table_eval
open ZK60.Exec ZK60.Exec.Block

/-- The source words of the current Rust reader position. -/
def codeSuffix (words : Slice U64) (cursor : Usize) : List Nat :=
  (words.val.drop cursor.val).map UScalar.val

theorem take_code_run (words : Slice U64) (cursor : Usize) (head : Nat) (tail : List Nat)
    (view : codeSuffix words cursor = head :: tail) :
    ∃ next literal, take words cursor = ok (some literal, next) ∧
      next.val = cursor.val + 1 ∧ literal.val = head ∧ codeSuffix words next = tail := by
  have inside : cursor.val < words.length := by
    by_contra outside
    have nil : words.val.drop cursor.val = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    simp [codeSuffix, nil] at view
  obtain ⟨next, run, index⟩ := take_run words cursor inside
  have seen : words.val[cursor.val].val :: codeSuffix words next = head :: tail := by
    unfold codeSuffix at view ⊢
    rw [List.drop_eq_getElem_cons inside, List.map_cons, ← index] at view
    exact view
  obtain ⟨same, rest⟩ := List.cons.inj seen
  exact ⟨next, words.val[cursor.val], run, index, same, rest⟩

/-- The two forms of an instruction agree on its operation and its operand. -/
def InstructionMatches (hist : Hist) (slot : Nat) (draws : List Fp2) :
    Instruction → Instr → Prop
  | .Push value, .push sym => toWord value = sym.eval hist slot draws
  | .Add, .add | .Sub, .sub | .Mul, .mul | .Neg, .neg => True
  | .Pow exponent, .pow n => exponent.val = n
  | _, _ => False

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.take_code_run
