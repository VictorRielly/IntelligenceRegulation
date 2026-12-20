import MaskDirectField
import ZK60Formal.B6bTowerExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord slice_read next_index)
open ZK60.B6b.TowerExec

private def rawCanon (x : field.Fp2) : Bool :=
  decide (x.c0.val < field.P.val) && decide (x.c1.val < field.P.val)

private theorem rawCanon_eq (x : field.Fp2) : rawCanon x = canon (toWord x) := by
  rw [rawCanon, canon, field.P]
  rfl

private theorem canonical_step (words : Slice field.Fp2) (i next : Usize)
    (within : i.val < words.length) (inc : i + 1#usize = ok next) :
    base_arith.canonical_loop.body words i =
      if rawCanon words.val[i.val] then ok (cont next) else ok (done false) := by
  have more : i < words.len := within
  rw [base_arith.canonical_loop.body]
  simp only [more, ↓reduceIte, slice_read words i within, bind_ok]
  clear more
  change (if field.P.val ≤ words.val[i.val].c0.val then ok (done false)
    else if field.P.val ≤ words.val[i.val].c1.val then ok (done false)
    else do let k ← i + 1#usize; ok (cont k)) = _
  by_cases lo : words.val[i.val].c0.val < field.P.val
  · have noLo : ¬ field.P.val ≤ words.val[i.val].c0.val := by omega
    by_cases hi : words.val[i.val].c1.val < field.P.val
    · have noHi : ¬ field.P.val ≤ words.val[i.val].c1.val := by omega
      have good : rawCanon words.val[i.val] = true := by
        simp only [rawCanon, lo, hi, decide_true, Bool.true_and]
      rw [good]
      simp only [noLo, noHi, ↓reduceIte, inc, bind_ok]
    · have yesHi : field.P.val ≤ words.val[i.val].c1.val := by omega
      have bad : rawCanon words.val[i.val] = false := by
        change (decide (words.val[i.val].c0.val < field.P.val) &&
          decide (words.val[i.val].c1.val < field.P.val)) = false
        rw [decide_eq_false hi, Bool.and_false]
      rw [bad]
      simp only [noLo, yesHi, ↓reduceIte, Bool.false_eq_true]
  · have yesLo : field.P.val ≤ words.val[i.val].c0.val := by omega
    have bad : rawCanon words.val[i.val] = false := by
      change (decide (words.val[i.val].c0.val < field.P.val) &&
        decide (words.val[i.val].c1.val < field.P.val)) = false
      rw [decide_eq_false lo, Bool.false_and]
    rw [bad]
    simp only [yesLo, ↓reduceIte, Bool.false_eq_true]

private theorem canonical_loop_refines (words : Slice field.Fp2) (remaining : Nat) :
    ∀ i : Usize, i.val + remaining = words.length →
      base_arith.canonical_loop words i = ok ((words.val.drop i.val).all rawCanon) := by
  induction remaining with
  | zero =>
    intro i ending
    have stop : ¬ i < words.len := by change ¬ i.val < words.length; omega
    have empty : words.val.drop i.val = [] := List.drop_eq_nil_of_le (by
      change words.length ≤ i.val; omega)
    have doneNow : base_arith.canonical_loop.body words i = ok (done true) := by
      simp only [base_arith.canonical_loop.body, stop, ↓reduceIte]
    rw [base_arith.canonical_loop, loop]
    simp only [doneNow, bind_ok, empty, List.all_nil]
  | succ remaining ih =>
    intro i ending
    have within : i.val < words.length := by omega
    obtain ⟨next, inc, moved⟩ := next_index i words.length within words.length_ineq
    have step := canonical_step words i next within inc
    have rest := ih next (by omega)
    rw [base_arith.canonical_loop, loop]
    rw [step, List.drop_eq_getElem_cons within, List.all_cons]
    cases good : rawCanon words.val[i.val] with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]
    | true =>
      simp only [↓reduceIte, bind_ok, Bool.true_and]
      simpa only [base_arith.canonical_loop, moved] using rest

theorem canonical_refines (words : Slice field.Fp2) :
    base_arith.canonical words = ok ((words.val.map toWord).all canon) := by
  have run := canonical_loop_refines words words.length 0#usize (by simp)
  have predicate : rawCanon = canon ∘ toWord := by funext x; exact rawCanon_eq x
  simpa only [base_arith.canonical, show (0#usize).val = 0 from rfl,
    List.drop_zero, List.all_map, predicate] using run

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.canonical_refines
