import SlotVerifyField
import TowerTermWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord next_index slice_read)
open alloc.vec (Vec)

abbrev WordKey := Nat × Nat × Option (List Fp2)

def modelKey (t : merged_terms.PreparedTerm) : WordKey :=
  (t.column.val, t.len.val, t.point.map fun p => p.val.map toWord)

def modelTerm (t : merged_terms.PreparedTerm) : WordKey × Fp2 :=
  (modelKey t, toWord t.amount)

private theorem same_coordinates_refines (a b : Slice field.Fp2) :
    merged_terms.same_coordinates a b = ok (decide (a.val.map toWord = b.val.map toWord)) := by
  by_cases same : a.len = b.len
  · have size : a.length = b.length := congrArg UScalar.val same
    have run (remaining : Nat) : ∀ (i : Usize), i.val + remaining = a.length →
        merged_terms.same_coordinates_loop a b i =
          ok (decide ((a.val.drop i.val).map toWord = (b.val.drop i.val).map toWord)) := by
      induction remaining with
      | zero =>
        intro i done
        have stop : ¬ i < a.len := by
          change ¬ i.val < a.length
          omega
        have ea : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done.ge)
        have eb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa [← size] using done.ge)
        unfold merged_terms.same_coordinates_loop
        rw [loop]
        simp [merged_terms.same_coordinates_loop.body, stop, ea, eb]
      | succ remaining ih =>
        intro i physical
        have active : i.val < a.length := by omega
        have live : i < a.len := active
        have right : i.val < b.length := by omega
        let x := a.val[i.val]
        let y := b.val[i.val]
        have readA : Slice.index_usize a i = ok x := slice_read a i active
        have readB : Slice.index_usize b i = ok y := slice_read b i right
        have peelA : a.val.drop i.val = x :: a.val.drop (i.val + 1) := List.drop_eq_getElem_cons active
        have peelB : b.val.drop i.val = y :: b.val.drop (i.val + 1) := List.drop_eq_getElem_cons right
        by_cases sameWord : toWord x = toWord y
        · obtain ⟨j, inc, jVal⟩ := next_index i a.length active a.length_ineq
          have next : merged_terms.same_coordinates_loop.body a b i = ok (cont j) := by
            simp [merged_terms.same_coordinates_loop.body, live, readA, readB,
              core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run, sameWord, inc]
          unfold merged_terms.same_coordinates_loop
          rw [loop]
          simp only [next, bind_ok]
          change merged_terms.same_coordinates_loop a b j = _
          rw [ih j (by omega), jVal, peelA, peelB]
          simp [sameWord]
        · unfold merged_terms.same_coordinates_loop
          rw [loop]
          simp [merged_terms.same_coordinates_loop.body, live, readA, readB,
            core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run, sameWord, peelA, peelB]
    have initial := run a.length 0#usize (show (0#usize).val + a.length = a.length from Nat.zero_add _)
    simpa only [merged_terms.same_coordinates, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show (0#usize).val = 0 from rfl, List.drop_zero] using initial
  · have different : a.val.map toWord ≠ b.val.map toWord := by
      intro eq
      apply same
      apply UScalar.eq_of_val_eq
      change a.val.length = b.val.length
      simpa only [List.length_map] using congrArg List.length eq
    simp [merged_terms.same_coordinates, same, different]

/-- Native key equality compares every point coordinate and the physical span. -/
theorem matches_key_refines (a b : merged_terms.PreparedTerm) :
    merged_terms.matches_key a b = ok (decide (modelKey a = modelKey b)) := by
  by_cases col : a.column = b.column
  · have colNat : a.column.val = b.column.val := congrArg UScalar.val col
    by_cases count : a.len = b.len
    · have countNat : a.len.val = b.len.val := congrArg UScalar.val count
      cases pa : a.point <;> cases pb : b.point
      all_goals simp [merged_terms.matches_key, col, count, pa, pb, modelKey, colNat, countNat,
        same_coordinates_refines, Vec.deref]
    · have no : a.len.val ≠ b.len.val := fun eq => count (UScalar.eq_of_val_eq eq)
      simp [merged_terms.matches_key, col, count, modelKey, colNat, no]
  · have no : a.column.val ≠ b.column.val := fun eq => col (UScalar.eq_of_val_eq eq)
    simp [merged_terms.matches_key, col, modelKey, no]

#print axioms matches_key_refines

end TowerTerm
