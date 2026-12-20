import TowerColumnNative

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace TowerColumn

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index spec_success)
open alloc.vec (Vec)

theorem a_words_refines (words : Slice U64) :
    ∃ out, old_columns.a_words words = ok out ∧ out.val = words.val := by
  have copy (rem : Nat) : ∀ (out : Vec field.Fp) (i : Usize), i.val + rem = words.length →
    out.val = words.val.take i.val →
    ∃ copied, old_columns.a_words_loop words out i = ok copied ∧ copied.val = words.val := by
    induction rem with
    | zero =>
      intro out i count view
      have stop : ¬ i < words.len := by change ¬ i.val < words.length; omega
      have full : words.length ≤ i.val := by omega
      refine ⟨out, ?_, view.trans (List.take_of_length_le full)⟩
      unfold old_columns.a_words_loop
      rw [loop]
      simp [old_columns.a_words_loop.body, stop]
    | succ rem ih =>
      intro out i count view
      have active : i.val < words.length := by omega
      have live : i < words.len := active
      let word := words.val[i.val]
      have read : Slice.index_usize words i = ok word := slice_read words i active
      have length : out.length = i.val := by
        simp only [Vec.length, view, List.length_take, Nat.min_eq_left active.le]
      have room : out.length < Usize.max := by
        have total : words.length ≤ Usize.max := words.length_ineq
        omega
      obtain ⟨extended, pushed, extendedView⟩ := spec_success (Vec.push_spec out word room)
      obtain ⟨j, inc, jVal⟩ := next_index i words.length active words.length_ineq
      have prefixView : extended.val = words.val.take j.val := by
        rw [extendedView, view, jVal, List.take_succ_eq_append_getElem active]
        rfl
      obtain ⟨copied, ran, looking⟩ := ih extended j (by omega) prefixView
      refine ⟨copied, ?_, looking⟩
      have step : old_columns.a_words_loop.body words out i = ok (cont (extended, j)) := by
        simp [old_columns.a_words_loop.body, live, read, pushed, inc]
      unfold old_columns.a_words_loop
      rw [loop]
      simp only [step, bind_ok]
      exact ran
  exact copy words.length (Vec.with_capacity field.Fp words.len) 0#usize (by simp) rfl

#print axioms a_words_refines

end TowerColumn
