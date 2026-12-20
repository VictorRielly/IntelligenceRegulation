import SlotConstEvalField
import SlotConstEvalSpec
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (spec_success next_index slice_read)

theorem usizeFits (x : Usize) : x.val ≤ Usize.max := by
  rw [Usize.max, Usize.numBits]
  exact Nat.le_pred_of_lt x.hBounds

theorem take_run (words : Slice U64) (cursor : Usize) (inside : cursor.val < words.length) :
    ∃ next, take words cursor = ok (some words.val[cursor.val], next) ∧ next.val = cursor.val + 1 := by
  have space : words.length ≤ Usize.max := words.property
  obtain ⟨next, increment, index⟩ := next_index cursor words.length inside space
  have bounded : ¬ cursor ≥ Slice.len words := by
    change ¬ (Slice.len words).val ≤ cursor.val
    rw [Slice.len_val]
    exact Nat.not_le.mpr inside
  exact ⟨next, by simp only [take, bounded, ↓reduceIte, slice_read words cursor inside, increment, bind_ok], index⟩

theorem take_end (words : Slice U64) (cursor : Usize) (outside : words.length ≤ cursor.val) :
    take words cursor = ok (none, cursor) := by
  have bounded : cursor ≥ Slice.len words := by
    change (Slice.len words).val ≤ cursor.val
    rwa [Slice.len_val]
  simp only [take, bounded, ↓reduceIte]

end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.take_run
#print axioms SlotVerify.TableBuilder.Native.take_end
