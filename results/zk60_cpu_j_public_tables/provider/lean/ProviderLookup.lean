import ProviderVector
import LookupPublic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace SlotVerify.InstalledPublic

open Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (indexed_loop next_index)
open alloc.vec (Vec)

theorem lookup_vector (input : lookup_tables.LookupInputs) (expected : Nat → List ZK60.Exec.Fp2)
    (tableAt : ∀ index : Usize, index.val < 25 →
      ∃ output, lookup_tables.lookup_table input index = ok (.Ok output) ∧
        output.val.map SlotIrEval.toWord = expected index.val) :
    ∃ output, public_table_provider.lookup_tables input = ok output ∧ TablesMatch output 25 expected := by
  let indices := List.range 25
  let body := fun (state : PublicVector × Usize) =>
    public_table_provider.lookup_tables_loop.body input.exp input.activation input.groups input.beta input.gamma
      state.1 state.2
  let inv := fun (n : Nat) (out : PublicVector) (_ : Unit) => TablesMatch out n expected
  have size : (25#usize).val = 25 := by scalar_tac
  have room : 25 ≤ Usize.max := by scalar_tac
  have endAt (out : PublicVector) (index : Usize) (endIndex : index.val = indices.length) :
      body (out, index) = ok (done out) := by
    have stopped : ¬ index < 25#usize := by change ¬ index.val < (25#usize).val; rw [endIndex, size]; decide
    simp only [body, public_table_provider.lookup_tables_loop.body, stopped, ↓reduceIte]
  have advance (out : PublicVector) (index : Usize) (ignored : Unit)
      (inside : index.val < indices.length) (old : inv index.val out ignored) :
      ∃ next k, body (out, index) = ok (cont (next, k)) ∧ k.val = index.val + 1 ∧
        inv k.val next () := by
    have below : index.val < 25 := inside
    have active : index < 25#usize := by change index.val < (25#usize).val; rwa [size]
    obtain ⟨row, ran, words⟩ := tableAt index below
    obtain ⟨next, pushed, values⟩ := vector_push out (some row) (old.1.symm ▸ below)
    obtain ⟨k, increment, moved⟩ := next_index index 25 below room
    have eta : lookup_tables.LookupInputs.mk input.exp input.activation input.groups input.beta input.gamma =
        input := by cases input; rfl
    refine ⟨next, k, ?_, moved, ?_⟩
    · simp only [body, public_table_provider.lookup_tables_loop.body, active, ↓reduceIte,
        eta, ran, public_table_provider.supplied, pushed, increment, bind_ok]
    · refine ⟨by simp only [values, List.length_append, old.1, moved, List.length_singleton], ?_⟩
      intro ordinal readable
      by_cases before : ordinal < index.val
      · obtain ⟨v, seen, exactWords⟩ := old.2 ordinal before
        exact ⟨v, by rwa [values, List.getElem?_append_left (old.1.symm ▸ before)], exactWords⟩
      · have last : ordinal = index.val := by omega
        subst ordinal
        refine ⟨row, ?_, words⟩
        rw [values, List.getElem?_append_right old.1.le, old.1, Nat.sub_self]
        rfl
  let start : PublicVector := Vec.with_capacity (Option TableValues) 25#usize
  obtain ⟨out, ran, words⟩ := indexed_loop indices (fun _ _ => ()) body inv endAt advance indices.length
    start 0#usize () (by simp) (no_table_match expected)
  exact ⟨out, ran, words⟩

end SlotVerify.InstalledPublic

#print axioms SlotVerify.InstalledPublic.lookup_vector
