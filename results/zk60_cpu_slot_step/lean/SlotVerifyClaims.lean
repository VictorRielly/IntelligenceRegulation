import SlotVerifyTerminals
import ZK60Formal.SlotW16Ir

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (toWord fromWord values next_index slice_read indexed_loop toWord_fromWord add_run mul_run)
open ZK60.Exec (Fp2)
open ZK60.Exec.Slot (TabV privCount claimedW)

private theorem private_count_loop_refines (tables : Slice Table) (remaining : Nat) :
    ∀ (count i : Std.Usize), i.val + remaining = tables.length → count.val + remaining ≤ Usize.max →
      ∃ result, slot_ir_eval.private_count_loop tables count i = ok result ∧
        result.val = count.val + privCount ((tables.val.drop i.val).map modelTable) := by
  induction remaining with
  | zero =>
    intro count i size _
    have doneHere : ¬ i < tables.len := by change ¬ i.val < tables.length; omega
    have empty : tables.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨count, ?_, by simp [empty, privCount]⟩
    unfold slot_ir_eval.private_count_loop
    rw [loop]
    simp [slot_ir_eval.private_count_loop.body, doneHere]
  | succ remaining ih =>
    intro count i size capacity
    have more : i < tables.len := by change i.val < tables.length; omega
    have index : i.val < tables.length := more
    let table := tables.val[i.val]
    let privateTable := (modelTable table).isPriv
    have getTable : Slice.index_usize tables i = ok table := slice_read tables i index
    have hCount : count.val < Usize.max := by omega
    obtain ⟨nextCount, runCount, nextCountVal⟩ :
        ∃ x : Std.Usize, (if privateTable then count + 1#usize else ok count) = ok x ∧
          x.val = count.val + privateTable.toNat := by
      cases h : privateTable with
      | true =>
        obtain ⟨x, run, hx⟩ := next_index count Usize.max hCount le_rfl
        exact ⟨x, by simpa [h] using run, by simpa [h] using hx⟩
      | false => exact ⟨count, by simp, by simp⟩
    obtain ⟨next, inc, nextVal⟩ := next_index i tables.length index tables.length_ineq
    have call : slot_ir_eval.private_count_loop.body tables count i = ok (cont (nextCount, next)) := by
      simp only [slot_ir_eval.private_count_loop.body, more, ↓reduceIte, getTable, bind_ok, inc]
      cases ht : table <;> simp [privateTable, ht, modelTable, TabV.isPriv] at runCount ⊢ <;> simp [runCount]
    have cap : nextCount.val + remaining ≤ Usize.max := by
      cases h : privateTable <;> simp [h] at nextCountVal <;> omega
    obtain ⟨result, rest, resultCount⟩ := ih nextCount next (by omega) cap
    have read : tables.val.drop i.val = table :: tables.val.drop (i.val + 1) := List.drop_eq_getElem_cons index
    refine ⟨result, ?_, ?_⟩
    · unfold slot_ir_eval.private_count_loop
      rw [loop]
      simp only [call, bind_ok]
      exact rest
    · rw [resultCount, nextCountVal, nextVal, read, List.map_cons]
      cases h : privateTable <;> simp [privCount, ← show privateTable = (modelTable table).isPriv from rfl,
        h, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem private_count_refines (tables : Slice Table) :
    ∃ count, slot_ir_eval.private_count tables = ok count ∧ count.val = privCount (tables.val.map modelTable) := by
  simpa [slot_ir_eval.private_count] using private_count_loop_refines tables tables.length 0#usize 0#usize
    (by simp) (by simp)

abbrev Hosted := Std.Usize × field.Fp2

def modelHosted (entry : Hosted) : Nat × Fp2 := (entry.1.val, toWord entry.2)

theorem claimed_sum_refines (scalar : field.Fp2) (hosted : Slice Hosted) (prior : Slice field.Fp2)
    (inRange : ∀ entry ∈ hosted.val, entry.1.val < prior.length) :
    slot_ir_eval.claimed_sum scalar hosted prior =
      ok (fromWord (claimedW (toWord scalar) (hosted.val.map modelHosted) (values prior))) := by
  let step := fun (claim : Fp2) (entry : Hosted) =>
    claim.add ((toWord entry.2).mul ((values prior).getD entry.1.val Fp2.zero))
  let inv := fun (_ : Nat) (native : field.Fp2) (word : Fp2) => native = fromWord word
  have doneAt (native i) (stop : i.val = hosted.length) :
      slot_ir_eval.claimed_sum_loop.body hosted prior native i = ok (done native) := by
    have last : ¬ i < hosted.len := by change ¬ i.val < hosted.length; omega
    simp [slot_ir_eval.claimed_sum_loop.body, last]
  have advance (native i word) (h : i.val < hosted.length) (related : inv i.val native word) :
      ∃ next k, slot_ir_eval.claimed_sum_loop.body hosted prior native i = ok (cont (next, k)) ∧
        k.val = i.val + 1 ∧ inv k.val next (step word hosted.val[i.val]) := by
    have more : i < hosted.len := h
    let entry := hosted.val[i.val]
    have entryMember : entry ∈ hosted.val := List.getElem_mem _
    have inBounds : entry.1.val < prior.length := inRange entry entryMember
    have readHosted : Slice.index_usize hosted i = ok entry := slice_read hosted i h
    let prev := prior.val[entry.1.val]
    have readPrior : Slice.index_usize prior entry.1 = ok prev := slice_read prior entry.1 inBounds
    have idxModel : (values prior).getD entry.1.val Fp2.zero = toWord prev := by
      have bound : entry.1.val < (values prior).length := by simpa [values] using inBounds
      rw [List.getD_eq_getElem _ _ bound, List.getElem_map]
    obtain ⟨next, inc, nextIndex⟩ := next_index i hosted.length h hosted.length_ineq
    refine ⟨fromWord (step word entry), next, ?_, nextIndex, rfl⟩
    change native = fromWord word at related
    simp only [slot_ir_eval.claimed_sum_loop.body, more, ↓reduceIte, readHosted, bind_ok]
    change (do
      let f ← Slice.index_usize prior entry.1
      let weighted ← field.Fp2.mul entry.2 f
      let output ← field.Fp2.add native weighted
      let j ← i + 1#usize
      ok (cont (output, j))) = _
    simp only [bind_tc_ok, readPrior,
      mul_run, add_run, related, toWord_fromWord, inc, step, idxModel]
  have initial : inv 0 scalar (toWord scalar) := by
    cases scalar
    rfl
  obtain ⟨result, run, eq⟩ := indexed_loop hosted.val step
    (fun (s, i) => slot_ir_eval.claimed_sum_loop.body hosted prior s i) inv doneAt advance hosted.length
    scalar 0#usize (toWord scalar) (by simp) initial
  unfold slot_ir_eval.claimed_sum slot_ir_eval.claimed_sum_loop
  rw [run]
  congr 1
  simpa [inv, step, modelHosted, claimedW, List.foldl_map] using eq

end SlotVerify

#print axioms SlotVerify.private_count_refines
#print axioms SlotVerify.claimed_sum_refines
