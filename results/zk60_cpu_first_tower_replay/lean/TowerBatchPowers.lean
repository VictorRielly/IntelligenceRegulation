import SlotVerifyField
import ZK60Formal.B6bTowerExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace TowerBatch

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (powSeq vadd)
open D102.FieldBridge (toExecFp)
open SlotVerify (spec_success)
open SlotIrEval (toWord fromWord toWord_fromWord next_index slice_read)

theorem add_powers_refines (weights : Slice field.Fp2) (z : field.Fp) (power : field.Fp2) :
    ∃ out, first_batch.add_powers weights z power = ok out ∧ out.length = weights.length ∧
      out.val.map toWord = vadd (weights.val.map toWord) (powSeq (toWord power) (toExecFp z) weights.length) := by
  have add (remaining : Nat) : ∀ (start : Slice field.Fp2) (cur : field.Fp2) (i : Usize),
      i.val + remaining = start.length →
      ∃ finished, first_batch.add_powers_loop start z cur i = ok finished ∧
        finished.length = start.length ∧
        finished.val.map toWord = (start.val.take i.val).map toWord ++
          vadd ((start.val.drop i.val).map toWord) (powSeq (toWord cur) (toExecFp z) remaining) := by
    induction remaining with
    | zero =>
      intro start cur i done
      have stop : ¬ i < start.len := by
        change ¬ i.val < start.length
        omega
      have size : start.val.length = i.val := by
        change i.val + 0 = start.val.length at done
        omega
      refine ⟨start, ?_, rfl, by simp [powSeq, vadd, List.take_of_length_le size.le]⟩
      unfold first_batch.add_powers_loop
      rw [loop]
      simp [first_batch.add_powers_loop.body, stop]
    | succ remaining ih =>
      intro start cur i count
      have active : i.val < start.length := by omega
      have live : i < start.len := active
      let word := start.val[i.val]
      have read : Slice.index_usize start i = ok word := slice_read start i active
      let newWord := fromWord ((toWord word).add (toWord cur))
      let nextPower := fromWord ((toWord cur).mulBase (toExecFp z))
      let updated := start.set i newWord
      obtain ⟨dest, ran, content⟩ := spec_success (Slice.update_spec start i newWord active)
      have update : Slice.update start i newWord = ok updated := ran.trans (congrArg Result.ok content)
      have setVal : updated.val = start.val.set i.val newWord := Slice.set_val_eq _ _ _
      have sameSize : updated.length = start.length := by
        change updated.val.length = start.val.length
        rw [setVal, List.length_set]
      obtain ⟨j, inc, jVal⟩ := next_index i start.length active start.length_ineq
      obtain ⟨finished, tailRan, size, view⟩ := ih updated nextPower j (by omega)
      refine ⟨finished, ?_, size.trans sameSize, ?_⟩
      · have body : first_batch.add_powers_loop.body z start cur i =
            ok (cont (updated, nextPower, j)) := by
          simp [first_batch.add_powers_loop.body, live, read, ← show newWord =
            fromWord ((toWord word).add (toWord cur)) from rfl, update, SlotVerify.mul_base_run, nextPower, inc]
        unfold first_batch.add_powers_loop
        rw [loop]
        simp only [body, bind_ok]
        exact tailRan
      · have taken : updated.val.take j.val = start.val.take i.val ++ [newWord] := by
          have atUpdate : i.val < updated.val.length := by
            change i.val < updated.length
            rwa [sameSize]
          have kept : updated.val.take i.val = start.val.take i.val := by
            rw [setVal, List.take_set_of_le (Nat.le_refl _)]
          have replaced : updated.val[i.val] = newWord := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem atUpdate, setVal, List.getElem?_set_self active]
          rw [jVal, List.take_succ_eq_append_getElem atUpdate, kept, replaced]
        have dropped : updated.val.drop j.val = start.val.drop (i.val + 1) := by
          rw [jVal, setVal, List.drop_set_of_lt (Nat.lt_succ_self _)]
        have former : start.val.drop i.val = word :: start.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons active
        rw [view, taken, dropped, former, List.map_append, List.map_singleton, List.map_cons, powSeq]
        simp only [vadd, List.zipWith_cons_cons, newWord, nextPower, toWord_fromWord, List.append_assoc,
          List.singleton_append]
  obtain ⟨out, run, size, view⟩ := add weights.length weights power 0#usize (by simp)
  exact ⟨out, run, size, by simpa using view⟩

#print axioms add_powers_refines

end TowerBatch
