import TowerTermKey

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 890000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord fromWord toWord_fromWord next_index)
open SlotVerify (spec_success)
open alloc.vec (Vec)

private def selected (term older : merged_terms.PreparedTerm) : Bool :=
  decide (modelKey older = modelKey term)

private theorem insert_index_refines (terms : Vec merged_terms.PreparedTerm) (term : merged_terms.PreparedTerm)
    (remaining : Nat) (i : Usize) (aligned : i.val + remaining = terms.length) :
    ∃ j, merged_terms.insert_loop terms term i = ok j ∧
      j.val = i.val + (terms.val.drop i.val).findIdx (selected term) := by
  induction remaining generalizing i with
  | zero =>
    have stop : ¬ i < terms.len := by
      change ¬ i.val < terms.length
      omega
    have empty : terms.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using aligned.ge)
    refine ⟨i, ?_, by simp [empty]⟩
    unfold merged_terms.insert_loop
    rw [loop]
    simp [merged_terms.insert_loop.body, stop]
  | succ remaining ih =>
    have active : i.val < terms.length := by omega
    have live : i < terms.len := active
    let current := terms.val[i.val]
    obtain ⟨found, read, eq⟩ := spec_success (Vec.index_usize_spec terms i active)
    have exactRead : Vec.index_usize terms i = ok current := read.trans (congrArg Result.ok eq)
    have peel : terms.val.drop i.val = current :: terms.val.drop (i.val + 1) := List.drop_eq_getElem_cons active
    have compare : merged_terms.matches_key current term = ok (selected term current) := matches_key_refines _ _
    cases matchFound : selected term current
    · have limit : terms.length ≤ Usize.max := terms.property
      obtain ⟨j, inc, jVal⟩ := next_index i terms.length active limit
      obtain ⟨first, rest, index⟩ := ih j (by omega)
      refine ⟨first, ?_, ?_⟩
      · have step : merged_terms.insert_loop.body terms term i = ok (cont j) := by
          simp [merged_terms.insert_loop.body, live, exactRead, compare, matchFound, inc]
        unfold merged_terms.insert_loop
        rw [loop]
        simp only [step, bind_ok]
        exact rest
      · rw [index, jVal, peel, List.findIdx_cons, matchFound]
        simp [Nat.add_assoc, Nat.add_comm 1]
    · refine ⟨i, ?_, ?_⟩
      · unfold merged_terms.insert_loop
        rw [loop]
        simp [merged_terms.insert_loop.body, live, exactRead, compare, matchFound]
      · simp [peel, List.findIdx_cons, matchFound]

private theorem insert_words_index (term : WordKey × Fp2) (terms : List (WordKey × Fp2)) :
    let i := terms.findIdx (fun x => decide (x.1 = term.1))
    insertWords term terms =
      match terms[i]? with
      | some existing => terms.set i (existing.1, existing.2.add term.2)
      | none => terms ++ [term] := by
  induction terms with
  | nil => rfl
  | cons p ps ih =>
    by_cases same : p.1 = term.1
    · simp [insertWords, List.findIdx_cons, same]
    · simp only [insertWords, same, ↓reduceIte, List.findIdx_cons, decide_false, Bool.false_eq_true]
      rw [ih]
      cases found : ps[ps.findIdx (fun x => decide (x.1 = term.1))]? <;> simp [found, Nat.add_comm]

/-- Update the first identical key, or append a new key, exactly as the model merge specifies. -/
theorem insert_refines (terms : Vec merged_terms.PreparedTerm) (term : merged_terms.PreparedTerm)
    (room : terms.length < Usize.max) :
    ∃ out, merged_terms.insert terms term = ok out ∧
      out.length ≤ terms.length + 1 ∧
      out.val.map modelTerm = insertWords (modelTerm term) (terms.val.map modelTerm) := by
  obtain ⟨index, chosen, indexVal⟩ := insert_index_refines terms term terms.length 0#usize (by simp)
  let port := terms.val.map modelTerm
  have indexEq : index.val = port.findIdx (fun pair => decide (pair.1 = (modelTerm term).1)) := by
    rw [indexVal]
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, List.drop_zero, port, List.findIdx_map]
    rfl
  have shall : insertWords (modelTerm term) port =
      match port[index.val]? with
      | some existing => port.set index.val (existing.1, existing.2.add (modelTerm term).2)
      | none => port ++ [modelTerm term] := by
    have result := insert_words_index (modelTerm term) port
    rw [← indexEq] at result
    exact result
  by_cases replace : index < terms.len
  · have valid : index.val < terms.length := replace
    let old := terms.val[index.val]
    let sum := fromWord ((toWord old.amount).add (toWord term.amount))
    let updated := { old with amount := sum }
    obtain ⟨found, ran, exactFound⟩ := spec_success (Vec.index_usize_spec terms index valid)
    have read : Vec.index_usize terms index = ok old := ran.trans (congrArg Result.ok exactFound)
    have access : Vec.index_mut_usize terms index = ok (old, terms.set index) := by
      simp [Vec.index_mut_usize, read]
    refine ⟨terms.set index updated, ?_, by simp, ?_⟩
    · simp [merged_terms.insert, chosen, valid, read, access, SlotIrEval.add_run, sum, updated]
    · rw [Vec.set_val_eq, List.map_set, shall]
      have atIndex : port[index.val]? = some (modelTerm old) := by
        simp [port, old, List.getElem?_map, List.getElem?_eq_getElem valid]
      rw [atIndex]
      simp [updated, modelTerm, modelKey, sum, toWord_fromWord, port]
  · obtain ⟨out, pushed, outView⟩ := spec_success (Vec.push_spec terms term room)
    have size : out.length = terms.length + 1 := by simp [Vec.length, outView]
    refine ⟨out, ?_, size.le, ?_⟩
    · have absent : ¬ index.val < terms.val.length := replace
      simp [merged_terms.insert, chosen, absent, pushed]
    · have absent : port[index.val]? = none := by
        apply List.getElem?_eq_none
        have outside : ¬ index.val < terms.length := replace
        simpa [port, Vec.length] using Nat.le_of_not_gt outside
      rw [outView, List.map_append, List.map_singleton, shall, absent]

#print axioms insert_refines

end TowerTerm
