import TowerTermPrepare
import TowerTermInsert

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open SlotIrEval (toWord spec_success next_index slice_read)
open alloc.vec (Vec)

private def keyFits (width : Nat) (k : WordKey) : Prop :=
  k.1 + k.2.1 ≤ width ∧
    match k.2.2 with
    | none => True
    | some p => k.2.1 = 2 ^ p.length

private theorem native_fits_key (width : Nat) (t : merged_terms.PreparedTerm) :
    preparedFits width t ↔ keyFits width (modelKey t) := by
  cases point : t.point <;> simp [preparedFits, keyFits, modelKey, point, Vec.length]

private theorem fits_after_insert (width : Nat) (term : WordKey × Fp2) (terms : List (WordKey × Fp2))
    (new : keyFits width term.1) (old : ∀ t ∈ terms, keyFits width t.1) :
    ∀ t ∈ insertWords term terms, keyFits width t.1 := by
  induction terms with
  | nil => simpa [insertWords] using new
  | cons h tail ih =>
    have validHead : keyFits width h.1 := old h List.mem_cons_self
    have validTail : ∀ t ∈ tail, keyFits width t.1 := fun entry found =>
      old entry (List.mem_cons_of_mem _ found)
    simp only [insertWords]
    split
    · intro a present
      rcases List.mem_cons.mp present with rfl | found
      · exact validHead
      · exact validTail _ found
    · intro a present
      rcases List.mem_cons.mp present with rfl | found
      · exact validHead
      · exact ih validTail _ found

theorem prepare_terms_refines (terms : Slice batch_claims.WeightedClaimTerm) (width : Usize)
    (point : Slice field.Fp2) (scale : field.Fp2) (bits : point.length ≤ Usize.numBits)
    (valid : ∀ t ∈ terms.val, inputFits width.val t) :
    ∃ out, merged_terms.prepare_terms terms width point scale = ok (.Ok out) ∧
      out.val.map modelTerm = mergeWords (terms.val.map (preparedModel (point.val.map toWord) (toWord scale))) ∧
      ∀ t ∈ out.val, preparedFits width.val t := by
  let modeled := preparedModel (point.val.map toWord) (toWord scale)
  let next := fun (prev : List (WordKey × Fp2)) term => insertWords term prev
  have prep (rem : Nat) : ∀ (acc : Vec merged_terms.PreparedTerm) (i : Usize),
      i.val + rem = terms.length → acc.length ≤ i.val → (∀ t ∈ acc.val, preparedFits width.val t) →
      ∃ out, merged_terms.prepare_terms_loop terms width point scale acc i = ok (.Ok out) ∧
        out.val.map modelTerm = ((terms.val.drop i.val).map modeled).foldl next (acc.val.map modelTerm) ∧
        ∀ t ∈ out.val, preparedFits width.val t := by
    induction rem with
    | zero =>
      intro acc i count _ fits
      have stop : ¬ i < terms.len := by change ¬ i.val < terms.length; omega
      have empty : terms.val.drop i.val = [] :=
        List.drop_eq_nil_of_le (by change terms.length ≤ i.val; omega)
      refine ⟨acc, ?_, by rw [empty]; rfl, fits⟩
      unfold merged_terms.prepare_terms_loop
      rw [loop]
      simp [merged_terms.prepare_terms_loop.body, stop]
    | succ rem ih =>
      intro acc i count room known
      have active : i.val < terms.length := by omega
      have live : i < terms.len := active
      let term := terms.val[i.val]
      have read : Slice.index_usize terms i = ok term := slice_read terms i active
      obtain ⟨prepared, preparedRun, preparedFit, preparedView⟩ :=
        prepare_refines term width point scale bits (valid term (List.getElem_mem _))
      have available : acc.length < Usize.max := by
        have capacity : terms.length ≤ Usize.max := terms.length_ineq
        omega
      obtain ⟨joined, inserted, joinedSize, merged⟩ := insert_refines acc prepared available
      have carried : ∀ t ∈ joined.val, preparedFits width.val t := by
        intro t found
        have hit : modelTerm t ∈ insertWords (modelTerm prepared) (acc.val.map modelTerm) := by
          rw [← merged]
          exact List.mem_map_of_mem found
        apply (native_fits_key width.val t).2
        apply fits_after_insert width.val (modelTerm prepared) (acc.val.map modelTerm) _ _ _ hit
        · exact (native_fits_key width.val prepared).1 preparedFit
        · intro item old
          obtain ⟨source, there, rfl⟩ := List.mem_map.mp old
          exact (native_fits_key width.val source).1 (known source there)
      obtain ⟨j, inc, jVal⟩ := next_index i terms.length active terms.length_ineq
      obtain ⟨out, later, model, fits⟩ := ih joined j (by omega) (by omega) carried
      refine ⟨out, ?_, ?_, fits⟩
      · have one : merged_terms.prepare_terms_loop.body terms width point scale acc i = ok (cont (joined, j)) := by
          simp [merged_terms.prepare_terms_loop.body, live, read, preparedRun, inserted, inc,
            core.result.Result.Insts.CoreOpsTry.branch]
        unfold merged_terms.prepare_terms_loop
        rw [loop]
        simp only [one, bind_ok]
        exact later
      · have peel : terms.val.drop i.val = term :: terms.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons active
        rw [model, jVal, peel, List.map_cons, List.foldl_cons, merged, preparedView]
  let empty := Vec.with_capacity merged_terms.PreparedTerm terms.len
  have emptyView : empty.val = [] := rfl
  obtain ⟨out, ran, model, fits⟩ := prep terms.length empty 0#usize (by simp)
    (by change empty.val.length ≤ _; rw [emptyView]; simp)
    (by rw [emptyView]; simp)
  refine ⟨out, ran, ?_, fits⟩
  simpa only [modeled, next, show empty.val = [] from rfl, show (0#usize).val = 0 from rfl,
    List.drop_zero, List.map_nil, mergeWords] using model

theorem apply_terms_refines (weights : Slice field.Fp2) (prepared : Slice merged_terms.PreparedTerm)
    (valid : ∀ t ∈ prepared.val, preparedFits weights.length t) :
    ∃ out, merged_terms.apply_terms weights prepared = ok out ∧ out.length = weights.length ∧
      out.val.map toWord = (prepared.val.map modelTerm).foldl modelApply (weights.val.map toWord) := by
  have applyTail (rem : Nat) : ∀ (before : Slice field.Fp2) (i : Usize),
      i.val + rem = prepared.length → before.length = weights.length →
      ∃ out, merged_terms.apply_terms_loop before prepared i = ok out ∧ out.length = weights.length ∧
        out.val.map toWord = ((prepared.val.drop i.val).map modelTerm).foldl modelApply (before.val.map toWord) := by
    induction rem with
    | zero =>
      intro before i count size
      have stop : ¬ i < prepared.len := by change ¬ i.val < prepared.length; omega
      have empty : prepared.val.drop i.val = [] :=
        List.drop_eq_nil_of_le (by change prepared.length ≤ i.val; omega)
      refine ⟨before, ?_, size, by rw [empty]; rfl⟩
      unfold merged_terms.apply_terms_loop
      rw [loop]
      simp [merged_terms.apply_terms_loop.body, stop]
    | succ rem ih =>
      intro before i count size
      have active : i.val < prepared.length := by omega
      have live : i < prepared.len := active
      let term := prepared.val[i.val]
      have read : Slice.index_usize prepared i = ok term := slice_read prepared i active
      obtain ⟨after, updated, sameSize, update⟩ :=
        add_term_refines before term (by rw [size]; exact valid term (List.getElem_mem _))
      obtain ⟨j, inc, jVal⟩ := next_index i prepared.length active prepared.length_ineq
      obtain ⟨out, ran, finalSize, finalView⟩ := ih after j (by omega) (sameSize.trans size)
      refine ⟨out, ?_, finalSize, ?_⟩
      · have step : merged_terms.apply_terms_loop.body prepared before i = ok (cont (after, j)) := by
          simp [merged_terms.apply_terms_loop.body, live, read, updated, inc]
        unfold merged_terms.apply_terms_loop
        rw [loop]
        simp only [step, bind_ok]
        exact ran
      · have head : prepared.val.drop i.val = term :: prepared.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons active
        rw [finalView, jVal, head, List.map_cons, List.foldl_cons, update]
  obtain ⟨out, ran, size, view⟩ := applyTail prepared.length weights 0#usize (by simp) rfl
  exact ⟨out, ran, size, by simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using view⟩

#print axioms prepare_terms_refines
#print axioms apply_terms_refines

end TowerTerm
