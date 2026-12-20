import TowerTermAt

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 920000

namespace TowerTerm

open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (WTerm addTerms termAmt eqW)
open private keyFits from TowerTermRun

private def admittedTerm (width : Nat) (term : WordKey × Fp2) : Prop :=
  keyFits width term.1 ∧ keyCanon term.1 ∧ term.2.Canon

private theorem admitted_insert (width : Nat) (term : WordKey × Fp2) (older : List (WordKey × Fp2))
    (new : admittedTerm width term) (known : ∀ t ∈ older, admittedTerm width t) :
    ∀ t ∈ insertWords term older, admittedTerm width t := by
  induction older with
  | nil => simpa [insertWords] using new
  | cons head tail ih =>
    have first := known head List.mem_cons_self
    have rest := fun t h => known t (List.mem_cons_of_mem _ h)
    rw [insertWords]
    split
    · intro t present
      rcases List.mem_cons.mp present with rfl | found
      · exact ⟨first.1, first.2.1, Fp2.canon_add _ _⟩
      · exact rest t found
    · intro t present
      rcases List.mem_cons.mp present with rfl | found
      · exact first
      · exact ih rest t found

private theorem admitted_merge (width : Nat) (terms : List (WordKey × Fp2))
    (safe : ∀ t ∈ terms, admittedTerm width t) :
    ∀ t ∈ mergeWords terms, admittedTerm width t := by
  have run (xs : List (WordKey × Fp2)) (old : List (WordKey × Fp2))
      (valid : ∀ t ∈ xs, admittedTerm width t) (already : ∀ t ∈ old, admittedTerm width t) :
      ∀ t ∈ xs.foldl (fun acc term => insertWords term acc) old, admittedTerm width t := by
    induction xs generalizing old with
    | nil => exact already
    | cons a tail ih =>
      exact ih (insertWords a old) (fun t h => valid t (List.mem_cons_of_mem _ h))
        (admitted_insert width a old (valid a List.mem_cons_self) already)
  exact run terms [] safe (by simp)

private theorem model_fold_length (weights : List Fp2) (terms : List (WordKey × Fp2)) :
    (terms.foldl modelApply weights).length = weights.length := by
  induction terms generalizing weights with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, model_apply_length]

private theorem lookup {α : Type*} (xs : List α) (i : Nat) (hi : i < xs.length) (default : α) :
    xs.getD i default = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem model_fold_at {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (weights : List Fp2) (terms : List (WordKey × Fp2))
    (valid : ∀ t ∈ terms, admittedTerm weights.length t) (i : Nat) (inside : i < weights.length)
    (baseCanon : weights[i].Canon) :
    (terms.foldl modelApply weights).getD i Fp2.zero =
      terms.foldl (fun w term => w.add (termWord i term)) (weights.getD i Fp2.zero) := by
  induction terms generalizing weights with
  | nil => rfl
  | cons head tail ih =>
    have first := valid head List.mem_cons_self
    have rest (t : WordKey × Fp2) (present : t ∈ tail) :
        admittedTerm (modelApply weights head).length t := by
      rw [model_apply_length]
      exact valid t (List.mem_cons_of_mem _ present)
    have next : i < (modelApply weights head).length := by simpa only [model_apply_length] using inside
    have changed := model_apply_at u sq weights head i first.1 first.2.1 first.2.2 inside next baseCanon
    have nextCanon : (modelApply weights head)[i].Canon := by rw [changed]; exact Fp2.canon_add _ _
    rw [List.foldl_cons, ih (modelApply weights head) rest next nextCanon, List.foldl_cons]
    rw [lookup _ _ next, lookup weights i inside, changed]

private def modelBasis {K : Type} [Field K] [Algebra GF K] (u : K) (i : Nat) (key : WordKey) : K :=
  if key.1 ≤ i ∧ i < key.1 + key.2.1 then
    match key.2.2 with
    | none => 1
    | some p => (eqW p (i - key.1)).toK u
  else 0

private theorem term_word_value {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (i : Nat) (term : WordKey × Fp2) :
    (termWord i term).toK u = term.2.toK u * modelBasis u i term.1 := by
  unfold termWord modelBasis
  split
  · rename_i inside
    cases coords : term.1.2.2 <;> simp [coords, Fp2.toK_mul u sq]
  · rename_i outside
    simp [Fp2.toK_zero]

private theorem native_sum_canon (terms : List (WordKey × Fp2)) (i : Nat) (initial : Fp2)
    (safe : initial.Canon) : (terms.foldl (fun w t => w.add (termWord i t)) initial).Canon := by
  induction terms generalizing initial with
  | nil => exact safe
  | cons head tail ih => exact ih _ (Fp2.canon_add _ _)

private theorem native_sum_value {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (i : Nat) (terms : List (WordKey × Fp2))
    (admitted : canonical terms) (initial : Fp2) (initialCanon : initial.Canon) :
    (terms.foldl (fun w term => w.add (termWord i term)) initial).toK u =
      initial.toK u + evaluate (modelBasis u i) (terms.map (readWord u)) := by
  induction terms generalizing initial with
  | nil => simp [evaluate]
  | cons head tail ih =>
    have first := admitted head List.mem_cons_self
    have rest : canonical tail := fun t inTail => admitted t (List.mem_cons_of_mem _ inTail)
    rw [List.foldl_cons, ih rest _ (Fp2.canon_add _ _),
      Fp2.toK_add u _ _ initialCanon (term_word_canonical i head first), term_word_value u sq]
    simp [evaluate, readWord, add_assoc]

def weightedWord (t : WTerm) : WordKey × Fp2 :=
  ((t.2.1, 2 ^ t.2.2.1, t.2.2.2.1), t.2.2.2.2)

theorem merged_applies_addTerms {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (weights : List Fp2) (terms : List WTerm)
    (layout : ∀ t ∈ terms, keyFits weights.length (weightedWord t).1)
    (points : ∀ t ∈ terms, keyCanon (weightedWord t).1)
    (safe : ∀ t ∈ terms, (weightedWord t).2.Canon)
    (initial : ∀ w ∈ weights, w.Canon) :
    (mergeWords (terms.map weightedWord)).foldl modelApply weights = addTerms weights terms := by
  let plain := terms.map weightedWord
  let merged := mergeWords plain
  have ready : ∀ t ∈ plain, admittedTerm weights.length t := by
    intro elt found
    obtain ⟨t, inTerms, rfl⟩ := List.mem_map.mp found
    exact ⟨layout t inTerms, points t inTerms, safe t inTerms⟩
  have plainCanon : canonical plain := fun elt h => (ready elt h).2.2
  have mergedReady : ∀ t ∈ merged, admittedTerm weights.length t := admitted_merge weights.length plain ready
  have mergedCanon : canonical merged := fun elt h => (mergedReady elt h).2.2
  have rhsLength : (addTerms weights terms).length = weights.length := by simp [addTerms]
  have rhsComponents (i : Nat) (inside : i < weights.length) :
      (addTerms weights terms).getD i Fp2.zero =
        plain.foldl (fun w term => w.add (termWord i term)) weights[i] := by
    have inOut : i < (addTerms weights terms).length := by simpa only [rhsLength] using inside
    rw [lookup _ _ inOut]
    have word (t : WTerm) : termWord i (weightedWord t) = termAmt i t := by
      cases coords : t.2.2.2.1 <;> simp [termWord, termAmt, weightedWord, coords]
    simp only [addTerms, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, plain, List.foldl_map, word]
  apply List.ext_getElem
  · rw [model_fold_length, rhsLength]
  · intro i left right
    have inside : i < weights.length := by simpa only [rhsLength] using right
    have startCanon : weights[i].Canon := initial _ (List.getElem_mem inside)
    change (merged.foldl modelApply weights)[i] = _
    rw [← lookup _ _ left Fp2.zero, ← lookup _ _ right Fp2.zero, rhsComponents i inside,
      model_fold_at u sq weights merged mergedReady i inside startCanon, lookup weights i inside]
    apply Fp2.toK_injective u sq (native_sum_canon merged i weights[i] startCanon)
      (native_sum_canon plain i weights[i] startCanon)
    rw [native_sum_value u sq i merged mergedCanon _ startCanon, native_sum_value u sq i plain plainCanon _ startCanon,
      merge_words_evaluates u (modelBasis u i) plain plainCanon]

#print axioms merged_applies_addTerms

end TowerTerm
