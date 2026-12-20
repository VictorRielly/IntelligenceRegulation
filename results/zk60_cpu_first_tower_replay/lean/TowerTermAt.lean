import TowerTermBasis
import TowerTermRun

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerTerm

open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)
open ZK60.Kernel.Bat (eqWeight)
open ZK60.B6b.TowerExec (eqW vadd)
open private keyFits from TowerTermRun
open private bodyUpdate from TowerTermApply

def keyCanon (key : WordKey) : Prop :=
  match key.2.2 with
  | none => True
  | some point => ∀ x ∈ point, x.Canon

def termWord (j : Nat) (term : WordKey × Fp2) : Fp2 :=
  if term.1.1 ≤ j ∧ j < term.1.1 + term.1.2.1 then
    match term.1.2.2 with
    | none => term.2
    | some p => term.2.mul (eqW p (j - term.1.1))
  else Fp2.zero

theorem term_word_canonical (j : Nat) (term : WordKey × Fp2) (good : term.2.Canon) :
    (termWord j term).Canon := by
  unfold termWord
  split
  · cases term.1.2.2
    · exact good
    · apply Fp2.canon_mul
  · exact Fp2.canon_zero

theorem model_apply_length (weights : List Fp2) (term : WordKey × Fp2) :
    (modelApply weights term).length = weights.length := by
  rw [modelApply, List.length_setSlice!]

private theorem get_expanded_words {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (point : List Fp2) (admitted : ∀ x ∈ point, x.Canon)
    (amount : Fp2) (safe : amount.Canon) (i : Nat) (inside : i < (expandedWords amount point).length) :
    (expandedWords amount point)[i] = amount.mul (eqW point i) := by
  have words := (expanded_words_view u sq point amount safe).trans
    (expand_ring_values (point.map (Fp2.toK u)) (amount.toK u))
  have fromLeft : i < ((expandedWords amount point).map (Fp2.toK u)).length := by simpa using inside
  have fromRight : i < (List.range (2 ^ (point.map (Fp2.toK u)).length)).length := by
    rw [expanded_words_length] at inside
    simpa using inside
  have evaluated := congrArg (fun l : List K => l[i]?) words
  simp only [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem fromRight,
    List.getElem_range, Option.map_some, Option.some.injEq] at evaluated
  apply Fp2.toK_injective u sq
    (expanded_words_canonical point amount safe _ (List.getElem_mem inside))
    (Fp2.canon_mul _ _)
  rwa [Fp2.toK_mul u sq, executable_weight_toK u sq point admitted]

theorem model_apply_at {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (weights : List Fp2) (term : WordKey × Fp2) (j : Nat)
    (valid : keyFits weights.length term.1) (canonicalPoint : keyCanon term.1) (amountCanon : term.2.Canon)
    (jFits : j < weights.length) (outFits : j < (modelApply weights term).length)
    (baseCanon : weights[j].Canon) :
    (modelApply weights term)[j] = weights[j].add (termWord j term) := by
  let region := weights.slice term.1.1 (term.1.1 + term.1.2.1)
  have room := valid.1
  have regionSize : region.length = term.1.2.1 := by
    have roomAfter : term.1.2.1 ≤ weights.length - term.1.1 := by omega
    have count : term.1.1 + term.1.2.1 - term.1.1 = term.1.2.1 := by omega
    simp only [region, List.slice, List.length_take, List.length_drop, count, Nat.min_eq_left roomAfter]
  have updatedSize : (bodyUpdate term region).length = term.1.2.1 := by
    cases coords : term.1.2.2
    · simp [bodyUpdate, coords, regionSize]
    · have span := valid.2
      rw [coords] at span
      simp [bodyUpdate, coords, vadd, List.length_zipWith, expanded_words_length, regionSize, ← span]
  change j < (weights.setSlice! term.1.1 (bodyUpdate term region)).length at outFits
  change (weights.setSlice! term.1.1 (bodyUpdate term region))[j]'outFits = _
  have unchanged : weights[j] = weights[j].add Fp2.zero := by
    apply Fp2.toK_injective u sq baseCanon (Fp2.canon_add _ _)
    rw [Fp2.toK_add u _ _ baseCanon Fp2.canon_zero, Fp2.toK_zero, add_zero]
  by_cases inside : term.1.1 ≤ j ∧ j < term.1.1 + term.1.2.1
  · have atLocal : j - term.1.1 < region.length := by rw [regionSize]; omega
    have localUpdated : j - term.1.1 < (bodyUpdate term region).length := by rw [updatedSize]; omega
    rw [List.getElem_setSlice!_middle weights _ _ _ ⟨inside.1, localUpdated, jFits⟩]
    have before : region[j - term.1.1] = weights[j] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem atLocal, ← List.getElem?_eq_getElem jFits]
      have offset : j - term.1.1 < term.1.2.1 := by omega
      have upper : term.1.1 + term.1.2.1 - term.1.1 = term.1.2.1 := by omega
      change ((List.slice term.1.1 (term.1.1 + term.1.2.1) weights)[j - term.1.1]?) = weights[j]?
      rw [List.slice, upper, List.getElem?_take_of_lt offset, List.getElem?_drop,
        Nat.add_sub_of_le inside.1]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem localUpdated]
    simp only [termWord, if_pos inside]
    cases coords : term.1.2.2
    · simp only [bodyUpdate, coords, List.getElem?_map, List.getElem?_eq_getElem atLocal, Option.map_some, before]
    · rename_i point
      have admitted : ∀ x ∈ point, x.Canon := by simpa [keyCanon, coords] using canonicalPoint
      have span := valid.2
      rw [coords] at span
      have expFits : j - term.1.1 < (expandedWords term.2 point).length := by
        rw [expanded_words_length, ← span]
        omega
      simp only [bodyUpdate, coords, vadd, List.getElem?_zipWith, List.getElem?_eq_getElem atLocal,
        List.getElem?_eq_getElem expFits, before, get_expanded_words u sq point admitted term.2 amountCanon _ expFits]
  · have notBoth := not_and_or.mp inside
    rcases notBoth with before | after
    · rw [List.getElem_setSlice!_prefix weights _ _ _ ⟨Nat.lt_of_not_ge before, jFits⟩]
      simpa only [termWord, if_neg inside] using unchanged
    · rw [List.getElem_setSlice!_suffix weights (bodyUpdate term region) term.1.1 j
        ⟨by rw [updatedSize]; omega, jFits⟩]
      simpa only [termWord, if_neg inside] using unchanged

#print axioms model_apply_at

end TowerTerm
