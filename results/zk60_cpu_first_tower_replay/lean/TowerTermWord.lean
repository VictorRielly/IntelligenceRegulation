import TowerTermMerge
import ZK60Formal.ExecMle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace TowerTerm

open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)

/-- Apply the native field addition when a term joins an existing key. -/
def insertWords {Key : Type*} [DecidableEq Key] (term : Key × Fp2) :
    List (Key × Fp2) → List (Key × Fp2)
  | [] => [term]
  | found :: rest =>
      if found.1 = term.1 then (found.1, found.2.add term.2) :: rest
      else found :: insertWords term rest

def mergeWords {Key : Type*} [DecidableEq Key] (terms : List (Key × Fp2)) : List (Key × Fp2) :=
  terms.foldl (fun acc term => insertWords term acc) []

def canonical {Key : Type*} (terms : List (Key × Fp2)) : Prop :=
  ∀ t ∈ terms, t.2.Canon

theorem insert_words_canonical {Key : Type*} [DecidableEq Key] (term : Key × Fp2) (terms : List (Key × Fp2))
    (new : term.2.Canon) (old : canonical terms) : canonical (insertWords term terms) := by
  induction terms with
  | nil => simpa [insertWords, canonical] using new
  | cons first rest ih =>
    have restCanon : canonical rest := fun t h => old t (List.mem_cons_of_mem _ h)
    intro t found
    by_cases equal : first.1 = term.1
    · rw [insertWords, ite_eq_left equal, List.mem_cons] at found
      rcases found with rfl | inRest
      · exact Fp2.canon_add _ _
      · exact restCanon t inRest
    · rw [insertWords, ite_eq_right equal, List.mem_cons] at found
      rcases found with rfl | inRest
      · exact old t List.mem_cons_self
      · exact ih restCanon t inRest

section Transport

variable {Key : Type*} {K : Type} [DecidableEq Key] [Field K] [Algebra GF K] (u : K)

def readWord (p : Key × Fp2) : Key × K := (p.1, p.2.toK u)

theorem read_insert (p : Key × Fp2) (terms : List (Key × Fp2)) (current : p.2.Canon)
    (past : canonical terms) :
    (insertWords p terms).map (readWord u) = insert (readWord u p) (terms.map (readWord u)) := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
    have tailCanon : canonical rest := fun t h => past t (List.mem_cons_of_mem _ h)
    have firstCanon := past first List.mem_cons_self
    by_cases same : first.1 = p.1
    · simp only [insertWords, same, ↓reduceIte, insert, List.map_cons, readWord,
        Fp2.toK_add u _ _ firstCanon current]
    · simp only [insertWords, same, ↓reduceIte, List.map_cons, ih tailCanon, insert, readWord]

theorem merge_fields (terms : List (Key × Fp2)) (safe : canonical terms) :
    canonical (mergeWords terms) ∧ (mergeWords terms).map (readWord u) = merge (terms.map (readWord u)) := by
  have fold (terms : List (Key × Fp2)) (initial : List (Key × Fp2))
      (present : canonical terms) (start : canonical initial) :
      canonical (terms.foldl (fun acc t => insertWords t acc) initial) ∧
        (terms.foldl (fun acc t => insertWords t acc) initial).map (readWord u) =
          (terms.map (readWord u)).foldl (fun acc t => insert t acc) (initial.map (readWord u)) := by
    induction terms generalizing initial with
    | nil => exact ⟨start, rfl⟩
    | cons t ts ih =>
      have rest : canonical ts := fun entry h => present entry (List.mem_cons_of_mem _ h)
      have term := present t List.mem_cons_self
      have added := insert_words_canonical t initial term start
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, ← read_insert u t initial term start]
      exact ih (insertWords t initial) rest added
  simpa only [mergeWords, merge, List.map_nil] using fold terms [] safe (by simp [canonical])

theorem merge_words_evaluates (basis : Key → K) (terms : List (Key × Fp2)) (safe : canonical terms) :
    evaluate basis ((mergeWords terms).map (readWord u)) = evaluate basis (terms.map (readWord u)) := by
  rw [(merge_fields u terms safe).2, merge_evaluate]

end Transport

#print axioms merge_words_evaluates

end TowerTerm
