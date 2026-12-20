import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option Elab.async false

namespace TowerTerm

/-- Add a term's amount to the first term with the same column, span, and point. -/
def insert {Key Amount : Type*} [DecidableEq Key] [Add Amount] (term : Key × Amount) :
    List (Key × Amount) → List (Key × Amount)
  | [] => [term]
  | old :: rest =>
      if old.1 = term.1 then (old.1, old.2 + term.2) :: rest
      else old :: insert term rest

/-- Merge identical keys in order while retaining the first occurrence of every key. -/
def merge {Key Amount : Type*} [DecidableEq Key] [Add Amount] (terms : List (Key × Amount)) :
    List (Key × Amount) :=
  terms.foldl (fun acc t => insert t acc) []

/-- A column is the sum of the amounts times their basis values at that column. -/
def evaluate {Key R : Type*} [Semiring R] (basis : Key → R) (terms : List (Key × R)) : R :=
  (terms.map fun t => t.2 * basis t.1).sum

theorem insert_evaluate {Key R : Type*} [DecidableEq Key] [Semiring R]
    (basis : Key → R) (term : Key × R) (older : List (Key × R)) :
    evaluate basis (insert term older) = evaluate basis older + term.2 * basis term.1 := by
  induction older with
  | nil => simp [insert, evaluate]
  | cons old rest ih =>
    by_cases same : old.1 = term.1
    · simp [insert, evaluate, same, add_mul, add_assoc, add_comm]
    · simp only [insert, same, ↓reduceIte]
      change old.2 * basis old.1 + evaluate basis (insert term rest) =
        (old.2 * basis old.1 + evaluate basis rest) + term.2 * basis term.1
      rw [ih, add_assoc]

theorem merge_evaluate {Key R : Type*} [DecidableEq Key] [Semiring R]
    (basis : Key → R) (terms : List (Key × R)) :
    evaluate basis (merge terms) = evaluate basis terms := by
  have folds (rest : List (Key × R)) (initial : List (Key × R)) :
      evaluate basis (rest.foldl (fun acc t => insert t acc) initial) =
        evaluate basis initial + evaluate basis rest := by
    induction rest generalizing initial with
    | nil => simp [evaluate]
    | cons term tail ih =>
      rw [List.foldl_cons, ih, insert_evaluate]
      rw [add_assoc]
      rfl
  simpa [merge, evaluate] using folds terms []

#print axioms merge_evaluate

end TowerTerm
