import TowerTermExpand
import ZK60Formal.ExecMle

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace TowerTerm

open ZK60.Exec (Fp2)
open ZK60.Circuit (GF)
open ZK60.Kernel.Bat (eqSliceContrib eqSliceContrib_eq_map eqWeight)

/-- The native expansion traverses the entire dyadic tree with one shared product per node. -/
def expandRing {R : Type*} [Ring R] (amount : R) : List R → List R
  | [] => [amount]
  | x :: rest =>
    let right := amount * x
    expandRing (amount - right) rest ++ expandRing right rest

theorem expand_ring_eq_slice {R : Type*} [Ring R] (point : List R) (amount : R) :
    expandRing amount point = eqSliceContrib point 0 (2 ^ point.length) amount := by
  induction point generalizing amount with
  | nil => rfl
  | cons x rest ih =>
    have nonzero : 2 ^ rest.length ≠ 0 := pow_ne_zero _ (by decide)
    have atMost : 2 ^ rest.length ≤ 2 ^ rest.length * 2 := by omega
    have shorter : (2 ^ rest.length : Nat) ≠ 2 ^ rest.length * 2 := by omega
    have remaining : (2 ^ rest.length : Nat) * 2 - 2 ^ rest.length = 2 ^ rest.length := by omega
    simp only [expandRing, ih, eqSliceContrib, List.length_cons, pow_succ, Nat.sub_zero,
      Nat.min_eq_left atMost, nonzero, shorter, ↓reduceIte, Nat.zero_add, Nat.sub_self, remaining,
      mul_sub, mul_one]

theorem expand_ring_values {R : Type*} [Ring R] (p : List R) (amount : R) :
    expandRing amount p = (List.range (2 ^ p.length)).map (fun i => amount * eqWeight p i) := by
  rw [expand_ring_eq_slice, eqSliceContrib_eq_map _ _ _ _ (by simp)]
  simp only [Nat.zero_add]

theorem expanded_words_canonical (point : List Fp2) (amount : Fp2) (safe : amount.Canon) :
    ∀ w ∈ expandedWords amount point, w.Canon := by
  induction point generalizing amount with
  | nil => simpa [expandedWords] using safe
  | cons x rest ih =>
    intro w member
    simp only [expandedWords, List.mem_append] at member
    have positive := Fp2.canon_mul amount x
    rcases member with left | right
    · exact ih _ (Fp2.canon_sub _ _ safe positive) w left
    · exact ih _ positive w right

/-- Reading the canonical word result in the existing extension field gives the kernel's exact expansion. -/
theorem expanded_words_view {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7) (point : List Fp2) (amount : Fp2) (safe : amount.Canon) :
    (expandedWords amount point).map (Fp2.toK u) = expandRing (amount.toK u) (point.map (Fp2.toK u)) := by
  induction point generalizing amount with
  | nil => rfl
  | cons x rest ih =>
    have right : (amount.mul x).Canon := Fp2.canon_mul _ _
    have left : (amount.sub (amount.mul x)).Canon := Fp2.canon_sub _ _ safe right
    simp only [expandedWords, expandRing, List.map_cons, List.map_append,
      ih (amount.sub (amount.mul x)) left, ih (amount.mul x) right,
      Fp2.toK_sub u amount (amount.mul x) safe right, Fp2.toK_mul u sq]

#print axioms expand_ring_values
#print axioms expanded_words_view

end TowerTerm
