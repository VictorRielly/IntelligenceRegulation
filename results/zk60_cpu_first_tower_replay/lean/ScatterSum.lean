import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import ZK60Formal.BatKernel

set_option autoImplicit false

open scoped BigOperators

namespace TowerWeights

/-- Every draw at a position contributes to its bin, in input order. -/
def positionSum {R : Type*} [AddMonoid R] {n : Nat} (entries : List (Fin n × R)) (i : Fin n) : R :=
  (entries.filterMap fun (position, value) => if position = i then some value else none).sum

@[simp] theorem positionSum_nil {R : Type*} [AddMonoid R] {n : Nat} (i : Fin n) :
    positionSum ([] : List (Fin n × R)) i = 0 := rfl

@[simp] theorem positionSum_cons {R : Type*} [AddMonoid R] {n : Nat} (i position : Fin n)
    (value : R) (entries : List (Fin n × R)) :
    positionSum ((position, value) :: entries) i = (if position = i then value else 0) + positionSum entries i := by
  by_cases hit : position = i <;> simp [positionSum, hit]

/-- The existing BAT scatter agrees with the sum of all draws at each position. -/
theorem laneAccum_at {R : Type*} [AddCommMonoid R] {n : Nat}
    (entries : List (Fin n × (R × R))) (lane : Nat) (i : Fin n) :
    ZK60.Kernel.Bat.laneAccum (entries.map fun p => (p.1.val, p.2)) lane i.val =
      positionSum (entries.map fun p => (p.1, if lane = 0 then p.2.1 else p.2.2)) i := by
  let step (row : Nat → R) (p : Nat × (R × R)) (j : Nat) :=
    if j = p.1 then row j + (if lane = 0 then p.2.1 else p.2.2) else row j
  have run (source : List (Fin n × (R × R))) (initial : Nat → R) :
      ((source.map fun p => (p.1.val, p.2)).foldl step initial) i.val =
        initial i.val + positionSum (source.map fun p => (p.1, if lane = 0 then p.2.1 else p.2.2)) i := by
    induction source generalizing initial with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons, ih, positionSum_cons]
      by_cases hit : i = p.1
      · have same := congrArg Fin.val hit
        simp [step, same, hit.symm, add_assoc]
      · have different : i.val ≠ p.1.val := fun eq => hit (Fin.ext eq)
        simp [step, different, Ne.symm hit]
  simpa only [ZK60.Kernel.Bat.laneAccum, step, zero_add] using run entries (fun _ => 0)

/-- Evaluating the additive bins gives the original sum over ordered entries. -/
theorem evaluate_positionSum {R : Type*} [Semiring R] {n : Nat} (entries : List (Fin n × R))
    (factor : Fin n → R) :
    (∑ i, positionSum entries i * factor i) = (entries.map fun (position, value) => value * factor position).sum := by
  induction entries with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨position, value⟩ := first
    simp only [positionSum_cons, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single position]
    · simp
    · intro i _ different
      simp [Ne.symm different]
    · simp

/-- The forward transform over the grouped coefficients, scaled along the coset. -/
theorem scaled_evaluate_positionSum {R : Type*} [CommSemiring R] {n : Nat}
    (entries : List (Fin n × R)) (generator root : R) (column : Nat) :
    (∑ i, positionSum entries i * (root ^ column) ^ i.val) * generator ^ column =
      (entries.map fun (position, value) => value * (generator * root ^ position.val) ^ column).sum := by
  calc
    _ = ∑ i, positionSum entries i * ((root ^ column) ^ i.val * generator ^ column) := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ = (entries.map fun (position, value) =>
      value * ((root ^ column) ^ position.val * generator ^ column)).sum :=
        evaluate_positionSum entries (fun i => (root ^ column) ^ i.val * generator ^ column)
    _ = _ := by
      have term (i : Fin n) :
          (root ^ column) ^ i.val * generator ^ column = (generator * root ^ i.val) ^ column := by
        rw [mul_pow, mul_comm (generator ^ column), ← pow_mul, ← pow_mul, Nat.mul_comm column]
      simp only [term]

/-- A natural-order forward lane, scaled on the coset, gives the ordered message-column sum. -/
theorem scattered_evaluation {R : Type*} [CommSemiring R] {n : Nat}
    (entries : List (Fin n × (R × R))) (lane : Nat) (dense : Nat → R)
    (dense_eq : ∀ i : Fin n, dense i =
      ZK60.Kernel.Bat.laneAccum (entries.map fun p => (p.1.val, p.2)) lane i)
    (generator root : R) (column : Nat) :
    (∑ i ∈ Finset.range n, dense i * (root ^ column) ^ i) * generator ^ column =
      (entries.map fun p =>
        (if lane = 0 then p.2.1 else p.2.2) * (generator * root ^ p.1.val) ^ column).sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dense_eq, laneAccum_at]
  simpa only [List.map_map, Function.comp_def] using
    (scaled_evaluate_positionSum (entries.map fun p => (p.1, if lane = 0 then p.2.1 else p.2.2))
      generator root column)

#print axioms laneAccum_at
#print axioms scattered_evaluation

end TowerWeights
