import TowerWireOption
import TowerWireExpected

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec

theorem rdMany_forall {A : Type} (reader : Rd A) (property : A → Prop)
    (one : ∀ bytes value rest, reader bytes = some (value, rest) → property value)
    (count : Nat) (bytes rest : List UInt8) (values : List A)
    (accepted : rdMany reader count bytes = some (values, rest)) :
    ∀ value ∈ values, property value := by
  induction count generalizing bytes rest values with
  | zero =>
    simp only [rdMany, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
    exact fun _ member => False.elim (List.not_mem_nil member)
  | succ count ih =>
    cases first : reader bytes with
    | none =>
      simp only [rdMany, first] at accepted
      cases accepted
    | some pair =>
      rcases pair with ⟨value, middle⟩
      cases tail : rdMany reader count middle with
      | none =>
        simp only [rdMany, first, tail, Option.map_none] at accepted
        cases accepted
      | some pair =>
        rcases pair with ⟨more, ending⟩
        simp only [rdMany, first, tail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at accepted
        rw [← accepted.1]
        intro next member
        rcases List.mem_cons.mp member with equal | member
        · subst next
          exact one bytes value middle first
        · exact ih middle ending more tail next member

theorem rdIndex_range (shape : Cols) (bytes rest : List UInt8) (value : Nat)
    (accepted : rdIndex shape bytes = some (value, rest)) : value < 2 ^ shape.depth := by
  rw [rdIndex] at accepted
  cases parsed : rdU64 bytes with
  | none => rw [parsed] at accepted; cases accepted
  | some pair =>
    rcases pair with ⟨position, ending⟩
    rw [parsed] at accepted
    by_cases within : position < 2 ^ shape.depth
    · simp only [within, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at accepted
      rw [← accepted.1]
      exact within
    · simp only [within, ↓reduceIte] at accepted
      cases accepted

theorem index_header_facts (shape : Cols) (bytes rest : List UInt8) (positions : List Nat)
    (accepted : rdMany (rdIndex shape) shape.count bytes = some (positions, rest)) :
    positions.length = shape.count ∧ ∀ value ∈ positions, value < 2 ^ shape.depth := by
  exact ⟨rdMany_length _ _ _ _ _ accepted,
    rdMany_forall (rdIndex shape) (fun value => value < 2 ^ shape.depth)
      (fun bytes value rest => rdIndex_range shape bytes rest value) _ _ _ _ accepted⟩

theorem rdTake_parts (count : Nat) (bytes head rest : List UInt8)
    (accepted : rdTake count bytes = some (head, rest)) :
    head.length = count ∧ count + rest.length = bytes.length ∧ head ++ rest = bytes := by
  rw [rdTake] at accepted
  by_cases enough : count ≤ bytes.length
  · simp only [enough, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1, ← accepted.2]
    exact ⟨by simp [List.length_take, Nat.min_eq_left enough],
      by simp only [List.length_drop]; omega, List.take_append_drop count bytes⟩
  · simp only [enough, ↓reduceIte] at accepted
    cases accepted

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.rdMany_forall
#print axioms SlotVerify.TowerWire.rdIndex_range
#print axioms SlotVerify.TowerWire.index_header_facts
#print axioms SlotVerify.TowerWire.rdTake_parts
