import TowerWireReadBase

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec

def prependRead {A : Type} (front : List A) : Option (List A × List UInt8) → Option (List A × List UInt8)
  | none => none
  | some (values, rest) => some (front ++ values, rest)

theorem prependRead_nil {A : Type} (value : Option (List A × List UInt8)) :
    prependRead [] value = value := by
  cases value with
  | none => rfl
  | some pair => rcases pair with ⟨values, rest⟩; rfl

theorem prependRead_cons {A : Type} (front : List A) (value : A)
    (tail : Option (List A × List UInt8)) :
    prependRead (front ++ [value]) tail =
      prependRead front (tail.map fun (values, rest) => (value :: values, rest)) := by
  cases tail with
  | none => rfl
  | some pair =>
    rcases pair with ⟨values, rest⟩
    simp only [prependRead, Option.map_some, List.append_assoc, List.singleton_append]

theorem rdMany_length {A : Type} (rd : Rd A) (count : Nat) (wire rest : List UInt8)
    (values : List A) (accepted : rdMany rd count wire = some (values, rest)) :
    values.length = count := by
  induction count generalizing wire values with
  | zero =>
    simp only [rdMany, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
    rfl
  | succ count ih =>
    cases first : rd wire with
    | none =>
      simp only [rdMany, first] at accepted
      cases accepted
    | some pair =>
      rcases pair with ⟨value, middle⟩
      cases tail : rdMany rd count middle with
      | none =>
        simp only [rdMany, first, tail, Option.map_none] at accepted
        cases accepted
      | some pair =>
        rcases pair with ⟨more, ending⟩
        simp only [rdMany, first, tail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at accepted
        have size := ih middle more (by simpa only [accepted.2] using tail)
        rw [← accepted.1, List.length_cons, size]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.prependRead_nil
#print axioms SlotVerify.TowerWire.prependRead_cons
#print axioms SlotVerify.TowerWire.rdMany_length
