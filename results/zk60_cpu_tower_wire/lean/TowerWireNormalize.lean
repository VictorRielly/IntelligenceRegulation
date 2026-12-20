import TowerWireCompose

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std

theorem uncurry_project {A B C : Type} (f : A → B → C) (pair : A × B) :
    uncurry f pair = f pair.1 pair.2 := by
  cases pair
  rfl

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.uncurry_project
