import TowerBaseGuards

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

theorem finish_flatten {A B : Type} (size terminal : Prop) [Decidable size] [Decidable terminal]
    (body : Option A) (ending : B) :
    (do
      guard size
      guard terminal
      let _ ← (do guard size; let _ ← body; pure () : Option Unit)
      pure ending : Option B) = (do
      guard size
      guard terminal
      let _ ← body
      pure ending : Option B) := by
  by_cases hs : size <;> by_cases ht : terminal <;> cases body <;> simp [guard, hs, ht]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.finish_flatten
