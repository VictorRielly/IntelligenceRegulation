import TowerBaseModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

theorem guard_accept (p : Prop) [Decidable p] (accepted : p) :
    (guard p : Option Unit) = some () := by simp [guard, accepted]

theorem guard_refuse (p : Prop) [Decidable p] (refused : ¬ p) :
    (guard p : Option Unit) = none := by simp [guard, refused]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.guard_accept
#print axioms SlotVerify.TowerBase.guard_refuse
