import FrontierLevelNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLevel

theorem level_room (cap count depth index nodes selected : Nat)
    (within : index < depth) (selectedBound : selected ≤ count)
    (budget : nodes + 2 * count * (depth - index) ≤ cap) : nodes + 2 * selected ≤ cap := by
  have remaining : 1 ≤ depth - index := by omega
  have reserve : 2 * count ≤ 2 * count * (depth - index) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * count) remaining
  omega

theorem level_budget_next (cap count depth index nodes selected next : Nat)
    (within : index < depth) (selectedBound : selected ≤ count)
    (budget : nodes + 2 * count * (depth - index) ≤ cap)
    (growth : next ≤ nodes + 2 * selected) :
    next + 2 * count * (depth - (index + 1)) ≤ cap := by
  have remaining : depth - index = (depth - (index + 1)) + 1 := by omega
  rw [remaining, Nat.mul_add, Nat.mul_one] at budget
  omega

theorem initial_level_budget (cap count depth selected : Nat)
    (selectedBound : selected ≤ count) (budget : count * (1 + 2 * depth) ≤ cap) :
    selected + 2 * count * depth ≤ cap := by
  have expanded : count * (1 + 2 * depth) = count + 2 * count * depth := by ring
  rw [expanded] at budget
  omega

end SlotVerify.FrontierLevel

#print axioms SlotVerify.FrontierLevel.level_room
#print axioms SlotVerify.FrontierLevel.level_budget_next
#print axioms SlotVerify.FrontierLevel.initial_level_budget
