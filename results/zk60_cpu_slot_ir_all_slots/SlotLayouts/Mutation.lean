import SlotLayouts.Captured

namespace SlotLayouts

open ZK60.Exec.Slot

private def swapNormInputs (f : Factor) : Factor :=
  match f with
  | .tab 3 => .tab 4
  | .tab 4 => .tab 3
  | _ => f

private def mutateNormClause (body : Body Coefficient) : Body Coefficient :=
  match body with
  | .sum subs => .sum (subs.map fun s => { s with factors := s.factors.map swapNormInputs })
  | _ => body

/-- Swap the square and norm tables in the first relation of `SC_TZC`. -/
def mutatedTzc : Capture := { observed3 with slots := observed3.slots.modify 2 fun slot =>
  { slot with ir := { slot.ir with nodes := slot.ir.nodes.modify 6 mutateNormClause } } }

theorem rejects_swapped_zero_check_tables : (mutatedTzc.diffAt 2).isSome = true := by decide +kernel

#print axioms rejects_swapped_zero_check_tables

end SlotLayouts
