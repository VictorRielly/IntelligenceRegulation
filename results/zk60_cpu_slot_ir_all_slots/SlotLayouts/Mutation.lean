import SlotLayouts.Captured

namespace SlotLayouts

open ZK60.Exec.Slot
open ZK60.Exec.Block
open ZK60.Exec.Slot.W16R2 (scDZC draws)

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
def mutatedTzc : Capture := { observedLayer0 with slots := observedLayer0.slots.modify 2 fun slot =>
  { slot with ir := { slot.ir with nodes := slot.ir.nodes.modify 6 mutateNormClause } } }

theorem rejects_swapped_zero_check_tables : (mutatedTzc.diffAt 2).isSome = true := by decide +kernel

/-- Keep the two `ν` checks in `SC_DZC` and omit its following `ζ` check. -/
def omittedDzcZeta : Capture :=
  let sh := (Join.W16U1.cfgU1 observedLayer0.cnA observedLayer0.cnM).sh
  let beforeZeta := (draws sh scDZC).takeWhile fun part => part.1 != .zeta
  let zetaOffset := (beforeZeta.map Prod.snd).sum
  { observedLayer0 with slots := observedLayer0.slots.modify scDZC fun slot =>
    { slot with nonzero := slot.nonzero.filter (· != zetaOffset) } }

theorem rejects_omitted_zeta : ((omittedDzcZeta.diffAt scDZC).map (·.startsWith "nonzero draw")) = some true := by
  decide +kernel

#print axioms rejects_swapped_zero_check_tables
#print axioms rejects_omitted_zeta

end SlotLayouts
