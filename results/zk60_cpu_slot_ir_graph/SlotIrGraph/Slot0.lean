import SlotIrGraph.Observed

set_option autoImplicit false
set_option Elab.async false

namespace SlotIrGraph

open ZK60.Exec.Block
open ZK60.Exec.Block.Join.W16U1 (cfgU1 aDataRows_cfgU1 hDataRows_cfgU1)
open ZK60.Exec.Block.Join.W16U1.Tzc (rawSlot0_u1 rawSsU1)
open ZK60.Exec.Slot.Build (ssIr)

/-- The native graph gives the coefficient, wrapper, and input positions
    of the production Lean slot before either program evaluates it. -/
theorem observed_terms : observedSlot.ir = ssIr DefW16.cstS 0 1 (some 2) := rfl

/-- The captured native graph and ordered table layout agree with slot zero
    of the installed J v2 model, including the numbered private claim pair. -/
theorem observed_slot_eq (cnA cnM ioIn ioOut : Nat) :
    (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut).getD 0 SlotS.empty = observedSlot := by
  change DefW16.numSlot (DefW16.aDataRows (cfgU1 cnA cnM)) (DefW16.hDataRows (cfgU1 cnA cnM))
    ioIn ioOut 0 0 (DefW16.rawSlot (cfgU1 cnA cnM) 0) = observedSlot
  rw [rawSlot0_u1, aDataRows_cfgU1, hDataRows_cfgU1]
  rfl

#print axioms observed_terms
#print axioms observed_slot_eq

end SlotIrGraph
