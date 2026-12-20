import SourceSlotBudget
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.BlockDefineW16Shield

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClaimSource

open ZK60.Exec.Block
open ZK60.Exec.Block.DefW16
open private rawSlot_tabs_shieldU1 from ZK60Formal.BlockDefineW16Shield

private def boundedSymbolicTable : TabS → Bool
  | .priv table => decide (table.slices.length ≤ 2)
  | .eq _ _ | .pub _ => true

private def boundedSymbolicSlot (slot : SlotS) : Bool := slot.tabs.all boundedSymbolicTable

private theorem raw_program_slices (cnA cnM : Nat) :
    (rawProg (cfgShieldU1 cnA cnM)).all boundedSymbolicSlot = true := by
  have reference : (rawProg (cfgShieldU1 0 0)).all boundedSymbolicSlot = true := by decide +kernel
  simpa only [rawProg, List.all_map, Function.comp_def, boundedSymbolicSlot, rawSlot_tabs_shieldU1] using reference

private theorem numbered_tables_slices (aBase hBase ioIn ioOut : Nat) :
    ∀ (tables : List TabS) (ak hk pk : Nat),
      (numTabs aBase hBase ioIn ioOut ak hk pk tables).all boundedSymbolicTable =
        tables.all boundedSymbolicTable := by
  intro tables
  induction tables with
  | nil => intro ak hk pk; rfl
  | cons head tail ih =>
    intro ak hk pk
    cases head <;> simp [numTabs, boundedSymbolicTable, setRow, ih]

private theorem numbered_slots_slices (aBase hBase ioIn ioOut : Nat) :
    ∀ (slots : List SlotS) (ak hk : Nat),
      (numProg aBase hBase ioIn ioOut ak hk slots).all boundedSymbolicSlot =
        slots.all boundedSymbolicSlot := by
  intro slots
  induction slots with
  | nil => intro ak hk; rfl
  | cons head tail ih =>
    intro ak hk
    simp [numProg, numSlot, boundedSymbolicSlot, numbered_tables_slices, ih]

private theorem installed_symbolic_slices (cnA cnM ioIn ioOut slot : Nat) :
    boundedSymbolicSlot ((progW16 (cfgShieldU1 cnA cnM) ioIn ioOut).getD slot SlotS.empty) = true := by
  have bounded : (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut).all boundedSymbolicSlot = true := by
    rw [progW16, numbered_slots_slices]
    exact raw_program_slices cnA cnM
  rw [List.getD_eq_getElem?_getD]
  cases value : (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut)[slot]? with
  | none => rfl
  | some item => exact List.all_eq_true.mp bounded item (List.mem_of_getElem? value)

private theorem defined_symbolic_slices (cnA cnM ioIn ioOut : Nat) (pubs : PubTabs) (slot : Nat)
    (history : Hist) (draws : List ZK60.Exec.Fp2) (result : SlotDef)
    (accepted : defineS (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut) pubs slot history draws = .ok result) :
    ∀ table, Tab.priv table ∈ result.tabs → table.slices.length + 2 ≤ 4 := by
  obtain ⟨_, rfl⟩ := defineS_ok accepted
  intro table present
  obtain ⟨symbolic, member, evaluated⟩ := List.mem_map.mp present
  have bounded := List.all_eq_true.mp (installed_symbolic_slices cnA cnM ioIn ioOut slot) _ member
  cases symbolic with
  | eq _ _ => cases evaluated
  | pub _ => cases evaluated
  | priv p =>
    simp only [TabS.eval, Tab.priv.injEq] at evaluated
    subst table
    simp only [boundedSymbolicTable, decide_eq_true_eq] at bounded
    simpa only [PrivS.eval, List.length_map] using Nat.add_le_add_right bounded 2

/-- Each evaluated private table in the installed symbolic program has at most two slices. -/
theorem w16_defined_part_bound (tag : ZK60.Exec.MTag) (lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule)
    (ioIn ioOut : Nat)
    (opening : (ZK60.Exec.HIn → ZK60.Exec.Dig) → Cm → List ZClaim → ZK60.Exec.Tr → Except String Unit)
    (layer : ZK60.RunShape.Shield.ShieldLayer)
    (weights : ZK60.Block.BlockPublic (ZK60.RunShape.Shield.shieldShape layer)) :
    DefinedPartBound 4
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.covParamsW16R lr tag ioIn ioOut opening layer weights) := by
  intro slot history draws result accepted table present
  exact defined_symbolic_slices _ _ ioIn ioOut _ slot history draws result accepted table present

end ClaimSource

#print axioms ClaimSource.w16_defined_part_bound
