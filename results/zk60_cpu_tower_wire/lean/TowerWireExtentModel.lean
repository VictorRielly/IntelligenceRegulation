import FrontierPositionModel
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockExtent

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open TowerBlockExtent
open FrontierPositions (modelSelected modelMissing)
open private sortedUnique missingSiblings from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def missingCount : Nat → List Nat → Nat
  | 0, _ => 0
  | n + 1, selected => (modelMissing selected).length +
      missingCount n (modelSelected (selected.map (fun i => i / 2)))

def extentModel (rows depth : Nat) (positions : List Nat) : Nat :=
  let selected := modelSelected positions
  selected.length * (8 * rows + 32) + missingCount depth selected * 32

theorem selected_perm_erase (positions : List Nat) :
    (modelSelected positions).Perm positions.eraseDups := by
  apply (List.perm_ext_iff_of_nodup (nodup_sortedUnique positions)
    (nodup_eraseDups _ positions le_rfl)).mpr
  intro value
  rw [List.mem_eraseDups]
  exact (RetainedFrontier.sortedUnique_exact positions).2 value

theorem missingCount_eq (n : Nat) (left right : List Nat) (same : left.Perm right) :
    missingCount n left = peMiss n right := by
  induction n generalizing left right with
  | zero => rfl
  | succ n ih =>
    have parents : (modelSelected (left.map (fun i => i / 2))).Perm
        (right.map (fun i => i / 2)).eraseDups := by
      apply (List.perm_ext_iff_of_nodup (nodup_sortedUnique _)
        (nodup_eraseDups _ _ le_rfl)).mpr
      intro value
      rw [List.mem_eraseDups]
      change value ∈ sortedUnique (left.map (fun i => i / 2)) ↔ _
      rw [(RetainedFrontier.sortedUnique_exact _).2]
      exact (same.map (fun i => i / 2)).mem_iff
    rw [missingCount, peMiss, ih _ _ parents]
    congr 1
    exact (missingSiblings_length left).trans (filter_perm_length left right same)

theorem extentModel_eq (shape : Shp) (positions : List Nat) :
    extentModel shape.lanes shape.codeLog positions = BlockFirstWire.payloadExtent shape positions := by
  have same := selected_perm_erase positions
  rw [payloadExtent_eq, extentModel, same.length_eq, missingCount_eq _ _ _ same]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.selected_perm_erase
#print axioms SlotVerify.TowerWire.missingCount_eq
#print axioms SlotVerify.TowerWire.extentModel_eq
