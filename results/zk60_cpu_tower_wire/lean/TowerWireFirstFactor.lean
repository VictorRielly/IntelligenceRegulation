import TowerWireFirstModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open ZK60.Lib.SegmentRun.JHonest
open private BlockFirstWire.geometry from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

def firstListsModel (G : FirstGeo) (root : Dig) (fold : FoldP)
    (positions : List Nat) (a h : List UInt8) : Option FirstRungP := do
  let (aColumns, leftA) ← rdMany (rdOpened G.a.cols) G.a.checks a
  let (hColumns, leftH) ← rdMany (rdOpened G.h.cols) G.h.checks h
  guard (leftA = [] ∧ leftH = [])
  guard (aColumns.map Opened.pos = positions ∧ hColumns.map Opened.pos = positions)
  some ⟨root, fold, List.zipWith (fun a h => ⟨a.pos, a.col, h.col⟩) aColumns hColumns⟩

theorem first_finish_lists (G : FirstGeo) (root : Dig) (fold : FoldP)
    (positions : List Nat) (a h : List UInt8) (counts : G.a.checks = G.h.checks)
    (count : positions.length = G.a.checks) :
    firstFinishModel G.a.cols G.h.cols root fold positions a h =
      firstListsModel G root fold positions a h := by
  simpa only [firstListsModel, count, ← counts, joinColumns] using
    first_finish_model_readers G.a.cols G.h.cols root fold positions a h

theorem first_expanded_lists (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot root : Dig) (fold : FoldP) (positions : List Nat)
    (header aPayload hPayload : List UInt8) (counts : G.a.checks = G.h.checks)
    (count : positions.length = G.a.checks) :
    firstExpandedModel H (tags G.a.role) (tags G.h.role) G.a.cols G.h.cols
      aRoot hRoot root fold positions header aPayload hPayload = (do
        let a ← (expandR lrV2 H (tags G.a.role) (BlockFirstWire.geometry G.a) aRoot (header ++ aPayload)).toOption
        let h ← (expandR lrV2 H (tags G.h.role) (BlockFirstWire.geometry G.h) hRoot (header ++ hPayload)).toOption
        firstListsModel G root fold positions a h) := by
  have aGeometry : (⟨G.a.cols.count, G.a.cols.rows, G.a.cols.depth⟩ :
      ZK60.Lib.SegmentRun.JHonest.RetainedFrontier.Columns) = BlockFirstWire.geometry G.a := by
    simp only [Shp.cols, BlockFirstWire.geometry]
  have hGeometry : (⟨G.h.cols.count, G.h.cols.rows, G.h.cols.depth⟩ :
      ZK60.Lib.SegmentRun.JHonest.RetainedFrontier.Columns) = BlockFirstWire.geometry G.h := by
    simp only [Shp.cols, BlockFirstWire.geometry]
  rw [firstExpandedModel, aGeometry, hGeometry]
  simp only [first_finish_lists G root fold positions _ _ counts count]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_finish_lists
#print axioms SlotVerify.TowerWire.first_expanded_lists
