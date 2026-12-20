import TowerWireExpanded
import TowerWireHeaderFacts
import TowerWireMagic

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open ZK60.Lib.SegmentRun.JHonest
open private BlockFirstWire.geometry from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

theorem first_finish_model_readers (aShape hShape : Cols) (root : Dig) (fold : FoldP)
    (positions : List Nat) (a h : List UInt8) :
    firstFinishModel aShape hShape root fold positions a h = (do
      let (aColumns, aRest) ← rdMany (rdOpened aShape) positions.length a
      let (hColumns, hRest) ← rdMany (rdOpened hShape) positions.length h
      guard (aRest = [] ∧ hRest = [])
      guard (aColumns.map Opened.pos = positions ∧ hColumns.map Opened.pos = positions)
      some (⟨root, fold, joinColumns aColumns hColumns⟩ : FirstRungP)) := by
  rw [firstFinishModel, pairedModel_many]
  simp only [selectedMany]
  cases aRead : rdMany (rdOpened aShape) positions.length a with
  | none => rfl
  | some pair =>
    rcases pair with ⟨aColumns, aRest⟩
    cases hRead : rdMany (rdOpened hShape) positions.length h with
    | none =>
      by_cases aOrder : aColumns.map Opened.pos = positions <;>
        simp [Bind.bind, Option.bind, aOrder]
    | some pair =>
      rcases pair with ⟨hColumns, hRest⟩
      by_cases aOrder : aColumns.map Opened.pos = positions <;>
        by_cases hOrder : hColumns.map Opened.pos = positions <;>
        by_cases empty : aRest = [] ∧ hRest = [] <;>
        simp [Bind.bind, Option.bind, aOrder, hOrder, empty, guard]

def firstAfterHeaderModel (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot root : Dig) (fold : FoldP) (header : List UInt8) (positions : List Nat)
    (bytes : List UInt8) : Option FirstRungP := do
  let (aPayload, rest) ← rdTake (BlockFirstWire.payloadExtent G.a positions) bytes
  let (hPayload, ending) ← rdTake (BlockFirstWire.payloadExtent G.h positions) rest
  if ending = [] then
    firstExpandedModel H (tags G.a.role) (tags G.h.role) G.a.cols G.h.cols
      aRoot hRoot root fold positions header aPayload hPayload
  else none

def firstReadModel (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) : Option FirstRungP := do
  if G.a.checks = G.h.checks then
    let rest ← magicModel BlockFirstWire.magic bytes
    let (root, rest) ← rdDig rest
    let (fold, rest) ← rdFold G.k rest
    let (header, rest) ← rdTake (G.a.checks * 8) rest
    let (positions, ending) ← rdMany (rdIndex G.a.cols) G.a.checks header
    if ending = [] then firstAfterHeaderModel H tags G aRoot hRoot root fold header positions rest
    else none
  else none

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_finish_model_readers
