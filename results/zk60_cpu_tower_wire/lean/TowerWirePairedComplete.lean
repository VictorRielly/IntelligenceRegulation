import TowerWirePairedSplit

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec

theorem paired_complete_eq (aShape hShape : Cols) (positions : List Nat) (a h : List UInt8) :
    (do
      let (columns, aRest, hRest) ← pairedModel aShape hShape positions a h
      guard (aRest = [] ∧ hRest = [])
      some columns) = (do
      let (aColumns, aRest) ← rdMany (rdOpened aShape) positions.length a
      let (hColumns, hRest) ← rdMany (rdOpened hShape) positions.length h
      guard (aRest = [] ∧ hRest = [])
      guard (aColumns.map Opened.pos = positions ∧ hColumns.map Opened.pos = positions)
      some (joinColumns aColumns hColumns)) := by
  rw [pairedModel_many]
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

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.paired_complete_eq
