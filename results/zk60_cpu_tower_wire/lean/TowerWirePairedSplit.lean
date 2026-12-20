import TowerWirePairedModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec

def selectedModel (shape : Cols) : List Nat → Rd (List Opened)
  | [], bytes => some ([], bytes)
  | position :: positions, bytes => do
    let (column, rest) ← expectedModel shape position bytes
    let (columns, ending) ← selectedModel shape positions rest
    some ((⟨position, column⟩ : Opened) :: columns, ending)

def selectedMany (shape : Cols) (positions : List Nat) (bytes : List UInt8) :
    Option (List Opened × List UInt8) := do
  let (columns, rest) ← rdMany (rdOpened shape) positions.length bytes
  if columns.map Opened.pos = positions then some (columns, rest) else none

theorem selectedModel_many (shape : Cols) (positions : List Nat) (bytes : List UInt8) :
    selectedModel shape positions bytes = selectedMany shape positions bytes := by
  induction positions generalizing bytes with
  | nil => simp only [selectedModel, selectedMany, List.length_nil, rdMany,
      Bind.bind, Option.bind, List.map_nil, ↓reduceIte]
  | cons position positions ih =>
    rw [selectedModel, expected_from_opened]
    simp only [selectedMany, List.length_cons, rdMany]
    cases parsed : rdOpened shape bytes with
    | none => rfl
    | some pair =>
      rcases pair with ⟨column, rest⟩
      rcases column with ⟨actual, body⟩
      by_cases same : actual = position
      · subst actual
        simp only [Bind.bind, Option.bind, ↓reduceIte]
        rw [ih]
        simp only [selectedMany, Bind.bind, Option.bind]
        cases tail : rdMany (rdOpened shape) positions.length rest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨columns, ending⟩
          simp only [Option.map_some, List.map_cons, List.cons.injEq, true_and]
          by_cases ordered : columns.map Opened.pos = positions
          · simp only [ordered, ↓reduceIte]
          · simp only [ordered, ↓reduceIte]
      · simp only [Bind.bind, Option.bind, same, ↓reduceIte]
        cases tail : rdMany (rdOpened shape) positions.length rest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨columns, ending⟩
          simp only [Option.map_some, List.map_cons, List.cons.injEq, same,
            false_and, ↓reduceIte]

def joinColumns (a h : List Opened) : List OldCol :=
  List.zipWith (fun left right => ⟨left.pos, left.col, right.col⟩) a h

theorem pairedModel_split (aShape hShape : Cols) (positions : List Nat)
    (a h : List UInt8) :
    pairedModel aShape hShape positions a h = (do
      let (aColumns, aRest) ← selectedModel aShape positions a
      let (hColumns, hRest) ← selectedModel hShape positions h
      some (joinColumns aColumns hColumns, aRest, hRest)) := by
  induction positions generalizing a h with
  | nil => simp only [pairedModel, selectedModel, Bind.bind, Option.bind,
      joinColumns, List.zipWith_nil_left]
  | cons position positions ih =>
    rw [pairedModel, selectedModel, selectedModel]
    cases aRead : expectedModel aShape position a with
    | none => rfl
    | some pair =>
      rcases pair with ⟨aColumn, aRest⟩
      simp only [Bind.bind, Option.bind]
      cases hRead : expectedModel hShape position h with
      | none =>
        cases selectedModel aShape positions aRest with
        | none => rfl
        | some pair => rcases pair with ⟨columns, rest⟩; rfl
      | some pair =>
        rcases pair with ⟨hColumn, hRest⟩
        simp only [Bind.bind, Option.bind]
        rw [ih]
        simp only [Bind.bind, Option.bind]
        cases aTail : selectedModel aShape positions aRest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨aColumns, aEnd⟩
          simp only
          cases hTail : selectedModel hShape positions hRest with
          | none => rfl
          | some pair =>
            rcases pair with ⟨hColumns, hEnd⟩
            simp only [joinColumns, List.zipWith_cons_cons]

theorem pairedModel_many (aShape hShape : Cols) (positions : List Nat)
    (a h : List UInt8) :
    pairedModel aShape hShape positions a h = (do
      let (aColumns, aRest) ← selectedMany aShape positions a
      let (hColumns, hRest) ← selectedMany hShape positions h
      some (joinColumns aColumns hColumns, aRest, hRest)) := by
  rw [pairedModel_split]
  simp only [selectedModel_many]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.selectedModel_many
#print axioms SlotVerify.TowerWire.pairedModel_split
#print axioms SlotVerify.TowerWire.pairedModel_many
