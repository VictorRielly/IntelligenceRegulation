import TowerWireExpected
import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

def oldColumnOf (column : tower_first.OldColumn) : OldCol :=
  ⟨column.position.val, columnOf column.a, columnOf column.h⟩

def pairedView (result : core.result.Result
    (alloc.vec.Vec tower_first.OldColumn × Slice U8 × Slice U8) frontier_read.Refusal) :
    Option (List OldCol × List UInt8 × List UInt8) :=
  observe (fun triple => (triple.1.val.map oldColumnOf,
    toExecBytes triple.2.1.val, toExecBytes triple.2.2.val)) result

def prependPaired (front : List OldCol) :
    Option (List OldCol × List UInt8 × List UInt8) → Option (List OldCol × List UInt8 × List UInt8)
  | none => none
  | some (values, a, h) => some (front ++ values, a, h)

def pairedModel (aShape hShape : Cols) :
    List Nat → List UInt8 → List UInt8 → Option (List OldCol × List UInt8 × List UInt8)
  | [], a, h => some ([], a, h)
  | position :: positions, a, h => do
    let (aColumn, aRest) ← expectedModel aShape position a
    let (hColumn, hRest) ← expectedModel hShape position h
    let (columns, aEnd, hEnd) ← pairedModel aShape hShape positions aRest hRest
    some ((⟨position, aColumn, hColumn⟩ : OldCol) :: columns, aEnd, hEnd)

theorem prependPaired_nil (value : Option (List OldCol × List UInt8 × List UInt8)) :
    prependPaired [] value = value := by
  cases value with
  | none => rfl
  | some triple => rcases triple with ⟨values, a, h⟩; rfl

theorem prependPaired_cons (front : List OldCol) (value : OldCol)
    (tail : Option (List OldCol × List UInt8 × List UInt8)) :
    prependPaired (front ++ [value]) tail =
      prependPaired front (do
        let (values, a, h) ← tail
        some (value :: values, a, h)) := by
  cases tail with
  | none => rfl
  | some triple =>
    rcases triple with ⟨values, a, h⟩
    simp only [prependPaired, Bind.bind, Option.bind, List.append_assoc, List.singleton_append]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.prependPaired_nil
#print axioms SlotVerify.TowerWire.prependPaired_cons
