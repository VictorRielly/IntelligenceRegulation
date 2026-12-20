import TowerWireOpened

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec

def expectedModel (shape : Cols) (expected : Nat) : Rd Col := fun bytes => do
  let (position, rest) ← rdIndex shape bytes
  if position = expected then rdBody shape rest else none

theorem record_refines (shape : tower_read.Columns) (expected : Usize)
    (supported : shape.depth.val ≤ 30) :
    ReaderRefines (fun wire => tower_first.record wire shape expected) columnOf
      (expectedModel (colsOf shape) expected.val) := by
  intro wire
  obtain ⟨indexOut, indexRun, indexView⟩ := index_reader_refines shape supported wire
  cases indexOut with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [indexReader] at indexRun
      simp only [tower_first.record, indexRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [expectedModel, ← indexView]
      rfl
  | Ok pair =>
    rcases pair with ⟨position, rest⟩
    have indexModel : rdIndex (colsOf shape) (toExecBytes wire.val) =
        some (position.val, toExecBytes rest.val) := indexView.symm
    by_cases sameValue : position.val = expected.val
    · have same : position = expected := UScalar.eq_of_val_eq sameValue
      obtain ⟨out, ran, viewed⟩ := column_reader_refines shape rest
      refine ⟨out, ?_, ?_⟩
      · simp only [indexReader] at indexRun
        simp only [columnReader] at ran
        simp only [tower_first.record, indexRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ran]
      · rw [expectedModel, indexModel]
        simpa only [Bind.bind, Option.bind, sameValue, ↓reduceIte] using viewed
    · have different : position ≠ expected := fun same => sameValue (congrArg UScalar.val same)
      have differs : (position != expected) = true := by simp [different]
      refine ⟨.Err .Position, ?_, ?_⟩
      · simp only [indexReader] at indexRun
        simp only [tower_first.record, indexRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, differs, ↓reduceIte]
      · simp only [expectedModel, indexModel, Bind.bind, Option.bind, sameValue, ↓reduceIte,
          readView, observe]

theorem expected_from_opened (shape : Cols) (expected : Nat) (bytes : List UInt8) :
    expectedModel shape expected bytes = (do
      let (column, rest) ← rdOpened shape bytes
      if column.pos = expected then some (column.col, rest) else none) := by
  rw [expectedModel, rdOpened]
  cases index : rdIndex shape bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨position, rest⟩
    dsimp only
    by_cases same : position = expected
    · cases bodyRead : rdBody shape rest with
      | none => simp only [Bind.bind, Option.bind, Option.map, bodyRead, same, ↓reduceIte]
      | some pair =>
        rcases pair with ⟨column, ending⟩
        simp only [Bind.bind, Option.bind, Option.map, bodyRead, same, ↓reduceIte]
    · cases bodyRead : rdBody shape rest with
      | none => simp only [Bind.bind, Option.bind, Option.map, bodyRead, same, ↓reduceIte]
      | some pair =>
        rcases pair with ⟨column, ending⟩
        simp only [Bind.bind, Option.bind, Option.map, bodyRead, same, ↓reduceIte]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.record_refines
#print axioms SlotVerify.TowerWire.expected_from_opened
