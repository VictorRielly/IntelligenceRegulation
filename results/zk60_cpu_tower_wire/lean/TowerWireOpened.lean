import TowerWireRecords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.B6b.TowerExec

def openedNative (shape : tower_read.Columns) :=
  bindReader (indexReader.read ⟨shape.depth⟩) fun position =>
    bindReader (columnReader.read ⟨shape⟩) fun column wire =>
      ok (.Ok ((⟨position, column⟩ : tower_read.Opened), wire))

theorem opened_normalized (shape : tower_read.Columns) :
    openedReader.read ⟨shape⟩ = openedNative shape := by
  funext wire
  simp only [openedReader, tower_read.OpenedReader.Insts.Slot_ir_evalTower_readReaderOpened.read,
    openedNative, bindReader, ← try_result_eq, uncurry_project, indexReader, columnReader]
  congr 1
  funext positionResult
  cases positionResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨position, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext columnResult
    cases columnResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨column, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem opened_refines (shape : tower_read.Columns) (supported : shape.depth.val ≤ 30) :
    ReaderRefines (openedReader.read ⟨shape⟩) openedOf (rdOpened (colsOf shape)) := by
  rw [opened_normalized]
  have composed : ReaderRefines (openedNative shape) openedOf (fun bytes => do
      let (position, rest) ← rdIndex (colsOf shape) bytes
      let (column, rest) ← rdBody (colsOf shape) rest
      some ((⟨position, column⟩ : Opened), rest)) := by
    unfold openedNative
    refine bind_reader_refines _ _ _ openedOf _ (fun position bytes => do
      let (column, rest) ← rdBody (colsOf shape) bytes
      some ((⟨position, column⟩ : Opened), rest)) (index_reader_refines shape supported) ?_
    intro position
    refine bind_reader_refines _ _ _ openedOf _ (fun column bytes => some ((⟨position.val, column⟩ : Opened), bytes)) (column_reader_refines shape) ?_
    intro column
    exact pure_reader_refines (⟨position, column⟩ : tower_read.Opened) openedOf
  convert composed using 1
  funext bytes
  simp only [rdOpened, Bind.bind, Option.bind, Option.map]
  cases positionRead : rdIndex (colsOf shape) bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨position, rest⟩
    dsimp only
    cases columnRead : rdBody (colsOf shape) rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨column, rest⟩
      dsimp only

def baseColumnNative (shape : tower_read.Columns) :=
  bindReader (indexReader.read ⟨shape.depth⟩) fun position =>
    bindReader (columnReader.read ⟨shape⟩) fun data =>
      bindReader (columnReader.read ⟨shape⟩) fun mask wire =>
        ok (.Ok ((⟨position, data, mask⟩ : tower_read.BaseColumn), wire))

theorem base_column_normalized (shape : tower_read.Columns) :
    baseColumnReader.read ⟨shape⟩ = baseColumnNative shape := by
  funext wire
  simp only [baseColumnReader, tower_read.BaseColumnReader.Insts.Slot_ir_evalTower_readReaderBaseColumn.read,
    baseColumnNative, bindReader, ← try_result_eq, uncurry_project, indexReader, columnReader]
  congr 1
  funext positionResult
  cases positionResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨position, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext dataResult
    cases dataResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨data, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext maskResult
      cases maskResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok pair =>
        rcases pair with ⟨mask, rest⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem base_column_refines (shape : tower_read.Columns) (supported : shape.depth.val ≤ 30) :
    ReaderRefines (baseColumnReader.read ⟨shape⟩) baseColumnOf (rdBaseCol (colsOf shape)) := by
  rw [base_column_normalized]
  have composed : ReaderRefines (baseColumnNative shape) baseColumnOf (fun bytes => do
      let (position, rest) ← rdIndex (colsOf shape) bytes
      let (data, rest) ← rdBody (colsOf shape) rest
      let (mask, rest) ← rdBody (colsOf shape) rest
      some ((⟨position, data, mask⟩ : BaseCol), rest)) := by
    unfold baseColumnNative
    refine bind_reader_refines _ _ _ baseColumnOf _ (fun position bytes => do
      let (data, rest) ← rdBody (colsOf shape) bytes
      let (mask, rest) ← rdBody (colsOf shape) rest
      some ((⟨position, data, mask⟩ : BaseCol), rest)) (index_reader_refines shape supported) ?_
    intro position
    refine bind_reader_refines _ _ _ baseColumnOf _ (fun data bytes => do
      let (mask, rest) ← rdBody (colsOf shape) bytes
      some ((⟨position.val, data, mask⟩ : BaseCol), rest)) (column_reader_refines shape) ?_
    intro data
    refine bind_reader_refines _ _ _ baseColumnOf _ (fun mask bytes => some ((⟨position.val, columnOf data, mask⟩ : BaseCol), bytes)) (column_reader_refines shape) ?_
    intro mask
    exact pure_reader_refines (⟨position, data, mask⟩ : tower_read.BaseColumn) baseColumnOf
  convert composed using 1
  funext bytes
  simp only [rdBaseCol, Bind.bind, Option.bind, Option.map]
  cases positionRead : rdIndex (colsOf shape) bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨position, rest⟩
    dsimp only
    cases dataRead : rdBody (colsOf shape) rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨data, rest⟩
      dsimp only
      cases maskRead : rdBody (colsOf shape) rest with
      | none => rfl
      | some pair =>
        rcases pair with ⟨mask, rest⟩
        dsimp only

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.opened_normalized
#print axioms SlotVerify.TowerWire.opened_refines
#print axioms SlotVerify.TowerWire.base_column_normalized
#print axioms SlotVerify.TowerWire.base_column_refines
