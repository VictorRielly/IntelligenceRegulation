import TowerWireOpened

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.B6b.TowerExec

def laterNative (shape : tower_read.Columns) (rounds : Usize) :=
  bindReader (digestReader.read ()) fun root =>
    bindReader (fun wire => tower_read.fold wire rounds) fun fold =>
      bindReader (fun wire => tower_read.many openedReader ⟨shape⟩ wire shape.count) fun columns wire =>
        ok (.Ok ((⟨root, fold, columns⟩ : tower_read.Later), wire))

theorem later_normalized (shape : tower_read.Columns) (rounds : Usize) :
    (fun wire => tower_read.later wire shape rounds) = laterNative shape rounds := by
  funext wire
  simp only [tower_read.later, laterNative, bindReader, ← try_result_eq, uncurry_project, openedReader, digestReader,
    tower_read.DigestReader.Insts.Slot_ir_evalTower_readReaderArrayU832.read]
  congr 1
  funext rootResult
  cases rootResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨root, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext foldResult
    cases foldResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨fold, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext columnsResult
      cases columnsResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok pair =>
        rcases pair with ⟨columns, rest⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem later_refines (shape : tower_read.Columns) (rounds : Usize) (supported : shape.depth.val ≤ 30) :
    ReaderRefines (fun wire => tower_read.later wire shape rounds) laterOf
      (rdLater (colsOf shape) rounds.val) := by
  rw [later_normalized]
  have columns : ReaderRefines (fun wire => tower_read.many openedReader ⟨shape⟩ wire shape.count)
      (fun values : alloc.vec.Vec tower_read.Opened => values.val.map openedOf)
      (rdMany (rdOpened (colsOf shape)) shape.count.val) :=
    fun wire => many_refines openedReader ⟨shape⟩ openedOf _ (opened_refines shape supported) wire shape.count
  have composed : ReaderRefines (laterNative shape rounds) laterOf (fun bytes => do
      let (root, rest) ← rdDig bytes
      let (fold, rest) ← rdFold rounds.val rest
      let (columns, rest) ← rdMany (rdOpened (colsOf shape)) shape.count.val rest
      some ((⟨root, fold, columns⟩ : LaterP), rest)) := by
    unfold laterNative
    refine bind_reader_refines _ _ _ laterOf _ (fun root bytes => do
      let (fold, rest) ← rdFold rounds.val bytes
      let (columns, rest) ← rdMany (rdOpened (colsOf shape)) shape.count.val rest
      some ((⟨root, fold, columns⟩ : LaterP), rest)) digest_reader_refines ?_
    intro root
    refine bind_reader_refines _ _ _ laterOf _ (fun fold bytes => do
      let (columns, rest) ← rdMany (rdOpened (colsOf shape)) shape.count.val bytes
      some ((⟨toExecDig root, fold, columns⟩ : LaterP), rest)) (fold_refines rounds) ?_
    intro fold
    refine bind_reader_refines _ _ _ laterOf _ (fun columns bytes => some ((⟨toExecDig root, foldOf fold, columns⟩ : LaterP), bytes)) columns ?_
    intro columns
    exact pure_reader_refines (⟨root, fold, columns⟩ : tower_read.Later) laterOf
  convert composed using 1
  funext bytes
  have countEq : (colsOf shape).count = shape.count.val := rfl
  simp only [rdLater, countEq, Bind.bind, Option.bind, Option.map]
  cases rootRead : rdDig bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨root, rest⟩
    dsimp only
    cases foldRead : rdFold rounds.val rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨fold, rest⟩
      dsimp only
      cases columnsRead : rdMany (rdOpened (colsOf shape)) shape.count.val rest with
      | none => rfl
      | some pair =>
        rcases pair with ⟨columns, rest⟩
        dsimp only

def baseNative (shape : tower_read.Columns) (messageWords padWords : Usize) :=
  bindReader (digestReader.read ()) fun root =>
    bindReader (extReader.read ()) fun target =>
      bindReader (fun wire => tower_read.many extReader () wire messageWords) fun message =>
        bindReader (fun wire => tower_read.many extReader () wire padWords) fun pads =>
          bindReader (fun wire => tower_read.many baseColumnReader ⟨shape⟩ wire shape.count) fun columns wire =>
            ok (.Ok ((⟨root, target, message, pads, columns⟩ : tower_read.Base), wire))

theorem base_normalized (shape : tower_read.Columns) (messageWords padWords : Usize) :
    (fun wire => tower_read.base wire shape messageWords padWords) = baseNative shape messageWords padWords := by
  funext wire
  simp only [tower_read.base, baseNative, bindReader, ← try_result_eq, uncurry_project, baseColumnReader, extReader, digestReader,
    tower_read.DigestReader.Insts.Slot_ir_evalTower_readReaderArrayU832.read]
  congr 1
  funext rootResult
  cases rootResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨root, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext targetResult
    cases targetResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨target, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext messageResult
      cases messageResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok pair =>
        rcases pair with ⟨message, rest⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        congr 1
        funext padsResult
        cases padsResult with
        | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
        | Ok pair =>
          rcases pair with ⟨pads, rest⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          congr 1
          funext columnsResult
          cases columnsResult with
          | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
          | Ok pair =>
            rcases pair with ⟨columns, rest⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem base_refines (shape : tower_read.Columns) (messageWords padWords : Usize)
    (supported : shape.depth.val ≤ 30) :
    ReaderRefines (fun wire => tower_read.base wire shape messageWords padWords) baseOf
      (rdBase (colsOf shape) messageWords.val padWords.val) := by
  rw [base_normalized]
  have columns : ReaderRefines (fun wire => tower_read.many baseColumnReader ⟨shape⟩ wire shape.count)
      (fun values : alloc.vec.Vec tower_read.BaseColumn => values.val.map baseColumnOf)
      (rdMany (rdBaseCol (colsOf shape)) shape.count.val) :=
    fun wire => many_refines baseColumnReader ⟨shape⟩ baseColumnOf _ (base_column_refines shape supported) wire shape.count
  have composed : ReaderRefines (baseNative shape messageWords padWords) baseOf (fun bytes => do
      let (root, rest) ← rdDig bytes
      let (target, rest) ← rdExt rest
      let (message, rest) ← rdMany rdExt messageWords.val rest
      let (pads, rest) ← rdMany rdExt padWords.val rest
      let (columns, rest) ← rdMany (rdBaseCol (colsOf shape)) shape.count.val rest
      some ((⟨root, target, message, pads, columns⟩ : BaseP), rest)) := by
    unfold baseNative
    refine bind_reader_refines _ _ _ baseOf _ (fun root bytes => do
      let (target, rest) ← rdExt bytes
      let (message, rest) ← rdMany rdExt messageWords.val rest
      let (pads, rest) ← rdMany rdExt padWords.val rest
      let (columns, rest) ← rdMany (rdBaseCol (colsOf shape)) shape.count.val rest
      some ((⟨root, target, message, pads, columns⟩ : BaseP), rest)) digest_reader_refines ?_
    intro root
    refine bind_reader_refines _ _ _ baseOf _ (fun target bytes => do
      let (message, rest) ← rdMany rdExt messageWords.val bytes
      let (pads, rest) ← rdMany rdExt padWords.val rest
      let (columns, rest) ← rdMany (rdBaseCol (colsOf shape)) shape.count.val rest
      some ((⟨toExecDig root, target, message, pads, columns⟩ : BaseP), rest)) extension_refines ?_
    intro target
    refine bind_reader_refines _ _ _ baseOf _ (fun message bytes => do
      let (pads, rest) ← rdMany rdExt padWords.val bytes
      let (columns, rest) ← rdMany (rdBaseCol (colsOf shape)) shape.count.val rest
      some ((⟨toExecDig root, toWord target, message, pads, columns⟩ : BaseP), rest)) (extensions_refines messageWords) ?_
    intro message
    refine bind_reader_refines _ _ _ baseOf _ (fun pads bytes => do
      let (columns, rest) ← rdMany (rdBaseCol (colsOf shape)) shape.count.val bytes
      some ((⟨toExecDig root, toWord target, message.val.map toWord, pads, columns⟩ : BaseP), rest)) (extensions_refines padWords) ?_
    intro pads
    refine bind_reader_refines _ _ _ baseOf _ (fun columns bytes => some ((⟨toExecDig root, toWord target, message.val.map toWord, pads.val.map toWord, columns⟩ : BaseP), bytes)) columns ?_
    intro columns
    exact pure_reader_refines (⟨root, target, message, pads, columns⟩ : tower_read.Base) baseOf
  convert composed using 1
  funext bytes
  have countEq : (colsOf shape).count = shape.count.val := rfl
  simp only [rdBase, countEq, Bind.bind, Option.bind, Option.map]
  cases rootRead : rdDig bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨root, rest⟩
    dsimp only
    cases targetRead : rdExt rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨target, rest⟩
      dsimp only
      cases messageRead : rdMany rdExt messageWords.val rest with
      | none => rfl
      | some pair =>
        rcases pair with ⟨message, rest⟩
        dsimp only
        cases padsRead : rdMany rdExt padWords.val rest with
        | none => rfl
        | some pair =>
          rcases pair with ⟨pads, rest⟩
          dsimp only
          cases columnsRead : rdMany (rdBaseCol (colsOf shape)) shape.count.val rest with
          | none => rfl
          | some pair =>
            rcases pair with ⟨columns, rest⟩
            dsimp only

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.later_normalized
#print axioms SlotVerify.TowerWire.later_refines
#print axioms SlotVerify.TowerWire.base_normalized
#print axioms SlotVerify.TowerWire.base_refines
