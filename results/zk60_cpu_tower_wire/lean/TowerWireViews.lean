import TowerWireReadBase
import SlotIrEvalBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std slot_ir_eval
open SlotIrEval (toWord)
open D102.FieldBridge (toExecFp)
open ZK60.B6b.TowerExec

def colsOf (shape : tower_read.Columns) : Cols :=
  ⟨shape.count.val, shape.rows.val, shape.depth.val⟩

def columnOf (column : tower_read.Column) : Col :=
  ⟨column.words.val.map toExecFp, toExecDig column.salt, column.path.val.map toExecDig⟩

def foldOf (fold : tower_read.Fold) : FoldP :=
  ⟨toWord fold.mask_sum, fold.rounds.val.map fun pair => (toWord pair.1, toWord pair.2)⟩

def openedOf (opened : tower_read.Opened) : Opened :=
  ⟨opened.position.val, columnOf opened.column⟩

def laterOf (later : tower_read.Later) : LaterP :=
  ⟨toExecDig later.next_root, foldOf later.fold, later.columns.val.map openedOf⟩

def baseColumnOf (column : tower_read.BaseColumn) : BaseCol :=
  ⟨column.position.val, columnOf column.data, columnOf column.mask⟩

def baseOf (base : tower_read.Base) : BaseP :=
  ⟨toExecDig base.mask_root, toWord base.mask_target, base.message.val.map toWord,
    base.pads.val.map toWord, base.columns.val.map baseColumnOf⟩

end SlotVerify.TowerWire
