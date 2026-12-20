import TowerWireExtensions
import TowerWireMany
import TowerWireNormalize

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open D102.FieldBridge (toExecFp)
open ZK60.B6b.TowerExec

abbrev columnReader := tower_read.ColumnReader.Insts.Slot_ir_evalTower_readReaderColumn
abbrev openedReader := tower_read.OpenedReader.Insts.Slot_ir_evalTower_readReaderOpened
abbrev baseColumnReader := tower_read.BaseColumnReader.Insts.Slot_ir_evalTower_readReaderBaseColumn

theorem words_refines (count : Usize) : ReaderRefines (fun wire => tower_read.many wordReader () wire count)
    (fun words : alloc.vec.Vec field.Fp => words.val.map toExecFp) (rdMany rdWord count.val) :=
  fun wire => many_refines wordReader () toExecFp rdWord word_refines wire count

theorem digests_refines (count : Usize) : ReaderRefines (fun wire => tower_read.many digestReader () wire count)
    (fun values : alloc.vec.Vec (Array U8 32#usize) => values.val.map toExecDig) (rdMany rdDig count.val) :=
  fun wire => many_refines digestReader () toExecDig rdDig digest_reader_refines wire count

theorem extensions_refines (count : Usize) : ReaderRefines (fun wire => tower_read.many extReader () wire count)
    (fun values : alloc.vec.Vec field.Fp2 => values.val.map toWord) (rdMany rdExt count.val) :=
  fun wire => many_refines extReader () toWord rdExt extension_refines wire count

def columnNative (shape : tower_read.Columns) :=
  bindReader (fun wire => tower_read.many wordReader () wire shape.rows) fun words =>
    bindReader (digestReader.read ()) fun salt =>
      bindReader (fun wire => tower_read.many digestReader () wire shape.depth) fun path wire =>
        ok (.Ok ((⟨words, salt, path⟩ : tower_read.Column), wire))

theorem column_normalized (shape : tower_read.Columns) :
    columnReader.read ⟨shape⟩ = columnNative shape := by
  funext wire
  simp only [columnReader, tower_read.ColumnReader.Insts.Slot_ir_evalTower_readReaderColumn.read,
    columnNative, bindReader, ← try_result_eq, uncurry_project, wordReader, digestReader,
    tower_read.DigestReader.Insts.Slot_ir_evalTower_readReaderArrayU832.read]
  congr 1
  funext firstResult
  cases firstResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨words, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext secondResult
    cases secondResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair =>
      rcases pair with ⟨salt, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext thirdResult
      cases thirdResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
      | Ok pair => rcases pair with ⟨path, rest⟩; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem column_reader_refines (shape : tower_read.Columns) :
    ReaderRefines (columnReader.read ⟨shape⟩) columnOf (rdBody (colsOf shape)) := by
  rw [column_normalized]
  have composed : ReaderRefines (columnNative shape) columnOf (fun bytes => do
      let (words, rest) ← rdMany rdWord shape.rows.val bytes
      let (salt, rest) ← rdDig rest
      let (path, rest) ← rdMany rdDig shape.depth.val rest
      some ((⟨words, salt, path⟩ : Col), rest)) := by
    unfold columnNative
    refine bind_reader_refines _ _ _ columnOf _ (fun words bytes => do
      let (salt, rest) ← rdDig bytes
      let (path, rest) ← rdMany rdDig shape.depth.val rest
      some ((⟨words, salt, path⟩ : Col), rest)) (words_refines shape.rows) ?_
    intro words
    refine bind_reader_refines _ _ _ columnOf _ (fun salt bytes => do
      let (path, rest) ← rdMany rdDig shape.depth.val bytes
      some ((⟨words.val.map toExecFp, salt, path⟩ : Col), rest)) digest_reader_refines ?_
    intro salt
    refine bind_reader_refines _ _ _ columnOf _
      (fun path bytes => some ((⟨words.val.map toExecFp, toExecDig salt, path⟩ : Col), bytes))
      (digests_refines shape.depth) ?_
    intro path
    exact pure_reader_refines (⟨words, salt, path⟩ : tower_read.Column) columnOf
  convert composed using 1
  funext bytes
  simp only [rdBody, colsOf, Bind.bind, Option.bind, Option.map]
  cases words : rdMany rdWord shape.rows.val bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨words, rest⟩
    dsimp only
    cases salt : rdDig rest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨salt, rest⟩
      dsimp only
      cases rdMany rdDig shape.depth.val rest <;> rfl

def foldNative (rounds : Usize) :=
  bindReader (extReader.read ()) fun mask =>
    bindReader (fun wire => tower_read.many pairReader () wire rounds) fun pairs wire =>
      ok (.Ok ((⟨mask, pairs⟩ : tower_read.Fold), wire))

theorem fold_normalized (rounds : Usize) :
    (fun wire => tower_read.fold wire rounds) = foldNative rounds := by
  funext wire
  simp only [tower_read.fold, foldNative, bindReader, ← try_result_eq, uncurry_project, extReader, pairReader]
  congr 1
  funext firstResult
  cases firstResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
  | Ok pair =>
    rcases pair with ⟨mask, rest⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext secondResult
    cases secondResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]
    | Ok pair => rcases pair with ⟨rounds, rest⟩; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair]

theorem fold_refines (rounds : Usize) :
    ReaderRefines (fun wire => tower_read.fold wire rounds) foldOf (rdFold rounds.val) := by
  rw [fold_normalized]
  have pairs : ReaderRefines (fun wire => tower_read.many pairReader () wire rounds)
      (fun values : alloc.vec.Vec (field.Fp2 × field.Fp2) =>
        values.val.map fun pair => (toWord pair.1, toWord pair.2)) (rdMany pairModel rounds.val) :=
    fun wire => many_refines pairReader () _ pairModel pair_refines wire rounds
  have composed : ReaderRefines (foldNative rounds) foldOf (fun bytes => do
      let (mask, rest) ← rdExt bytes
      let (pairs, rest) ← rdMany pairModel rounds.val rest
      some ((⟨mask, pairs⟩ : FoldP), rest)) := by
    unfold foldNative
    refine bind_reader_refines _ _ _ foldOf _ (fun mask bytes => do
      let (pairs, rest) ← rdMany pairModel rounds.val bytes
      some ((⟨mask, pairs⟩ : FoldP), rest)) extension_refines ?_
    intro mask
    refine bind_reader_refines _ _ _ foldOf _
      (fun pairs bytes => some ((⟨toWord mask, pairs⟩ : FoldP), bytes)) pairs ?_
    intro pairs
    exact pure_reader_refines (⟨mask, pairs⟩ : tower_read.Fold) foldOf
  convert composed using 1
  funext bytes
  rw [rdFold]
  simp only [Bind.bind]
  cases maskRead : rdExt bytes with
  | none => rfl
  | some pair =>
    rcases pair with ⟨mask, rest⟩
    simp only [Option.bind_some]
    rw [Option.map_eq_bind]
    apply congrArg₂ Option.bind
    · congr 1
      funext b
      rw [pairModel]
      cases rdExt b with
      | none => rfl
      | some value =>
        rcases value with ⟨x, r⟩
        congr 1
    · funext value
      rcases value with ⟨pairs, ending⟩
      rfl

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.words_refines
#print axioms SlotVerify.TowerWire.digests_refines
#print axioms SlotVerify.TowerWire.extensions_refines
#print axioms SlotVerify.TowerWire.column_normalized
#print axioms SlotVerify.TowerWire.column_reader_refines
#print axioms SlotVerify.TowerWire.fold_normalized
#print axioms SlotVerify.TowerWire.fold_refines
