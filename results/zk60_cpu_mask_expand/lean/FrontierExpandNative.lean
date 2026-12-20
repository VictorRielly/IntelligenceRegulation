import FrontierExpandTail

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierExpand

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables FrontierPositions FrontierLoop
open FrontierRead (observe message)
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR readInitialLevelR)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit)
open D102.TranscriptBridge (toExecBytes)
open private sortedUnique rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem expand_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tag : MTag) (count rows depth : Usize) (root : NativeDigest) (wire : Slice U8) :
    ∃ result, frontier_expand.expand step hash (tag.leaf.map ofExecDig) (tag.node.map ofExecDig)
        count rows depth root wire = ok result ∧
      observe (fun out => toExecBytes out.val) result =
        expandR lrV2 H tag ⟨count.val, rows.val, depth.val⟩ (toExecDig root) (toExecBytes wire.val) := by
  obtain ⟨geometry, geometryRun, geometryView⟩ := FrontierGeometry.geometry_refines_64 platform count rows depth
  cases geometry with
  | Err error =>
    refine ⟨.Err error, ?_, ?_⟩
    · simp only [frontier_expand.expand, geometryRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · rw [expandR_staged, expandModel, ← geometryView]
      rfl
  | Ok pair =>
    rcases pair with ⟨payload, total⟩
    have geometryModel : jOutColumnsLimit count.val rows.val depth.val = .ok total.val := geometryView.symm
    obtain ⟨supported, payloadSize, totalValue, totalBound, storageBound⟩ :=
      geometry_success count rows depth payload total geometryRun
    obtain ⟨parsed, positionsRun, positionsView⟩ := FrontierPositionRead.positions_refines wire count depth supported rows.val
    cases parsed with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · simp only [frontier_expand.expand, geometryRun, positionsRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · rw [expandR_staged, expandModel, geometryModel]
        simp only [Bind.bind, Except.bind]
        rw [← positionsView]
        rfl
    | Ok pair =>
      rcases pair with ⟨positions, rest⟩
      have positionsModel : ZK60.Exec.Block.rdMany (rdPosition ⟨count.val, rows.val, depth.val⟩)
          count.val (toExecBytes wire.val) = .ok (positions.val.map UScalar.val, toExecBytes rest.val) := positionsView.symm
      have positionCount := position_count count depth rows.val supported wire rest positions positionsRun
      obtain ⟨selected, selectedRun, selectedView, selectedBound⟩ := sorted_unique_refines positions.deref
      simp only [alloc.vec.Vec.deref, Slice.from_val, modelSelected] at selectedView selectedBound
      have selectedCount : selected.val.length ≤ count.val := by omega
      have selectedDeref : selected.deref.val.map UScalar.val = selected.val.map UScalar.val := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      have selectedSize : selected.deref.val.length = selected.val.length := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      obtain ⟨initialized, initialRun, initialRelation⟩ := FrontierInitial.initial_refines step hash H agrees tag
        count.val depth.val rows payload selected.deref rest payloadSize
      rw [selectedDeref] at initialRelation
      cases initialized with
      | Err error =>
        change readInitialLevelR lrV2 H tag ⟨count.val, rows.val, depth.val⟩
          (selected.val.map UScalar.val) (toExecBytes rest.val) = .error (message error) at initialRelation
        refine ⟨.Err error, ?_, ?_⟩
        · simp only [frontier_expand.expand, geometryRun, positionsRun, selectedRun, initialRun,
            bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        · rw [expandR_staged, expandModel, geometryModel]
          simp only [Bind.bind, Except.bind]
          rw [positionsModel]
          simp only [Bind.bind, Except.bind]
          rw [← selectedView, initialRelation]
          rfl
      | Ok triple =>
        rcases triple with ⟨records, nodes, afterInitial⟩
        rcases initialRelation with ⟨⟨modelRecords, tree, afterBytes⟩, initialModel,
          recordsSame, nodesSame, wireEq, _, nodeSize⟩
        change nodes.val.length = selected.deref.val.length at nodeSize
        rw [selectedSize] at nodeSize
        have sized := FrontierInitial.initial_records_sized H tag ⟨count.val, rows.val, depth.val⟩
          (selected.val.map UScalar.val) (toExecBytes rest.val) (modelRecords, tree, afterBytes) initialModel
        have storage : nodes.val.length + 2 * count.val * depth.val ≤ Usize.max := by
          rw [nodeSize]
          exact FrontierLevel.initial_level_budget Usize.max count.val depth.val selected.val.length
            selectedCount storageBound
        have outputRoom : positions.val.length * FrontierRestore.recordWidth rows.val depth.val ≤ Usize.max := by
          rw [positionCount, ← totalValue]
          exact totalBound
        obtain ⟨result, tailRun, tailModel⟩ := afterInitial_refines step hash H agrees tag count.val rows.val
          depth supported positions selected records nodes afterInitial root modelRecords tree
          recordsSame nodesSame sized selectedCount storage outputRoom
        refine ⟨result, ?_, ?_⟩
        · have tailEq : frontier_expand.expand step hash (tag.leaf.map ofExecDig) (tag.node.map ofExecDig)
              count rows depth root wire =
              afterInitialNative step hash tag depth positions selected records nodes afterInitial root := by
            simp only [frontier_expand.expand, geometryRun, positionsRun, selectedRun, initialRun,
              bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
              afterInitialNative, FrontierFinish.finishNative]
            congr 1
          exact tailEq.trans tailRun
        · rw [expandR_staged, expandModel, geometryModel]
          simp only [Bind.bind, Except.bind]
          rw [positionsModel]
          simp only [Bind.bind, Except.bind]
          rw [← selectedView, initialModel]
          rw [wireEq] at tailModel
          exact tailModel

end SlotVerify.FrontierExpand

#print axioms SlotVerify.FrontierExpand.expand_refines
