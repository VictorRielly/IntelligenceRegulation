import FrontierLevelModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierLevel

open Aeneas Aeneas.Std Result slot_ir_eval
open FrontierTables FrontierLoop FrontierPositions
open FrontierRead (message)
open ZK60.Exec (HIn Dig MTag)
open D102.TranscriptBridge (toExecBytes)
open private Nodes missingSiblings sortedUnique readParentLevel from
  ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem parent_level_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tag : MTag)
    (level : Usize) (supported : level.val ≤ 30) (selected : Slice Usize)
    (nodes : alloc.vec.Vec NativeNode) (wire : Slice U8) (tree : Nodes)
    (same : NodesMatch (nodes.val.map nodeView) tree)
    (room : nodes.val.length + 2 * selected.val.length ≤ Usize.max) :
    ∃ result, frontier_expand.parent_level step hash (tag.node.map ofExecDig)
        level selected nodes wire = ok result ∧
      ResultsMatch (LevelOutput selected.val.length nodes.val.length) result
        (readParentLevel H tag level.val (selected.val.map UScalar.val, tree, toExecBytes wire.val)) := by
  obtain ⟨missing, missingRun, missingView, missingBound⟩ := missing_siblings_refines selected
  have missingModelView : missing.deref.val.map UScalar.val = missingSiblings (selected.val.map UScalar.val) := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, modelMissing] using missingView
  have missingSize : missing.deref.val.length = missing.val.length := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨read, readRun, readRelation⟩ := FrontierMissingRead.missing_nodes_refines level missing.deref
    nodes wire tree same (by rw [missingSize]; omega)
  cases read with
  | Err error =>
    change (missing.deref.val.map UScalar.val).foldlM (FrontierMissingRead.missingStep level.val)
      (tree, toExecBytes wire.val) = .error (message error) at readRelation
    refine ⟨.Err error, ?_, ?_⟩
    · simp only [frontier_expand.parent_level, missingRun, bind_ok, readRun,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · change readParentLevel H tag level.val
        (selected.val.map UScalar.val, tree, toExecBytes wire.val) = .error (message error)
      rw [readParentLevel_model, levelModel, ← missingModelView, readRelation]
      rfl
  | Ok pair =>
    rcases pair with ⟨full, rest⟩
    rcases readRelation with ⟨⟨fullTree, restBytes⟩, readModel, fullRelated, restEq, fullSize⟩
    change full.val.length = nodes.val.length + missing.deref.val.length at fullSize
    rw [missingSize] at fullSize
    obtain ⟨parents, parentsRun, parentsView, parentsBound⟩ := parents_refines selected
    have parentsModelView : parents.deref.val.map UScalar.val =
        sortedUnique ((selected.val.map UScalar.val).map (fun i => i / 2)) := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val, modelSelected] using parentsView
    have parentsSize : parents.deref.val.length = parents.val.length := by
      simp only [alloc.vec.Vec.deref, Slice.from_val]
    have children : ∀ position ∈ parents.deref.val, 2 * position.val + 1 ≤ Usize.max := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using parents_child_room selected parents parentsRun
    have parentRoom : full.val.length + parents.deref.val.length ≤ Usize.max := by
      rw [parentsSize]
      omega
    obtain ⟨built, buildRun, buildRelation⟩ := FrontierParentsRead.parent_nodes_refines step hash
      H agrees tag level supported parents.deref children full fullTree fullRelated parentRoom
    cases built with
    | Err error =>
      change (parents.deref.val.map UScalar.val).foldlM
        (FrontierParentsRead.parentStep H tag level.val) fullTree = .error (message error) at buildRelation
      refine ⟨.Err error, ?_, ?_⟩
      · simp only [frontier_expand.parent_level, missingRun, bind_ok, readRun,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, parentsRun, buildRun,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · change readParentLevel H tag level.val
          (selected.val.map UScalar.val, tree, toExecBytes wire.val) = .error (message error)
        rw [readParentLevel_model, levelModel, ← missingModelView, readModel]
        simp only [Bind.bind, Except.bind]
        rw [← parentsModelView, buildRelation]
    | Ok finalNodes =>
      rcases buildRelation with ⟨finalTree, buildModel, finalRelated, finalSize⟩
      change finalNodes.val.length = full.val.length + parents.deref.val.length at finalSize
      refine ⟨.Ok (parents, finalNodes, rest), ?_, (parents.val.map UScalar.val, finalTree, restBytes), ?_, ?_⟩
      · simp only [frontier_expand.parent_level, missingRun, bind_ok, readRun,
          core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, parentsRun, buildRun]
      · rw [readParentLevel_model, levelModel, ← missingModelView, readModel]
        simp only [Bind.bind, Except.bind]
        rw [← parentsModelView, buildModel]
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      · refine ⟨rfl, finalRelated, restEq, parentsBound, ?_⟩
        change finalNodes.val.length ≤ nodes.val.length + 2 * selected.val.length
        rw [parentsSize] at finalSize
        omega

end SlotVerify.FrontierLevel

#print axioms SlotVerify.FrontierLevel.parent_level_refines
