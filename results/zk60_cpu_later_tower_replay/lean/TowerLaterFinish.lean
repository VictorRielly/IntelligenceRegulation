import TowerLaterShape

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 205000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (MTag Fp2)
open ZK60.B6b.TowerExec (Role Trans Batch Shp generatorWeights laterWeights)
open SlotIrEval (toWord)
open SlotVerify (modelTr)
open TowerBatch (modelDraw)
open alloc.vec (Vec)

private def laterBatchModel (T : Trans) (nttLog : Nat) (point folded : List Fp2)
    (eps scalar target : Fp2) (samples : List TowerBatch.Draw) (t : ZK60.Exec.Tr) (allow : Bool) : Option Batch := do
  let weights ← generatorWeights nttLog T.src T.src.maskWords T.nxt samples
  some ⟨T.nxt.rows, T.nxt.width, laterWeights T.src weights folded point scalar eps, target, t, allow⟩

theorem finish_later_batch_refines (tags : Role → MTag) (T : Trans) (nttLog : Nat)
    (wire : later_rung.Transition) (shape : LaterShapeAgrees tags T nttLog wire)
    (point folded : Slice field.Fp2) (pointSize : point.length = wire.row_vars.val)
    (coeffSize : folded.length = T.src.width)
    (eps : field.Fp2) (draws : first_batch.Draws) (ending : Transcript) (allow : Bool)
    (positions : draws.samples.deref.val.all (TowerWeights.positionFits wire.auth.domain) = true) :
    ∃ out, later_rung.finish_later_batch wire point folded eps draws ending allow = ok (.Ok out) ∧
      out.tr = ending ∧ out.weights.length = T.nxt.rows * T.nxt.width ∧
      some (readBatch out) = laterBatchModel T nttLog (point.val.map toWord) (folded.val.map toWord)
        (toWord eps) (toWord draws.scalar) (toWord draws.target) (draws.samples.val.map modelDraw)
        (modelTr ending) allow := by
  obtain ⟨_, width, pads, _, _, nextRows, nextWidth⟩ := later_shape_fields tags T nttLog wire shape
  obtain ⟨twice, masks, times, plus, batGeometry⟩ := later_mask_geometry tags T nttLog wire shape
  obtain ⟨cells, message, sections, generated, cellsRan, messageRan, sectionsRan, appended, size, model⟩ :=
    direct_generator_sections draws.samples.deref (directGeometry wire masks) T.src T.nxt T.src.maskWords nttLog
      batGeometry positions
  have messageExact : folded.length = wire.source.width.val := coeffSize.trans width.symm
  have capacity : wire.source.width.val + wire.source.pads.val + (1 + 2 * point.length) ≤ generated.slice.length := by
    change wire.source.width.val + wire.source.pads.val + (1 + 2 * point.length) ≤ generated.length
    rw [width, pads, size, pointSize, shape.rowVars, ← Shp.maskWords]
    have lim := shape.layout
    omega
  have bits : point.length < Usize.numBits := pointSize ▸ shape.rowBits
  obtain ⟨updated, ran, updatedLength, exactWeights⟩ := update_weights_refines generated.slice folded point
    wire.source.width wire.source.pads T.src messageExact width pads draws.scalar eps bits capacity
  let out : first_bat.OutgoingBatch :=
    ⟨wire.next.rows, wire.next.width, ⟨updated⟩, draws.target, ending, allow⟩
  refine ⟨out, ?_, rfl, ?_, ?_⟩
  · simp only [directGeometry] at messageRan sectionsRan cellsRan
    simp (config := { zetaHave := true }) only
      [later_rung.finish_later_batch, lift, bind_ok, bind_tc_ok, messageRan, times, plus, sectionsRan,
        cellsRan, core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch,
        appended, Vec.deref_mut, out]
    change (show Result (core.result.Result first_bat.OutgoingBatch later_rung.Refusal) from do
      let (r, updatedSlice) ← later_rung.update_weights generated.slice folded point wire.source.width wire.source.pads
        draws.scalar eps
      let branch ← core.result.Result.Insts.CoreOpsTry.branch r
      match branch with
      | .Continue _ => ok (core.result.Result.Ok
          (⟨wire.next.rows, wire.next.width, ⟨updatedSlice⟩, draws.target, ending, allow⟩ : first_bat.OutgoingBatch))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual first_bat.OutgoingBatch
          (core.convert.FromSame later_rung.Refusal) residual) = _
    simp only [ran, bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, out]
    change Std.bind
      (ok (.Continue () : core.ops.control_flow.ControlFlow (core.result.Result Never later_rung.Refusal) Unit)) _ =
      ok (core.result.Result.Ok out : core.result.Result first_bat.OutgoingBatch later_rung.Refusal)
    rw [bind_ok]
  · exact updatedLength.trans size
  · have generatorModel : generatorWeights nttLog T.src T.src.maskWords T.nxt (draws.samples.val.map modelDraw) =
        some (generated.val.map toWord) := by simpa only [Vec.deref, Slice.from_val] using model
    simp only [laterBatchModel, generatorModel, Option.bind_eq_bind, Option.bind_some, readBatch,
      out, nextRows, nextWidth]
    simp only [Vec.val, exactWeights]

#print axioms finish_later_batch_refines

end TowerLater
