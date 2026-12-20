import TowerBatWeights
import TowerLaterMessage

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (Shp evalPt generatorWeights)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open TowerBatch (Draw NativeDraw modelDraw ModelSections modelSections addSectionSample zeroSections
  BatGeometryAgrees direct_sections_refines append_sections_refines generator_weights_split)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (accW powSeq_length vadd_length)
open private TowerBatch.section_lengths from TowerBatWeights

private theorem message_model_eq (samples : List Draw) (source : Shp) :
    samples.foldl (addMessageSample source.codeLog) (List.replicate source.width Fp2.zero) =
      TowerWeights.modelMessage source samples := by
  have fold (ps : List Draw) (initial : List Fp2) (length : initial.length = source.width) :
      ps.foldl (addMessageSample source.codeLog) initial =
        accW source.width (fun p => (evalPt source.codeLog p.1, p.2.1)) ps initial := by
    induction ps generalizing initial with
    | nil => rfl
    | cons p tail ih =>
      have preserves : (addMessageSample source.codeLog initial p).length = source.width := by
        simp only [addMessageSample, vadd_length, powSeq_length, Nat.min_self, length]
      have equivalent : addMessageSample source.codeLog initial p =
          ZK60.B6b.TowerExec.vadd initial (ZK60.B6b.TowerExec.powSeq p.2.1
            (evalPt source.codeLog p.1) source.width) := by
        simp only [addMessageSample, length]
      simp only [List.foldl_cons, accW]
      rw [← equivalent]
      exact ih _ preserves
  exact fold _ _ List.length_replicate

theorem direct_generator_sections (samples : Slice NativeDraw) (wire : first_bat.BatchGeometry)
    (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog)
    (positions : samples.val.all (TowerWeights.positionFits wire.domain) = true) :
    ∃ cells message sections weights,
      wire.next_rows.checked_mul wire.next_width = some cells ∧
      later_rung.direct_message samples wire.source_width wire.code_log = ok message ∧
      first_batch.direct_sections samples wire.source_width wire.source_pad wire.mask_words
        wire.code_log wire.max_log = ok (.Ok sections) ∧
      first_batch.append_sections message sections cells = ok (.Ok weights) ∧
      weights.length = next.rows * next.width ∧
      generatorWeights maxLog source maskWords next (samples.val.map modelDraw) = some (weights.val.map toWord) := by
  have phys : wire.next_rows.val * wire.next_width.val ≤ Usize.max := by
    simpa only [shape.rows, shape.nextWidth] using shape.room
  have check := Usize.checked_mul_bv_spec wire.next_rows wire.next_width
  have counted : ∃ c, Usize.checked_mul wire.next_rows wire.next_width = some c ∧
      c.val = next.rows * next.width := by
    cases run : Usize.checked_mul wire.next_rows wire.next_width with
    | none => rw [run] at check; omega
    | some c =>
      rw [run] at check
      exact ⟨c, rfl, by simpa only [shape.rows, shape.nextWidth] using check.2.1⟩
  obtain ⟨cells, ranCells, cellVal⟩ := counted
  obtain ⟨message, ranMessage, messageCount, drawnMessage⟩ :=
    direct_message_refines samples wire.source_width wire.code_log (le_trans shape.supported shape.table)
  let model := samples.val.map modelDraw
  have msgView : message.val.map toWord = TowerWeights.modelMessage source model := by
    rw [drawnMessage, shape.width, shape.code]
    exact message_model_eq model source
  have msgSize : message.length = source.width := messageCount.trans shape.width
  obtain ⟨sections, ranSections, sectionsView⟩ := direct_sections_refines samples wire.source_width wire.source_pad
    wire.mask_words wire.code_log wire.max_log shape.supported (le_trans shape.supported shape.table)
  have caps : source.codeLog ≤ maxLog := by simpa only [shape.code, shape.cap] using shape.supported
  have ranges : model.all (fun p => decide (p.1 < source.domain)) = true := by
    rw [List.all_eq_true] at positions ⊢
    intro chosen found
    obtain ⟨raw, there, rfl⟩ := List.mem_map.mp found
    have inside : raw.1.val < wire.domain.val := of_decide_eq_true (positions raw there)
    apply decide_eq_true
    exact shape.domain ▸ inside
  let pureSections := model.foldl (addSectionSample source.codeLog source.width) (zeroSections source.pads maskWords)
  have sectionsEq : modelSections sections = pureSections := by
    simpa only [pureSections, model, shape.code, shape.width, shape.pad, shape.mask] using sectionsView
  have totalLayout :
      sections.source_pad.length = source.pads ∧
      sections.mask_words.length = maskWords ∧ sections.mask_pad.length = source.pads := by
    have shapeEq := TowerBatch.section_lengths model source.codeLog source.width source.pads maskWords
      (zeroSections source.pads maskWords) List.length_replicate List.length_replicate List.length_replicate
    change pureSections.sourcePad.length = source.pads ∧ pureSections.maskWords.length = maskWords ∧
      pureSections.maskPad.length = source.pads at shapeEq
    rw [← sectionsEq] at shapeEq
    simpa only [modelSections, List.length_map, Vec.length] using shapeEq
  have checkedLayout : message.length + sections.source_pad.length + sections.mask_words.length +
      sections.mask_pad.length ≤ cells.val := by
    rw [msgSize, totalLayout.1, totalLayout.2.1, totalLayout.2.2, cellVal]
    exact shape.layout
  obtain ⟨weights, ranWeights, weightsSize, mapped⟩ :=
    append_sections_refines message sections cells checkedLayout
  refine ⟨cells, message, sections, weights, ranCells, ranMessage, ranSections, ranWeights,
    weightsSize.trans cellVal, ?_⟩
  have modelWeights := generator_weights_split source next maxLog maskWords model caps shape.layout ranges
  change generatorWeights maxLog source maskWords next model = _ at modelWeights ⊢
  have sourcePadView : sections.source_pad.val.map toWord = pureSections.sourcePad :=
    congrArg ModelSections.sourcePad sectionsEq
  have maskView : sections.mask_words.val.map toWord = pureSections.maskWords :=
    congrArg ModelSections.maskWords sectionsEq
  have maskPadView : sections.mask_pad.val.map toWord = pureSections.maskPad :=
    congrArg ModelSections.maskPad sectionsEq
  rw [modelWeights, mapped, msgView, sourcePadView, maskView, maskPadView,
    cellVal, msgSize, totalLayout.1, totalLayout.2.1, totalLayout.2.2]

#print axioms direct_generator_sections

end TowerLater
