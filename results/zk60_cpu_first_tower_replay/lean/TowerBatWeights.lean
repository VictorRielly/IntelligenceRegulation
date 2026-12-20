import TowerBatDriver
import TowerBatchAssemble

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (Shp generatorWeights)
open SlotIrEval (toWord spec_success)
open alloc.vec (Vec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (powSeq_length vadd_length)

private theorem section_lengths (samples : List Draw) (log width pads masks : Nat)
    (first : ModelSections) (a : first.sourcePad.length = pads) (b : first.maskWords.length = masks)
    (c : first.maskPad.length = pads) :
    let out := samples.foldl (addSectionSample log width) first
    out.sourcePad.length = pads ∧ out.maskWords.length = masks ∧ out.maskPad.length = pads := by
  induction samples generalizing first with
  | nil => exact ⟨a, b, c⟩
  | cons sample tail ih =>
    refine ih _ ?_ ?_ ?_ <;>
      simp only [addSectionSample, vadd_length, powSeq_length, a, b, c, Nat.min_self]


structure BatGeometryAgrees (wire : first_bat.BatchGeometry) (source next : Shp)
    (maskWords maxLog : Nat) : Prop where
  domain : wire.domain.val = source.domain
  code : wire.code_log.val = source.codeLog
  cap : wire.max_log.val = maxLog
  width : wire.source_width.val = source.width
  pad : wire.source_pad.val = source.pads
  mask : wire.mask_words.val = maskWords
  rows : wire.next_rows.val = next.rows
  nextWidth : wire.next_width.val = next.width
  supported : wire.code_log.val ≤ wire.max_log.val
  table : wire.max_log.val ≤ 32
  platform : wire.max_log.val < System.Platform.numBits
  messageFits : wire.source_width.val ≤ wire.domain.val
  layout : source.width + source.pads + maskWords + source.pads ≤ next.rows * next.width
  room : next.rows * next.width ≤ Usize.max

theorem native_generator_sections (samples : Slice NativeDraw) (wire : first_bat.BatchGeometry)
    (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog)
    (positions : samples.val.all (TowerWeights.positionFits wire.domain) = true)
    (canonical : ∀ p ∈ samples.val, (toWord p.2.1).Canon) :
    ∃ cells message sections weights,
      wire.next_rows.checked_mul wire.next_width = some cells ∧
      first_bat.forward_message samples wire = ok (.Ok message) ∧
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
  have size : wire.domain.val = 2 ^ wire.code_log.val := by
    rw [shape.domain, shape.code, Shp.domain]
  obtain ⟨message, ranMessage, msgView⟩ :=
    TowerWeights.forward_message_refines samples source wire shape.width shape.code size shape.messageFits
      shape.supported shape.table shape.platform positions canonical
  let model := samples.val.map modelDraw
  have sampleView : samples.val.map TowerWeights.modelSample = model := rfl
  rw [sampleView] at msgView
  have msgSize : message.length = source.width := by
    simpa only [List.length_map, Vec.length, (TowerWeights.model_message_shape source model).1] using congrArg List.length msgView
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
    have shapeEq := section_lengths model source.codeLog source.width source.pads maskWords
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

#print axioms native_generator_sections

end TowerBatch
