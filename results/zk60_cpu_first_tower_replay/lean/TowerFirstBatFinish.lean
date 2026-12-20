import TowerFirstBatSuffix
import TowerBatBind

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 630000
set_option maxRecDepth 128

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp WTerm Batch blockT3 firstBatchW draws generatorWeights)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

private theorem native_cells (wire : first_bat.BatchGeometry) (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog) :
    ∃ cells, wire.next_rows.checked_mul wire.next_width = some cells ∧ cells.val = next.rows * next.width := by
  have room : wire.next_rows.val * wire.next_width.val ≤ Usize.max := by
    simpa only [shape.rows, shape.nextWidth] using shape.room
  have spec := Usize.checked_mul_bv_spec wire.next_rows wire.next_width
  cases result : Usize.checked_mul wire.next_rows wire.next_width with
  | none => rw [result] at spec; omega
  | some c =>
    rw [result] at spec
    exact ⟨c, rfl, by simpa only [shape.rows, shape.nextWidth] using spec.2.1⟩

theorem checked_cells_refines (wire : first_bat.BatchGeometry) (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog) :
    ∃ cells, first_bat.checked_cells wire = ok (.Ok cells) ∧
      wire.next_rows.checked_mul wire.next_width = some cells := by
  have logFits : wire.code_log.val < Usize.numBits := by
    rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
    exact lt_of_le_of_lt shape.supported shape.platform
  obtain ⟨domain, shifted, domainValue⟩ := ClaimBind.weighted_span wire.code_log logFits
  have domainRun : (1#usize : Usize) <<< wire.code_log = ok wire.domain := by
    rw [shifted]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [domainValue, shape.domain, shape.code, Shp.domain]
  have bitSize : core.num.Usize.BITS.val = System.Platform.numBits := by
    rw [ClaimSource.usize_BITS_value, Usize.numBits, UScalarTy.Usize_numBits_eq]
  have maxFits : ¬ core.num.Usize.BITS ≤ wire.max_log := by
    change ¬ core.num.Usize.BITS.val ≤ wire.max_log.val
    rw [bitSize]
    exact Nat.not_le.mpr shape.platform
  have supported : ¬ wire.max_log < wire.code_log := Nat.not_lt.mpr shape.supported
  have hasTable : ¬ 32#u32 < wire.max_log := by
    change ¬ (32#u32).val < wire.max_log.val
    have actual : (32#u32).val = 32 := by scalar_tac
    rw [actual]
    exact Nat.not_lt.mpr shape.table
  have messageFits : ¬ wire.domain < wire.source_width := Nat.not_lt.mpr shape.messageFits
  obtain ⟨cells, ranCells, _⟩ := native_cells wire source next maskWords maxLog shape
  refine ⟨cells, ?_, ranCells⟩
  simp [first_bat.checked_cells, supported, hasTable, maxFits, domainRun, messageFits, ranCells]
  exact (bind_tc_ok (some cells) (fun o => core.option.Option.ok_or o first_bat.Refusal.Geometry)).trans
    (core.option.Option.ok_or_some cells first_bat.Refusal.Geometry)

/-- The extracted BAT returns the model's next weights, target and ordered transcript together. -/
theorem finish_first_batch_refines {Backend : Type} {K : Type} [Field K] [Algebra GF K]
    (step : StepHash Backend) (hash : Backend) (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (u : K) (sq : u ^ 2 = algebraMap GF K 7) (t : Transcript)
    (wire : first_bat.BatchGeometry) (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog)
    (eps target : field.Fp2) (point : Slice field.Fp2)
    (terms : Slice batch_claims.WeightedClaimTerm) (weighted : List WTerm)
    (goals : Slice first_column.Generator) (allowZero : Bool)
    (room : t.counter.val + 1 + 2 * goals.length ≤ U64.max)
    (inside : ∀ g ∈ goals.val.map TowerColumn.modelGenerator, g.1 < source.domain)
    (termShape : ∀ term ∈ terms.val, TowerTerm.inputFits source.width term)
    (weightedShape : ∀ term ∈ weighted, TowerTerm.keyFits source.width (TowerTerm.weightedWord term).1)
    (weightedCanon : ∀ term ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord term).1)
    (ports : terms.val.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue)
    (pointBits : point.length ≤ Usize.numBits) (maskCovers : 1 + 2 * point.length ≤ maskWords) :
    (do
      let r ← first_bat.finish_first_batch step hash t wire eps point target terms goals allowZero
      ok (outgoingView r)) =
    ok (firstBatchW H maxLog source maskWords next
      (blockT3 H (modelTr t) (toWord target) (goals.val.map TowerColumn.modelGenerator))
      (ascii "b6b-w2-bat-weights") (toWord eps) (toWord target) (point.val.map toWord)
      weighted (goals.val.map TowerColumn.modelGenerator) allowZero) := by
  obtain ⟨cells, checked, ranCells⟩ := checked_cells_refines wire source next maskWords maxLog shape
  obtain ⟨bound, targets, drawn, ending, bindRan, targetRan, drawsRan, rendered⟩ :=
    bind_and_draw_refines step hash H agrees t target goals allowZero room
  have labels : batLabel.to_slice = (Array.make 18#usize [
    98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 98#u8, 97#u8,
    116#u8, 45#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8]).to_slice := rfl
  have exactDraw : first_batch.draw_targets step hash bound
      (Array.make 18#usize [98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 98#u8, 97#u8,
        116#u8, 45#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8]).to_slice
      target targets.deref allowZero = ok (drawn, ending) := by rwa [← labels]

  cases drawn with
  | Err reason =>
    have refused : draws H
        (blockT3 H (modelTr t) (toWord target) (goals.val.map TowerColumn.modelGenerator))
        (ascii "b6b-w2-bat-weights") (toWord target) (goals.val.map TowerColumn.modelGenerator) allowZero =
        none := rendered.symm
    rw [firstBatchW, refused]
    simp only [first_bat.finish_first_batch, checked, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, bind_tc_ok, bindRan, targetRan, lift, exactDraw,
      Option.bind_eq_bind, Option.bind_none]
    change (do
      let r ← ok (core.result.Result.Err first_bat.Refusal.Draw)
      ok (outgoingView r)) = ok (none : Option Batch)
    exact bind_tc_ok
      (core.result.Result.Err first_bat.Refusal.Draw : core.result.Result first_bat.OutgoingBatch first_bat.Refusal)
      (fun r => ok (outgoingView r))
  | Ok drawn =>
    let samples := drawn.samples.deref
    let modelSamples := samples.val.map modelDraw
    have drawnModel : draws H
        (blockT3 H (modelTr t) (toWord target) (goals.val.map TowerColumn.modelGenerator))
        (ascii "b6b-w2-bat-weights") (toWord target) (goals.val.map TowerColumn.modelGenerator) allowZero =
        some (toWord drawn.scalar, toWord drawn.target, modelSamples, modelTr ending) := by
      simpa only [drawsView, modelSamples, samples, Vec.deref, Slice.from_val] using rendered.symm
    have good := drawn_positions_canonical H
      (blockT3 H (modelTr t) (toWord target) (goals.val.map TowerColumn.modelGenerator))
      (ascii "b6b-w2-bat-weights") (toWord target) (goals.val.map TowerColumn.modelGenerator)
      allowZero source.domain inside _ _ _ _ drawnModel
    have nativeInside : samples.val.all (TowerWeights.positionFits wire.domain) = true := by
      rw [List.all_eq_true]
      intro p present
      have known := (good (modelDraw p) (List.mem_map_of_mem present)).1
      apply decide_eq_true
      simpa only [modelDraw, shape.domain] using known
    have nativeCanon : ∀ p ∈ samples.val, (toWord p.2.1).Canon := fun p present =>
      (good (modelDraw p) (List.mem_map_of_mem present)).2
    obtain ⟨out, executed, exactSuffix⟩ := finish_after_draws_refines u sq wire source next maskWords maxLog shape
      cells ranCells eps point terms weighted drawn ending allowZero nativeInside nativeCanon termShape
      weightedShape weightedCanon ports pointBits maskCovers
    have model :
        firstBatchW H maxLog source maskWords next
          (blockT3 H (modelTr t) (toWord target) (goals.val.map TowerColumn.modelGenerator))
          (ascii "b6b-w2-bat-weights") (toWord eps) (toWord target) (point.val.map toWord)
          weighted (goals.val.map TowerColumn.modelGenerator) allowZero =
        weightSuffix source next maskWords maxLog (drawn.samples.val.map modelDraw) (point.val.map toWord)
          weighted (toWord drawn.scalar) (toWord eps) (toWord drawn.target) (modelTr ending) allowZero := by
      rw [firstBatchW, drawnModel]
      simp only [Option.bind_eq_bind, Option.bind_some]
      unfold weightSuffix
      have samplePorts : modelSamples = drawn.samples.val.map modelDraw := by
        simp only [modelSamples, samples, Vec.deref, Slice.from_val]
      rw [samplePorts]
      cases generatorWeights maxLog source maskWords next (drawn.samples.val.map modelDraw) <;> rfl
    rw [model, ← exactSuffix]
    simp only [first_bat.finish_first_batch, checked, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, bind_tc_ok, bindRan, targetRan, lift, exactDraw]
    change (do
      let r ← first_bat.finish_after_draws wire cells eps point terms drawn ending allowZero
      ok (outgoingView r)) = _
    simp only [executed, bind_ok, bind_tc_ok]

#print axioms finish_first_batch_refines

end TowerBatch
