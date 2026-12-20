import TowerFirstBatExec
import TowerFirstBatPort

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 128

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp WTerm Batch generatorWeights eqW addTerms addPrefix maskTargetAdd)
open SlotVerify (modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

/-- The post-draw Rust stage produces exactly the model's outgoing batch. -/
theorem finish_after_draws_refines {K : Type} [Field K] [Algebra GF K] (u : K)
    (sq : u ^ 2 = algebraMap GF K 7)
    (wire : first_bat.BatchGeometry) (source next : Shp) (maskWords maxLog : Nat)
    (shape : BatGeometryAgrees wire source next maskWords maxLog)
    (cells : Usize) (correctCells : wire.next_rows.checked_mul wire.next_width = some cells)
    (eps : field.Fp2) (point : Slice field.Fp2) (terms : Slice batch_claims.WeightedClaimTerm)
    (weighted : List WTerm) (drawn : first_batch.Draws) (ending : Transcript) (allow : Bool)
    (positions : drawn.samples.deref.val.all (TowerWeights.positionFits wire.domain) = true)
    (canonical : ∀ p ∈ drawn.samples.deref.val, (toWord p.2.1).Canon)
    (termShape : ∀ term ∈ terms.val, TowerTerm.inputFits source.width term)
    (weightedShape : ∀ term ∈ weighted, TowerTerm.keyFits source.width (TowerTerm.weightedWord term).1)
    (weightedCanon : ∀ term ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord term).1)
    (ports : terms.val.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue)
    (pointBits : point.length ≤ Usize.numBits) (maskCovers : 1 + 2 * point.length ≤ maskWords) :
    ∃ out, first_bat.finish_after_draws wire cells eps point terms drawn ending allow = ok (.Ok out) ∧
      outgoingView (.Ok out) =
        weightSuffix source next maskWords maxLog (drawn.samples.val.map modelDraw) (point.val.map toWord)
          weighted (toWord drawn.scalar) (toWord eps) (toWord drawn.target) (modelTr ending) allow := by
  obtain ⟨reserved, message, sections, weights, reservedRan, ranMessage, ranSections, ranWeights, size, generated⟩ :=
    native_generator_sections drawn.samples.deref wire source next maskWords maxLog shape positions canonical
  have sameCells : reserved = cells := Option.some.inj (reservedRan.symm.trans correctCells)
  subst reserved
  have fits : wire.source_width.val + wire.source_pad.val + (1 + 2 * point.length) ≤ weights.slice.length := by
    change wire.source_width.val + wire.source_pad.val + (1 + 2 * point.length) ≤ weights.length
    rw [shape.width, shape.pad, size]
    have fits := shape.layout
    omega
  obtain ⟨out, targetsRan, _, updated⟩ :=
    TowerTerm.apply_first_targets_refines weights.slice point wire.source_width wire.source_pad terms
      drawn.scalar eps fits pointBits (by simpa only [shape.width] using termShape)
  refine ⟨⟨wire.next_rows, wire.next_width, ⟨out⟩, drawn.target, ending, allow⟩, ?_, ?_⟩
  · exact suffix_exec wire cells eps point terms drawn ending allow message sections weights out
      ranMessage ranSections ranWeights targetsRan
  let p := point.val.map toWord
  let amounts := scaledTerms p ((toWord drawn.scalar).mul (toWord eps)) weighted
  have port : terms.val.map (TowerTerm.preparedModel p ((toWord drawn.scalar).mul (toWord eps))) =
      amounts.map TowerTerm.weightedWord := sources_agree _ _ _ _ ports
  have wtRoom : source.width + source.pads + (1 + 2 * p.length) ≤ (weights.val.map toWord).length := by
    have wLen : weights.slice.length = (weights.val.map toWord).length := by simp only [List.length_map, Vec.val]
    rw [← wLen]
    simpa only [p, List.length_map, shape.width, shape.pad] using fits
  obtain ⟨amountLayout, amountPoints, amountCanon⟩ := scaled_terms_facts p
    ((toWord drawn.scalar).mul (toWord eps)) weighted source.width weightedShape weightedCanon
  have exactWeights := TowerTerm.first_target_weights_model u sq (weights.val.map toWord)
    source.width source.pads p (toWord drawn.scalar) (toWord eps) terms.val amounts port wtRoom
    amountLayout amountPoints amountCanon (generator_weights_canonical maxLog maskWords source next _ _ generated)
  have outputWeights : out.val.map toWord =
      let data := addTerms ((weights.val.map toWord).take source.width) amounts ++
        (weights.val.map toWord).drop source.width
      data.take (source.width + source.pads) ++ addPrefix (data.drop (source.width + source.pads))
        (maskTargetAdd p (toWord drawn.scalar)) := by
    rw [updated, shape.width, shape.pad]
    exact exactWeights
  have modelWeights : generatorWeights maxLog source maskWords next (drawn.samples.val.map modelDraw) =
      some (weights.val.map toWord) := by simpa only [Vec.deref, Slice.from_val] using generated
  simp only [outgoingView, weightSuffix, modelWeights, Option.map_some, shape.rows, shape.nextWidth]
  change some (⟨next.rows, next.width, out.val.map toWord, toWord drawn.target, modelTr ending, allow⟩ : Batch) = _
  rw [outputWeights]

#print axioms finish_after_draws_refines

end TowerBatch
