import TowerWeightMessage
import TowerWeightModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace TowerWeights

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (Shp generatorWeights)
open SlotIrEval (toWord)

def modelSample (p : WeightedSample) : Nat × Fp2 × Fp2 :=
  (p.1.val, toWord p.2.1, toWord p.2.2)

/-- The native transform-backed message equals the prefix computed by the model's direct generator. -/
theorem native_message_prefix (pairs : Slice WeightedSample) (s : Shp) (width domain : Usize)
    (log maxLog : U32)
    (widthEq : width.val = s.width) (logEq : log.val = s.codeLog)
    (size : domain.val = 2 ^ log.val) (messageFits : width.val ≤ domain.val)
    (rowFits : log.val ≤ maxLog.val) (tableFits : maxLog.val ≤ 32)
    (platform : maxLog.val < System.Platform.numBits)
    (positions : pairs.val.all (positionFits domain) = true)
    (canonical : ∀ p ∈ pairs.val, (toWord p.2.1).Canon) :
    ∃ lanes real imaginary output,
      generator_message.scatter_weights pairs domain = ok (.Ok lanes) ∧
      cpu_ntt_driver.proposed_forward lanes.real.slice log maxLog = ok real ∧
      cpu_ntt_driver.proposed_forward lanes.imaginary.slice log maxLog = ok imaginary ∧
      generator_message.scale_message real.slice imaginary.slice width 7#u64 = ok (.Ok output) ∧
      output.val.map toWord = modelMessage s (pairs.val.map modelSample) := by
  obtain ⟨lanes, real, imaginary, output, scatter, realRun, imaginaryRun, scale, length, canon, values⟩ :=
    native_generator_message pairs width domain log maxLog size messageFits rowFits tableFits platform positions canonical
  refine ⟨lanes, real, imaginary, output, scatter, realRun, imaginaryRun, scale, ?_⟩
  have ⟨modelSize, modelCanon⟩ := model_message_shape s (pairs.val.map modelSample)
  have samplesCanon : ∀ p ∈ pairs.val.map modelSample, p.2.1.Canon := by
    intro p member
    obtain ⟨raw, found, rfl⟩ := List.mem_map.mp member
    exact canonical raw found
  have outSize : (output.val.map toWord).length = width.val := by simpa [alloc.vec.Vec.length] using length
  apply List.ext_getElem
  · rw [outSize, widthEq, modelSize]
  · intro i hi ho
    have atWidth : i < width.val := by simpa only [outSize] using hi
    have atModel : i < s.width := by rwa [← widthEq]
    have xCanon := canon _ (List.getElem_mem hi)
    have yCanon := modelCanon _ (List.getElem_mem ho)
    have pairsEq := values i atWidth
    have modelReal := model_message_lane s (pairs.val.map modelSample) false i atModel samplesCanon
    have modelImag := model_message_lane s (pairs.val.map modelSample) true i atModel samplesCanon
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at pairsEq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some,
      List.map_map, Function.comp_def, modelSample, lane, Bool.false_eq_true, ↓reduceIte, ← logEq] at modelReal modelImag
    have realEq : ((output.val.map toWord)[i]).c0 = (modelMessage s (pairs.val.map modelSample))[i].c0 :=
      Fp.toGF_injective xCanon.1 yCanon.1 ((congrArg Prod.fst pairsEq).trans modelReal.symm)
    have imagEq : ((output.val.map toWord)[i]).c1 = (modelMessage s (pairs.val.map modelSample))[i].c1 :=
      Fp.toGF_injective xCanon.2 yCanon.2 ((congrArg Prod.snd pairsEq).trans modelImag.symm)
    exact congrArg₂ Fp2.mk realEq imagEq

#print axioms native_message_prefix

end TowerWeights
