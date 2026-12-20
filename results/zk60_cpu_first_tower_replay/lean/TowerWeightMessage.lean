import TowerWeightForward
import TowerWeightScale

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

namespace TowerWeights

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp Fp2 seven seven_toGF)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (evalPt)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private cosetStepFrom_eq_map from ZK60Formal.BatKernel

private def lanePair (word : Fp2) : GF × GF := (word.c0.toGF, word.c1.toGF)

private theorem scale_output_at (real imaginary : Vec field.Fp) (width : Usize) (coset : field.Fp)
    (output : Vec field.Fp2)
    (scaled : output.val.map toWord =
      scaleWords (real.val.map toExecFp) (imaginary.val.map toExecFp) (toExecFp coset) 0 Fp.one width.val)
    (i : Nat) (h : i < width.val) (hr : i < real.length) (hi : i < imaginary.length) :
    lanePair ((output.val.map toWord).getD i Fp2.zero) =
      (laneAt real i * (toExecFp coset).toGF ^ i, laneAt imaginary i * (toExecFp coset).toGF ^ i) := by
  let rr := fun j => ((real.val.map toExecFp).getD j Fp.zero).toGF
  let ri := fun j => ((imaginary.val.map toExecFp).getD j Fp.zero).toGF
  let value := (toExecFp coset).toGF
  have lanes := scaleWords_toGF (real.val.map toExecFp) (imaginary.val.map toExecFp) (toExecFp coset)
    0 width.val Fp.one
  change _ = ZK60.Kernel.Bat.cosetStepFrom rr ri value 0 Fp.one.toGF width.val at lanes
  rw [Fp.one_toGF, ← pow_zero value, cosetStepFrom_eq_map] at lanes
  simp only [List.map_map, Function.comp_def, Nat.zero_add] at lanes
  have packed : ((output.val.map toWord).map lanePair) =
      (List.range width.val).map (fun j => (rr j * value ^ j, ri j * value ^ j)) := by
    rw [scaled]
    exact lanes
  have atR : rr i = laneAt real i := by
    simp [rr, laneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
  have atI : ri i = laneAt imaginary i := by
    simp [ri, laneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  have inOutput : i < (output.val.map toWord).length := by
    have size := congrArg List.length packed
    simp only [List.length_map, List.length_range] at size
    simp [size, h]
  have indexed := congrArg (fun (xs : List (GF × GF)) => xs.getD i (0, 0)) packed
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inOutput,
    List.getElem?_range h, Option.map_some, Option.getD_some, atR, atI, value] using indexed

/-- Both native scatter lanes flow through the published forward driver and the native coset writeback. -/
theorem native_generator_message (pairs : Slice WeightedSample) (width domain : Usize)
    (log maxLog : U32) (size : domain.val = 2 ^ log.val) (messageFits : width.val ≤ domain.val)
    (rowFits : log.val ≤ maxLog.val) (tableFits : maxLog.val ≤ 32)
    (platform : maxLog.val < System.Platform.numBits)
    (positions : pairs.val.all (positionFits domain) = true)
    (canonical : ∀ p ∈ pairs.val, (toWord p.2.1).Canon) :
    ∃ lanes real imaginary output,
      generator_message.scatter_weights pairs domain = ok (.Ok lanes) ∧
      cpu_ntt_driver.proposed_forward lanes.real.slice log maxLog = ok real ∧
      cpu_ntt_driver.proposed_forward lanes.imaginary.slice log maxLog = ok imaginary ∧
      generator_message.scale_message real.slice imaginary.slice width 7#u64 = ok (.Ok output) ∧
      output.length = width.val ∧ (∀ w ∈ output.val.map toWord, w.Canon) ∧
      ∀ i < width.val, lanePair ((output.val.map toWord).getD i Fp2.zero) =
        ((pairs.val.map fun p => (samplePair p).2.1 * (evalPt log.val p.1.val).toGF ^ i).sum,
         (pairs.val.map fun p => (samplePair p).2.2 * (evalPt log.val p.1.val).toGF ^ i).sum) := by
  obtain ⟨lanes, scattered, sizeR, sizeI, goodR, goodI, binR, binI⟩ :=
    scatter_weights_refines pairs domain positions canonical
  obtain ⟨real, transformR, afterR, resultR⟩ :=
    forward_lane_evaluates pairs.val domain lanes.real 0 log maxLog size sizeR rowFits tableFits platform
      positions goodR binR
  obtain ⟨imaginary, transformI, afterI, resultI⟩ :=
    forward_lane_evaluates pairs.val domain lanes.imaginary 1 log maxLog size sizeI rowFits tableFits platform
      positions goodI binI
  obtain ⟨output, writeback, scaled⟩ :=
    scale_message_refines real.slice imaginary.slice width 7#u64 (afterR.trans afterI.symm) (by
      change width.val ≤ real.length
      rwa [afterR])
  have outputLength : output.length = width.val := by
    have length := congrArg List.length scaled
    rw [scale_words_length] at length
    simpa [Vec.length] using length
  have outputCanon : ∀ w ∈ output.val.map toWord, w.Canon := by
    rw [scaled]
    exact scale_words_canon _ _ _ _ _ _
  refine ⟨lanes, real, imaginary, output, scattered, transformR, transformI, writeback, outputLength, outputCanon, ?_⟩
  intro i hi
  have inside : i < domain.val := lt_of_lt_of_le hi messageFits
  have coset : toExecFp (7#u64) = seven := rfl
  rw [scale_output_at real imaginary width 7#u64 output scaled i hi
      (by rwa [afterR]) (by rwa [afterI]), coset, seven_toGF]
  simp only [resultR i inside, resultI i inside, ↓reduceIte, Nat.one_ne_zero]

#print axioms native_generator_message

end TowerWeights
