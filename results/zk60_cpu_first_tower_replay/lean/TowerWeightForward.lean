import TowerWeightScatter
import ScatterSum
import CpuNttDriverBridge
import ZK60Formal.Lib.SegmentRun.JHonest.TowerNtt

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerWeights

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp Fp2 rootGF seven seven_toGF)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (evalPt)
open ZK60.Lib.SegmentRun.JHonest.TowerNtt (evalPt_toGF)
open D102.FieldBridge (toExecFp)
open alloc.vec (Vec)
open scoped BigOperators

private def boundedSamples (pairs : List WeightedSample) (domain : Usize)
    (fits : pairs.all (positionFits domain) = true) :
    List (Fin domain.val × (GF × GF)) :=
  pairs.attach.map fun p =>
    (⟨p.val.1.val, of_decide_eq_true (by
      simpa only [positionFits] using List.all_eq_true.mp fits p.val p.property)⟩, (samplePair p.val).2)

private theorem bounded_samples_place (pairs : List WeightedSample) (domain : Usize)
    (fits : pairs.all (positionFits domain) = true) :
    (boundedSamples pairs domain fits).map (fun p => (p.1.val, p.2)) = pairs.map samplePair := by
  rw [boundedSamples, List.map_map]
  change (pairs.attach.map fun p => samplePair p.val) = _
  exact List.attach_map_val

private theorem dense_lane_read (v : Vec field.Fp) (i : Nat) (range : i < v.length) :
    ((v.val.map toExecFp)[i]!).toGF = laneAt v i := by
  simp [laneAt, getElem!_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem range]

/-- One checked forward transform over the native ordered scatter gives the source-column sum after coset scaling. -/
theorem forward_lane_evaluates (pairs : List WeightedSample) (domain : Usize) (v : Vec field.Fp)
    (lane : Nat) (log maxLog : U32) (size : domain.val = 2 ^ log.val) (actual : v.length = domain.val)
    (rowFits : log.val ≤ maxLog.val) (tableFits : maxLog.val ≤ 32)
    (platform : maxLog.val < System.Platform.numBits)
    (positions : pairs.all (positionFits domain) = true) (canonical : laneCanon v)
    (scattered : laneAt v = ZK60.Kernel.Bat.laneAccum (pairs.map samplePair) lane) :
    ∃ out, cpu_ntt_driver.proposed_forward v.slice log maxLog = ok out ∧
      out.length = domain.val ∧ ∀ i < domain.val,
      laneAt out i * (7 : GF) ^ i =
        (pairs.map fun p => (if lane = 0 then (samplePair p).2.1 else (samplePair p).2.2) *
          (evalPt log.val p.1.val).toGF ^ i).sum := by
  have width : v.slice.length = 2 ^ log.val := actual.trans size
  have safe : ∀ w ∈ v.slice.val.map toExecFp, w.Canon := by
    intro w member
    obtain ⟨word, inside, rfl⟩ := List.mem_map.mp member
    exact canonical word inside
  obtain ⟨out, ran, outSize, evaluation⟩ :=
    CpuNttDriver.proposed_forward_evaluates v.slice log maxLog width rowFits tableFits platform safe
  refine ⟨out, ran, outSize.trans size.symm, ?_⟩
  intro i hi
  have iInDomain : i < 2 ^ log.val := by rwa [← size]
  have laneRun := evaluation i iInDomain
  have outInside : i < out.length := by simpa only [outSize] using iInDomain
  have exactOut : (CpuNttDriver.modelGroup out)[i]!.toGF = laneAt out i := dense_lane_read out i outInside
  rw [exactOut] at laneRun
  let entries := boundedSamples pairs domain positions
  let dense (k : Nat) := ((v.val.map toExecFp)[k]!).toGF
  have inside (k : Fin domain.val) : dense k.val =
      ZK60.Kernel.Bat.laneAccum (entries.map fun p => (p.1.val, p.2)) lane k.val := by
    simp only [entries, bounded_samples_place]
    rw [show dense k.val = laneAt v k.val from dense_lane_read v k.val (by rw [actual]; exact k.isLt),
      scattered]
  have scale := scattered_evaluation entries lane dense inside (7 : GF) (rootGF log.val) i
  have rowSum :
      (entries.map fun p => (if lane = 0 then p.2.1 else p.2.2) * (7 * rootGF log.val ^ p.1.val) ^ i).sum =
      (pairs.map fun p => (if lane = 0 then (samplePair p).2.1 else (samplePair p).2.2) *
        (evalPt log.val p.1.val).toGF ^ i).sum := by
    let term (p : WeightedSample) :=
      (if lane = 0 then (samplePair p).2.1 else (samplePair p).2.2) * (evalPt log.val p.1.val).toGF ^ i
    change _ = (pairs.map term).sum
    rw [← List.attach_map_val (l := pairs) (f := term)]
    apply congrArg List.sum
    unfold entries boundedSamples
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    have located : p.val.1.val < 2 ^ log.val := by
      rw [← size]
      exact of_decide_eq_true (by simpa only [positionFits] using List.all_eq_true.mp positions p.val p.property)
    simp only [Function.comp_apply, term, evalPt_toGF (le_trans rowFits tableFits) p.val.1.val located]
  rw [laneRun]
  change (∑ j ∈ Finset.range (2 ^ log.val), dense j * (rootGF log.val ^ i) ^ j) * 7 ^ i = _
  rw [← size, scale, rowSum]

#print axioms forward_lane_evaluates

end TowerWeights
