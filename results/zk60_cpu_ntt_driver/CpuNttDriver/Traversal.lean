import CpuNttDriver.Helpers

set_option maxHeartbeats 90000
set_option Elab.async false

namespace CpuNttDriver

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_driver
open D102.FieldBridge (toExecFp)
open CpuNttScatter (reverseIndex reverseIndex_lt)

/-- Read one decoded group using the list order in the Rust buffer. -/
def groupView (groups : List (alloc.vec.Vec Fp)) (b : Nat) : List ZK60.Exec.Fp :=
  (groups.map modelGroup)[b]!

private theorem mapped_read {α β : Type} [Inhabited β] (xs : List α) (f : α → β)
    (i : Nat) (bound : i < xs.length) (x : α) (found : x = xs[i]) :
    (xs.map f)[i]! = f x := by
  rw [found]
  simp [List.getElem?_eq_getElem bound]

theorem view_of_map {groups : List (alloc.vec.Vec Fp)} {count : Nat} {model : Nat → List ZK60.Exec.Fp}
    (view : groups.map modelGroup = (List.range count).map model) :
    groups.length = count ∧ ∀ b < count, groupView groups b = model b := by
  refine ⟨by simpa using congrArg List.length view, ?_⟩
  intro b hb
  unfold groupView
  rw [view]
  simp [getElem!_def, List.getElem?_map, List.getElem?_range hb]

private def initialModel (source : Slice Fp) (log : Std.U32) (i : Nat) : List ZK60.Exec.Fp :=
  [(source.val.map toExecFp)[reverseIndex log.val i]!]

private theorem initial_loop (source : Slice Fp) (log : Std.U32)
    (sourceSize : source.length = 2 ^ log.val) (platform : log.val ≤ System.Platform.numBits)
    (remaining : Nat) :
    ∀ (groups : alloc.vec.Vec (alloc.vec.Vec Fp)) (j : Std.Usize),
      j.val + remaining = source.length → groups.length = j.val →
      ∃ result, initial_groups_loop source log source.len groups j = ok result ∧
        result.val.map modelGroup = groups.val.map modelGroup ++
          (List.range' j.val remaining).map (initialModel source log) := by
  induction remaining with
  | zero =>
    intro groups j count _
    have atEnd : ¬ j < Slice.len source := by change ¬ j.val < source.length; omega
    refine ⟨groups, ?_, by simp⟩
    unfold initial_groups_loop
    rw [loop]
    simp [initial_groups_loop.body, atEnd]
  | succ remaining ih =>
    intro groups j count length
    have hasNext : j < Slice.len source := by change j.val < source.length; omega
    obtain ⟨index, runIndex, indexVal⟩ := CpuNttScatter.proposed_bit_reversed_slot_refines j log platform
    have indexBound : index.val < source.length := by
      rw [indexVal, sourceSize]
      exact reverseIndex_lt _ _
    obtain ⟨value, runRead, valueFound⟩ := spec_success
      (Slice.index_usize_spec source index indexBound)
    let empty := alloc.vec.Vec.with_capacity Fp 1#usize
    obtain ⟨leaf, runLeaf, leafVal⟩ := spec_success
      (alloc.vec.Vec.push_spec empty value (by
        have positive : 0 < Usize.max := by scalar_tac
        simpa [empty, alloc.vec.Vec.with_capacity] using positive))
    have limit : source.length ≤ Usize.max := source.length_ineq
    obtain ⟨next, runPush, nextVal⟩ := spec_success
      (alloc.vec.Vec.push_spec groups leaf (by change groups.length < Usize.max; omega))
    have stepBound : j.val + (1#usize).val ≤ Usize.max := by
      change j.val + 1 ≤ Usize.max
      omega
    obtain ⟨jNext, runNext, jNextVal⟩ := spec_success (Usize.add_spec stepBound)
    change jNext.val = j.val + 1 at jNextVal
    obtain ⟨result, runRest, resultVal⟩ := ih next jNext (by omega)
      (by simp [nextVal, length, jNextVal])
    have runBody : initial_groups_loop.body source log source.len groups j =
        ok (cont (next, jNext)) := by
      simp only [initial_groups_loop.body, hasNext, ↓reduceIte, slot_eq, runIndex, bind_ok, runRead]
      change (do
        let group ← empty.push value
        let groups ← groups.push group
        let j ← j + 1#usize
        ok (cont (groups, j))) = _
      simp [runLeaf, runPush, runNext]
    refine ⟨result, ?_, ?_⟩
    · unfold initial_groups_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · have read := mapped_read source.val toExecFp index.val indexBound value valueFound
      have leafModel : modelGroup leaf = initialModel source log j.val := by
        unfold initialModel
        rw [← indexVal, read]
        simp [modelGroup, leafVal, empty, alloc.vec.Vec.with_capacity]
      simpa [nextVal, jNextVal, List.range'_succ, leafModel] using resultVal

theorem initial_groups_run (source : Slice Fp) (log : Std.U32)
    (sourceSize : source.length = 2 ^ log.val) (platform : log.val ≤ System.Platform.numBits) :
    ∃ groups, initial_groups source log = ok groups ∧
      groups.length = 2 ^ log.val ∧
      ∀ b < 2 ^ log.val,
        groupView groups.val b = [(CpuNttAllStages.scatterDense (source.val.map toExecFp) log.val)[b]!] := by
  let empty := alloc.vec.Vec.with_capacity (alloc.vec.Vec Fp) (Slice.len source)
  obtain ⟨groups, run, agrees⟩ := initial_loop source log sourceSize platform source.length
    empty 0#usize (by simp) (by rfl)
  refine ⟨groups, run, ?_⟩
  have view : groups.val.map modelGroup =
      (List.range (2 ^ log.val)).map (initialModel source log) := by
    simpa [empty, alloc.vec.Vec.with_capacity, List.range_eq_range', sourceSize] using agrees
  obtain ⟨size, read⟩ := view_of_map view
  refine ⟨size, fun b hb => ?_⟩
  rw [read b hb]
  simp [initialModel, CpuNttAllStages.scatterDense, getElem!_def, List.getElem?_map,
    List.getElem?_range hb]

private theorem merge_loop (groups : Slice (alloc.vec.Vec Fp)) (tw : Slice Fp) (stride count : Std.Usize)
    (countFits : 2 * count.val ≤ groups.length) (positive : 0 < stride.val)
    (half : Nat) (sameSize : ∀ p < groups.length, (groupView groups.val p).length = half)
    (tableFits : half * stride.val ≤ tw.length) (room : 2 * half ≤ Usize.max)
    (remaining : Nat) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec Fp)) (j : Std.Usize),
      j.val + remaining = count.val → out.length = j.val →
      ∃ result, merge_groups_loop groups tw stride count out j = ok result ∧
        result.val.map modelGroup = out.val.map modelGroup ++
          (List.range' j.val remaining).map
            (CpuNttStageStep.nextGroups (groupView groups.val) (tw.val.map toExecFp) stride.val) := by
  induction remaining with
  | zero =>
    intro out j countEq _
    have atEnd : ¬ j < count := by change ¬ j.val < count.val; omega
    refine ⟨out, ?_, by simp⟩
    unfold merge_groups_loop
    rw [loop]
    simp [merge_groups_loop.body, atEnd]
  | succ remaining ih =>
    intro out j countEq outLength
    have hasNext : j < count := by change j.val < count.val; omega
    have limit : groups.length ≤ Usize.max := groups.length_ineq
    have leftFit : (2#usize).val * j.val ≤ Usize.max := by change 2 * j.val ≤ Usize.max; omega
    obtain ⟨left, runLeft, leftVal⟩ := spec_success (Usize.mul_spec leftFit)
    change left.val = 2 * j.val at leftVal
    have leftBound : left.val < groups.length := by omega
    obtain ⟨lo, runLo, loFound⟩ := spec_success (Slice.index_usize_spec groups left leftBound)
    have rightFit : left.val + (1#usize).val ≤ Usize.max := by
      change left.val + 1 ≤ Usize.max
      omega
    obtain ⟨right, runRight, rightVal⟩ := spec_success (Usize.add_spec rightFit)
    change right.val = left.val + 1 at rightVal
    have rightBound : right.val < groups.length := by omega
    obtain ⟨hi, runHi, hiFound⟩ := spec_success (Slice.index_usize_spec groups right rightBound)
    have leftModel : groupView groups.val left.val = modelGroup lo :=
      mapped_read groups.val modelGroup left.val leftBound lo loFound
    have rightModel : groupView groups.val right.val = modelGroup hi :=
      mapped_read groups.val modelGroup right.val rightBound hi hiFound
    have loSize : lo.length = half := by simpa [leftModel, modelGroup] using sameSize left.val leftBound
    have hiSize : hi.length = half := by simpa [rightModel, modelGroup] using sameSize right.val rightBound
    have addresses : ∀ i < min lo.deref.length hi.deref.length, i * stride.val < tw.length := by
      intro i inPair
      rw [deref_length, deref_length, loSize, hiSize, min_self] at inPair
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right inPair positive) tableFits
    obtain ⟨low, high, runPass, passVal⟩ := width_run lo.deref hi.deref tw stride positive addresses
    rw [deref_val, deref_val] at passVal
    change (modelGroup low, modelGroup high) =
      CpuNttWidthPass.passSpec (modelGroup lo) (modelGroup hi) (tw.val.map toExecFp) stride.val 0 at passVal
    have lowSize : low.length = half := by
      have lengths := congrArg (fun pair : List ZK60.Exec.Fp × List ZK60.Exec.Fp => pair.1.length) passVal
      simpa [modelGroup, CpuNttWidthPass.passSpec, loSize, hiSize] using lengths
    have highSize : high.length = half := by
      have lengths := congrArg (fun pair : List ZK60.Exec.Fp × List ZK60.Exec.Fp => pair.2.length) passVal
      simpa [modelGroup, CpuNttWidthPass.passSpec, loSize, hiSize] using lengths
    obtain ⟨joined, runJoin, joinVal⟩ := extend_halves low high (by omega)
    obtain ⟨next, runPush, nextVal⟩ := spec_success
      (alloc.vec.Vec.push_spec out joined (by change out.length < Usize.max; omega))
    have nextBound : j.val + (1#usize).val ≤ Usize.max := by change j.val + 1 ≤ Usize.max; omega
    obtain ⟨jNext, runNext, jNextVal⟩ := spec_success (Usize.add_spec nextBound)
    change jNext.val = j.val + 1 at jNextVal
    obtain ⟨result, runRest, resultVal⟩ := ih next jNext (by omega)
      (by simp [nextVal, outLength, jNextVal])
    have runBody : merge_groups_loop.body groups tw stride count out j =
        ok (cont (next, jNext)) := by
      simp [merge_groups_loop.body, hasNext, runLeft, runLo, runRight, runHi, runPass,
        runJoin, runPush, runNext]
    refine ⟨result, ?_, ?_⟩
    · unfold merge_groups_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · have joinModel : modelGroup joined =
          CpuNttStageStep.nextGroups (groupView groups.val) (tw.val.map toExecFp) stride.val j.val := by
        rw [joinVal]
        unfold CpuNttStageStep.nextGroups
        rw [← leftVal, ← rightVal, leftModel, rightModel]
        exact congrArg (fun pair : List ZK60.Exec.Fp × List ZK60.Exec.Fp => pair.1 ++ pair.2) passVal
      simpa [nextVal, jNextVal, List.range'_succ, joinModel] using resultVal

theorem merge_groups_run (groups : Slice (alloc.vec.Vec Fp)) (tw : Slice Fp) (stride : Std.Usize)
    (positive : 0 < stride.val) (half : Nat)
    (sameSize : ∀ p < groups.length, (groupView groups.val p).length = half)
    (tableFits : half * stride.val ≤ tw.length) (room : 2 * half ≤ Usize.max) :
    ∃ result, merge_groups groups tw stride = ok result ∧
      result.length = groups.length / 2 ∧
      ∀ b < groups.length / 2,
        groupView result.val b =
          CpuNttStageStep.nextGroups (groupView groups.val) (tw.val.map toExecFp) stride.val b := by
  obtain ⟨count, runCount, countVal⟩ := UScalar.div_spec (Slice.len groups) (y := 2#usize) (by decide)
  have countVal' : count.val = groups.length / 2 := by simpa using countVal
  let empty := alloc.vec.Vec.with_capacity (alloc.vec.Vec Fp) count
  obtain ⟨result, run, agrees⟩ := merge_loop groups tw stride count (by omega) positive half sameSize
    tableFits room count.val empty 0#usize (by simp) (by rfl)
  refine ⟨result, ?_, ?_⟩
  · simp [merge_groups, runCount, ← show empty = alloc.vec.Vec.with_capacity _ count from rfl, run]
  · apply view_of_map
    simpa [empty, alloc.vec.Vec.with_capacity, List.range_eq_range', countVal'] using agrees

end CpuNttDriver
