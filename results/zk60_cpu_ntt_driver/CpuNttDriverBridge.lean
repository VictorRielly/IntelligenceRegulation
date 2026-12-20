import CpuNttDriver.Traversal

set_option maxHeartbeats 100000
set_option Elab.async false

namespace CpuNttDriver

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_driver
open D102.FieldBridge (toExecFp)
open CpuNttAllStages (scatterDense passes forward forward_evaluates)
open private invariant_at radix_size from CpuNttAllStages
open private stage_domain stride_div from CpuNttStageStep
open ZK60.Exec (rootGF)
open Finset

/-- The driver loop keeps the current width, number of groups and every group
    equal to the corresponding state of the checked serial Lean transform. -/
private theorem forward_loop (source : List ZK60.Exec.Fp) (log maxLog : Std.U32)
    (rowFits : log.val ≤ maxLog.val) (maxFits : maxLog.val ≤ 32)
    (tw : alloc.vec.Vec Fp)
    (contents : (modelGroup tw).map ZK60.Exec.Fp.toGF =
      (List.range (max 1 (2 ^ maxLog.val / 2))).map (fun j => rootGF maxLog.val ^ j))
    (maxN : Std.Usize) (maxVal : maxN.val = 2 ^ maxLog.val) (remaining : Nat) :
    ∀ (groups : alloc.vec.Vec (alloc.vec.Vec Fp)) (width : Std.Usize) (s : Std.U32),
      s.val + remaining = log.val → width.val = 2 ^ s.val → groups.length = 2 ^ remaining →
      (∀ b < 2 ^ remaining, groupView groups.val b =
        passes (scatterDense source log.val) (modelGroup tw) maxLog.val s.val b) →
      ∃ result, proposed_forward_loop log tw maxN groups width s = ok result ∧
        result.length = 1 ∧ groupView result.val 0 = forward source (modelGroup tw) log.val maxLog.val := by
  induction remaining with
  | zero =>
    intro groups width s done _ size view
    have atEnd : ¬ s < log := by change ¬ s.val < log.val; omega
    have stageDone : s.val = log.val := by omega
    refine ⟨groups, ?_, size, ?_⟩
    · unfold proposed_forward_loop
      rw [loop]
      simp [proposed_forward_loop.body, atEnd]
    · simpa only [stageDone, forward] using view 0 (by decide)
  | succ remaining ih =>
    intro groups width s done widthVal size view
    have hasStage : s < log := by change s.val < log.val; omega
    have widthFits : s.val + 1 ≤ maxLog.val := by omega
    have maxInWord : maxN.val ≤ Usize.max := by scalar_tac
    have widthLeMax : 2 ^ (s.val + 1) ≤ maxN.val := by
      rw [maxVal]
      exact Nat.pow_le_pow_right (by decide) widthFits
    have mulFits : width.val * (2#usize).val ≤ Usize.max := by
      change width.val * 2 ≤ Usize.max
      rw [widthVal, ← pow_succ]
      exact le_trans widthLeMax maxInWord
    obtain ⟨widthNext, runWidth, widthNextVal⟩ := spec_success (Usize.mul_spec mulFits)
    have nextVal : widthNext.val = 2 ^ (s.val + 1) := by
      change widthNext.val = width.val * 2 at widthNextVal
      rw [widthNextVal, widthVal, pow_succ]
    have nextPositive : widthNext.val ≠ 0 := by rw [nextVal]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    obtain ⟨stride, runStride, strideVal⟩ := UScalar.div_spec maxN (y := widthNext) nextPositive
    have strideEq : stride.val = 2 ^ maxLog.val / 2 ^ (s.val + 1) := by
      rw [strideVal, maxVal, nextVal]
    have stridePow : stride.val = 2 ^ (maxLog.val - (s.val + 1)) := by
      rw [strideEq, stride_div maxLog.val s.val widthFits]
    have positive : 0 < stride.val := by rw [stridePow]; exact Nat.two_pow_pos _
    have tableSize : tw.length = max 1 (2 ^ maxLog.val / 2) := by
      simpa [modelGroup] using congrArg List.length contents
    have halfTable : 2 ^ maxLog.val / 2 = width.val * stride.val := by
      have whole : 2 ^ maxLog.val = (width.val * stride.val) * 2 := by
        rw [widthVal, stridePow, stage_domain maxLog.val s.val widthFits, pow_succ]
        ring
      rw [whole]
      simp
    have tableFits : width.val * stride.val ≤ tw.deref.length := by
      rw [deref_length, tableSize, ← halfTable]
      exact Nat.le_max_right _ _
    have room : 2 * width.val ≤ Usize.max := by
      rw [Nat.mul_comm]
      exact mulFits
    have current := invariant_at source (modelGroup tw) log.val maxLog.val
      rowFits maxFits contents s.val (by omega)
    have leftStages : log.val - s.val = remaining + 1 := by omega
    have sized : ∀ b < groups.deref.length, (groupView groups.deref.val b).length = width.val := by
      intro b bound
      rw [deref_length, size] at bound
      rw [deref_val, view b bound, current b (by rwa [leftStages]), Array.length_toList, radix_size, widthVal]
    obtain ⟨groupsNext, runGroups, groupsNextSize, groupsNextView⟩ :=
      merge_groups_run groups.deref tw.deref stride positive width.val sized tableFits room
    have groupsCount : groups.deref.length / 2 = 2 ^ remaining := by
      rw [deref_length, size, pow_succ]
      simp
    rw [groupsCount] at groupsNextSize groupsNextView
    have advanceFits : s.val + (1#u32).val ≤ U32.max := by
      change s.val + 1 ≤ U32.max
      have logBound : log.val ≤ U32.max := by scalar_tac
      omega
    obtain ⟨sNext, runS, sNextVal⟩ := spec_success (U32.add_spec advanceFits)
    change sNext.val = s.val + 1 at sNextVal
    have modelNext : ∀ b < 2 ^ remaining, groupView groupsNext.val b =
        passes (scatterDense source log.val) (modelGroup tw) maxLog.val sNext.val b := by
      intro b bound
      rw [groupsNextView b bound, deref_val, deref_val, strideEq, sNextVal, passes]
      change CpuNttStageStep.nextGroups (groupView groups.val) (modelGroup tw)
          (2 ^ maxLog.val / 2 ^ (s.val + 1)) b = _
      have left : 2 * b < 2 ^ (remaining + 1) := by rw [pow_succ]; omega
      have right : 2 * b + 1 < 2 ^ (remaining + 1) := by rw [pow_succ]; omega
      unfold CpuNttStageStep.nextGroups
      rw [view _ left, view _ right]
    obtain ⟨result, runRest, finalSize, finalView⟩ := ih groupsNext widthNext sNext (by omega)
      (by rw [nextVal, sNextVal]) groupsNextSize modelNext
    have body : proposed_forward_loop.body log tw maxN groups width s =
        ok (cont (groupsNext, widthNext, sNext)) := by
      simp only [proposed_forward_loop.body, hasStage, ↓reduceIte, runWidth, bind_ok, runStride,
        runGroups, runS]
    refine ⟨result, ?_, finalSize, finalView⟩
    unfold proposed_forward_loop
    rw [loop]
    simp only [body, bind_ok]
    exact runRest

/-- The extracted driver returns the same dense row as the checked Lean forward transform. -/
theorem proposed_forward_refines (source : Slice Fp) (log maxLog : Std.U32)
    (sourceSize : source.length = 2 ^ log.val) (rowFits : log.val ≤ maxLog.val)
    (maxFits : maxLog.val ≤ 32) (platform : maxLog.val < System.Platform.numBits) :
    ∃ out tw, proposed_forward source log maxLog = ok out ∧
      modelGroup out = forward (source.val.map toExecFp) (modelGroup tw) log.val maxLog.val ∧
      (modelGroup tw).map ZK60.Exec.Fp.toGF =
        (List.range (max 1 (2 ^ maxLog.val / 2))).map (fun j => rootGF maxLog.val ^ j) := by
  obtain ⟨tw, runTw, contents⟩ := twiddles_run maxLog maxFits platform
  obtain ⟨maxN, runMax, maxVal, _⟩ := spec_success (Usize.ShiftLeft_spec (1#usize) maxLog platform)
  have inWord : 2 ^ maxLog.val < Usize.size := by
    rw [Usize.size, Usize.numBits]
    change 2 ^ maxLog.val < 2 ^ System.Platform.numBits
    exact Nat.pow_lt_pow_right (by decide) platform
  have maxVal' : maxN.val = 2 ^ maxLog.val := by
    simpa [Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.mod_eq_of_lt inWord] using maxVal
  obtain ⟨groups, runInit, size, view⟩ := initial_groups_run source log sourceSize
    (le_trans rowFits (Nat.le_of_lt platform))
  obtain ⟨result, runLoop, finalSize, finalView⟩ :=
    forward_loop (source.val.map toExecFp) log maxLog rowFits maxFits tw contents maxN maxVal' log.val
      groups 1#usize 0#u32 (by simp) (by decide) size view
  have inside : (0#usize).val < result.slice.length := by
    change (0#usize).val < result.length
    rw [finalSize]
    decide
  obtain ⟨out, runOut, outVal⟩ := spec_success (Slice.index_usize_spec result.slice 0#usize inside)
  have runSelect : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Fp))
      result 0#usize = ok out := runOut
  refine ⟨out, tw, ?_, ?_, contents⟩
  · simp only [proposed_forward, runTw, bind_ok, runMax, runInit, runLoop, runSelect, clone_group]
  · have slot : 0 < result.val.length := by
      change 0 < result.length
      rw [finalSize]
      decide
    have selected : out = result.val[0] := outVal
    have read : groupView result.val 0 = modelGroup out := by
      unfold groupView
      simp [selected, getElem!_def, List.getElem?_map, List.getElem?_eq_getElem slot]
    rw [← read, finalView]

/-- The serial Rust driver's dense output is the polynomial evaluated at the
    natural-order powers of the forward root. -/
theorem proposed_forward_evaluates (source : Slice Fp) (log maxLog : Std.U32)
    (sourceSize : source.length = 2 ^ log.val) (rowFits : log.val ≤ maxLog.val)
    (maxFits : maxLog.val ≤ 32) (platform : maxLog.val < System.Platform.numBits)
    (canonical : ∀ x ∈ source.val.map toExecFp, x.Canon) :
    ∃ out, proposed_forward source log maxLog = ok out ∧ out.length = 2 ^ log.val ∧
      ∀ i < 2 ^ log.val, (modelGroup out)[i]!.toGF =
        ∑ j ∈ Finset.range (2 ^ log.val),
          (source.val.map toExecFp)[j]!.toGF * (rootGF log.val ^ i) ^ j := by
  obtain ⟨out, tw, run, agrees, contents⟩ :=
    proposed_forward_refines source log maxLog sourceSize rowFits maxFits platform
  have sourceLen : (source.val.map toExecFp).length = 2 ^ log.val := by simpa using sourceSize
  obtain ⟨length, eval⟩ := forward_evaluates (source.val.map toExecFp) (modelGroup tw) log.val
    maxLog.val sourceLen rowFits maxFits canonical contents
  refine ⟨out, run, ?_, ?_⟩
  · rw [← agrees] at length
    simpa [modelGroup] using length
  · rw [agrees]
    exact eval

#print axioms proposed_forward_refines
#print axioms proposed_forward_evaluates

end CpuNttDriver
