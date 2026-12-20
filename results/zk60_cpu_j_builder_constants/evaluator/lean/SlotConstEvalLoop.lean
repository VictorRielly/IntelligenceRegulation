import SlotConstEvalApply
import SlotConstEvalOpcode

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace SlotVerify.TableBuilder.Native

open Aeneas Aeneas.Std Result ControlFlow slot_table_eval
open ZK60.Exec ZK60.Exec.Block
open SlotIrEval (spec_success)

/-- A finite successful instruction trace. Each step parses one instruction,
respects the physical stack limits, and has the symbolic instruction's effect. -/
inductive CheckedSteps (words : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (hist : Hist) (slot : Nat) (draws : List Fp2) : Usize → List Fp2 → Fp2 → Prop where
  | stop (cursor : Usize) (value : Fp2) (atEnd : cursor.val = words.length) :
      CheckedSteps words inputs buffer hist slot draws cursor [value] value
  | step (cursor next : Usize) (current updated : List Fp2) (value : Fp2)
      (native : Instruction) (symbolic : Instr)
      (before : cursor.val < words.length)
      (parsed : instruction words cursor inputs buffer = ok (some native, next))
      (aligned : InstructionMatches hist slot draws native symbolic)
      (canonical : ∀ word ∈ current, word.Canon)
      (applied : execValue hist slot draws symbolic current = some updated)
      (fits : updated.length ≤ 16)
      (tail : CheckedSteps words inputs buffer hist slot draws next updated value) :
      CheckedSteps words inputs buffer hist slot draws cursor current value

theorem evaluate_loop_run (words : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (hist : Hist) (slot : Nat) (draws : List Fp2) (cursor : Usize) (model : List Fp2) (result : Fp2)
    (trace : CheckedSteps words inputs buffer hist slot draws cursor model result)
    (storage : OperandStack) (depth : Usize) (room : depth.val ≤ storage.length)
    (aligned : stackWords storage depth.val = model) :
    evaluate_loop words inputs.alpha inputs.beta inputs.gamma inputs.cn_a inputs.cn_m
      buffer storage depth cursor = ok (some (fromWord result)) := by
  let body := fun (state : OperandStack × Usize × Usize) =>
    evaluate_loop.body words inputs.alpha inputs.beta inputs.gamma inputs.cn_a inputs.cn_m
      buffer state.1 state.2.1 state.2.2
  change loop body (storage, depth, cursor) = _
  induction trace generalizing storage depth with
  | stop cursor value atEnd =>
    have endCompare : ¬ cursor < words.len := by
      change ¬ cursor.val < words.len.val
      rw [Slice.len_val, atEnd]
      omega
    have length : (stackWords storage depth.val).length = depth.val := by
      change depth.val ≤ storage.val.length at room
      simp only [stackWords, List.length_reverse, List.length_map, List.length_take, Nat.min_eq_left room]
    rw [aligned] at length
    have one : depth.val = 1 := length.symm
    have depthIsOne : depth = 1#usize := UScalar.eq_of_val_eq one
    have fits : (0#usize).val < storage.length := by simp
    have top := stack_top storage 0 fits
    rw [one] at aligned
    change stackWords storage (0 + 1) = [value] at aligned
    rw [aligned] at top
    have resultEq : toWord storage.val[(0#usize).val] = value := (List.cons.inj top).1.symm
    rw [loop]
    simp only [body, evaluate_loop.body, endCompare, depthIsOne, ↓reduceIte, stack_read storage 0#usize fits,
      bind_ok, ← resultEq, fromWord_toWord]
  | step cursor next current updated value native symbolic before parsed agrees canonical applied fits tail ih =>
    have inBounds : cursor < words.len := by
      change cursor.val < words.len.val
      rwa [Slice.len_val]
    have decomp : execValue hist slot draws symbolic (stackWords storage depth.val) = some updated := by
      rw [aligned]
      exact applied
    have canon : ∀ word ∈ stackWords storage depth.val, word.Canon := by rwa [aligned]
    obtain ⟨after, nextDepth, stepRun, nextRoom, stepShape⟩ :=
      apply_refines native symbolic storage depth room hist slot draws agrees canon updated decomp fits
    have oneStep : body (storage, depth, cursor) = ok (cont (after, nextDepth, next)) := by
      simp only [body, evaluate_loop.body, inBounds, ↓reduceIte]
      cases inputs
      rw [parsed, bind_ok]
      change (do
        let (status, updated, count) ← apply native storage depth
        match status with
        | none => ok (done none)
        | some _ => ok (cont (updated, count, next))) = _
      rw [stepRun, bind_tc_ok]
    rw [loop]
    simp only [oneStep, bind_ok]
    exact ih after nextDepth nextRoom stepShape

private theorem calibration_max : CALIBRATION_MAX = ok 1048576#u64 := by
  rw [CALIBRATION_MAX]
  obtain ⟨word, run, val, _⟩ := spec_success (U64.ShiftLeft_IScalar_spec 1#u64 20#i32 (by decide) (by decide))
  have known : word.val = (1048576#u64).val := by
    rw [val, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    decide
  rw [run, UScalar.eq_of_val_eq known]

theorem evaluate_of_trace (words : Slice U64) (inputs : Inputs) (buffer : Slice field.Fp2)
    (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fields : InputFieldsMatch inputs calibration hist)
    (data : DrawBufferMatches buffer hist slot draws) (result : Fp2)
    (trace : CheckedSteps words inputs buffer hist slot draws 0#usize [] result) :
    evaluate words inputs buffer = ok (some (fromWord result)) := by
  have positiveA : inputs.cn_a ≠ 0#u64 := by
    intro eq
    have vals := congrArg UScalar.val eq
    rw [fields.cnA] at vals
    exact (Nat.ne_of_gt fields.rangeA.1) vals
  have positiveM : inputs.cn_m ≠ 0#u64 := by
    intro eq
    have vals := congrArg UScalar.val eq
    rw [fields.cnM] at vals
    exact (Nat.ne_of_gt fields.rangeM.1) vals
  have fitA : ¬ inputs.cn_a > 1048576#u64 := by
    change ¬ 1048576 < inputs.cn_a.val
    rw [fields.cnA]
    exact Nat.not_lt.mpr fields.rangeA.2
  have fitM : ¬ inputs.cn_m > 1048576#u64 := by
    change ¬ 1048576 < inputs.cn_m.val
    rw [fields.cnM]
    exact Nat.not_lt.mpr fields.rangeM.2
  obtain ⟨length, mul, lengthVal⟩ := spec_success
    (U64.mul_spec (x := SLOTS) (y := DRAWS_PER_SLOT) (by rw [SLOTS, DRAWS_PER_SLOT, U64.max, U64.numBits]; decide))
  rw [SLOTS, DRAWS_PER_SLOT] at lengthVal
  have lenCast : (UScalar.cast .Usize length).val = (Slice.len buffer).val := by
    rw [usizeCastVal length (by rw [lengthVal]; decide), lengthVal, Slice.len_val, data.length]
    rfl
  have eq := UScalar.eq_of_val_eq lenCast
  simp only [evaluate, positiveA, positiveM, ↓reduceIte, calibration_max, bind_ok, fitA, fitM, lift, mul, eq]
  have allRoom : (0#usize).val ≤ (Array.repeat 16#usize field.Fp2.ZERO).length := by simp
  have empty : stackWords (Array.repeat 16#usize field.Fp2.ZERO) (0#usize).val = [] := by
    simp [stackWords]
  simpa using evaluate_loop_run words inputs buffer hist slot draws 0#usize [] result trace
    (Array.repeat 16#usize field.Fp2.ZERO) 0#usize allRoom empty


end SlotVerify.TableBuilder.Native

#print axioms SlotVerify.TableBuilder.Native.evaluate_loop_run
#print axioms SlotVerify.TableBuilder.Native.evaluate_of_trace
