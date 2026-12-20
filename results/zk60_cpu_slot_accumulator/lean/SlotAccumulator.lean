import SlotAccClaimLoop
import SlotAccFunctionals

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec.Block (BlockParams SlotDef slotAcc slotShape)
open SlotIrEval (values toWord)

def mainSlice (full : Slice field.Fp2) (main : Std.Usize) : Slice field.Fp2 :=
  Slice.from (full.val.take main.val) (by
    rw [List.length_take]
    exact (Nat.min_le_right _ _).trans full.length_ineq)

private theorem main_slice (full : Slice field.Fp2) (main : Std.Usize) (bound : main.val ≤ full.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp2) full ⟨main⟩ =
      ok (mainSlice full main) := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨main⟩ full = _
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index, bound, ↓reduceIte, mainSlice, List.slice_zero_j]

private theorem extension_slice (full : Slice field.Fp2) (main : Std.Usize) (bound : main.val ≤ full.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp2) full ⟨main⟩ =
      ok (full.drop main) := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨main⟩ full = _
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index, bound, ↓reduceIte]

/-- The extracted accumulator effects after the final slot absorb refine the shared
    model accumulator, including the ordered ordinary claims and both functional lists. -/
theorem apply_slot_refines (P : BlockParams) (df : SlotDef)
    (acc : accumulator.Accumulator) (schedule : accumulator.Schedule) (slot main : Std.Usize)
    (kind : accumulator.Kind) (tables : Slice accumulator.PrivateTable)
    (hosted : Slice (Std.Usize × field.Fp2)) (full terms : Slice field.Fp2) (c scalar mask : field.Fp2)
    (funFit : FunctionalFits P schedule acc slot hosted full)
    (mainExact : (schedule.shape.val[slot.val]'funFit.slotBound).main = main)
    (mainBound : main.val ≤ full.length) (kindExact : modelKind kind = P.kind slot.val)
    (tablesExact : tables.val.map modelPrivate = privateTables df.tabs)
    (hostedExact : modelHosted hosted = df.hosted)
    (claimFit : ClaimTablesFit P schedule tables (mainSlice full main) (full.drop main) terms)
    (claimRoom : ClaimCapacity acc.claims tables.length)
    (appendChallenge : acc.challenges.length < Usize.max) (appendScalar : acc.scalars.length < Usize.max) :
    ∃ result, accumulator.apply_slot acc schedule slot kind tables hosted c scalar full terms mask = ok result ∧
      modelAcc result = slotAcc P slot.val (modelAcc acc) df (toWord c) (toWord scalar) (toWord mask)
        (values full) (values terms) := by
  let shape := schedule.shape.val[slot.val]'funFit.slotBound
  have shapeExact : modelShape shape = slotShape P slot.val := funFit.scheduleFit.shape slot.val funFit.slotBound
  have n : main.val = (slotShape P slot.val).1 := by
    rw [← mainExact, ← shapeExact]
    rfl
  obtain ⟨claims, claimsRun, claimsModel⟩ := append_claims_refines P acc.claims schedule tables (mainSlice full main)
    (full.drop main) terms df.tabs tablesExact claimFit claimRoom
  let withClaims := { acc with claims := claims }
  have fits : FunctionalFits P schedule withClaims slot hosted full :=
    ⟨funFit.scheduleFit, funFit.slotBound, funFit.hostedIndex, funFit.hostedCount, funFit.evaluation, funFit.regularSpace, funFit.hostSpace⟩
  obtain ⟨completed, completedRun, completedModel⟩ :=
    append_functionals_refines P schedule withClaims slot kind hosted c scalar full mask fits
  have challengeRoom : completed.challenges.length < Usize.max := by
    have h := congrArg (fun a : ZK60.Exec.Block.Acc => a.cs.length) completedModel
    simp only [modelAcc, updatedFunctionals, withClaims, List.length_map] at h
    change completed.challenges.val.length < Usize.max
    rw [h]
    exact appendChallenge
  have scalarRoom : completed.scalars.length < Usize.max := by
    have h := congrArg (fun a : ZK60.Exec.Block.Acc => a.scalars.length) completedModel
    simp only [modelAcc, updatedFunctionals, withClaims, List.length_map] at h
    change completed.scalars.val.length < Usize.max
    rw [h]
    exact appendScalar
  obtain ⟨cs, csRun, csValue⟩ := push completed.challenges c challengeRoom
  obtain ⟨scalarWords, scalarRun, scalarValue⟩ := push completed.scalars scalar scalarRoom
  refine ⟨{ completed with challenges := cs, scalars := scalarWords }, ?_, ?_⟩
  · simp only [accumulator.apply_slot, vec_read schedule.shape slot funFit.slotBound, bind_ok, mainExact,
      main_slice full main mainBound, extension_slice full main mainBound, claimsRun]
    have run := completedRun
    simp only [withClaims] at run
    simp only [run, bind_ok, csRun, scalarRun]
  · have advanced :
      modelAcc { completed with challenges := cs, scalars := scalarWords } =
        { (modelAcc completed) with
          cs := (modelAcc completed).cs ++ [toWord c]
          scalars := (modelAcc completed).scalars ++ [toWord scalar] } := by
      simp [modelAcc, csValue, scalarValue]
    rw [advanced, completedModel, kindExact, hostedExact]
    have mainValues : values (mainSlice full main) = (values full).take main.val := by
      simp only [values, mainSlice, Slice.from_val, List.map_take]
    have extValues : values (full.drop main) = (values full).drop main.val := by
      simp only [values, Slice.drop, Slice.from_val, List.map_drop]
    simp only [mainValues, extValues, n] at claimsModel
    simp only [updatedFunctionals, withClaims, modelAcc, claimsModel, sumAt, slotAcc]
    cases P.kind slot.val <;> rfl

end SlotVerify.Accumulate

#print axioms SlotVerify.Accumulate.apply_slot_refines
