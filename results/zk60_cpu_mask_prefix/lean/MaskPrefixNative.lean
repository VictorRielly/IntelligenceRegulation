import MaskPrefixStart

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open ZK60.Exec (HIn Dig Tr Fp2 MaskOpening OCol combinedWeights mMsg)

theorem installed_prefix_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (specs : Slice (Usize × Usize)) (fs : Slice accumulator.Functional)
    (q prox : Slice field.Fp2) (columnCount : Usize) (columns : List OCol)
    (specCount : specs.val.length = 23)
    (shape : ∀ f ∈ fs.val, MaskWeights.FunctionalShape (MaskWeights.modelSpecs specs) f)
    (columnCountEq : columnCount.val = columns.length)
    (room : t.counter.val + 113 ≤ U64.max) :
    ∃ result, mask_prefix.verify step t hash specs fs q prox columnCount = ok result ∧
      observed result = tracePrefix H 23 (fs.val.map MaskWeights.modelFunctional)
        ⟨q.val.map toWord, prox.val.map toWord, columns⟩ (modelTr t) := by
  let first := (modelTr t).challengeFp2 H
  have firstRun := challenge_refines step hash H agrees t (by omega)
  change Transcript.challenge_fp2 step t hash = ok (fromWord first.1, nativeTr first.2) at firstRun
  have firstCount : first.2.counter.toNat = t.counter.val + 1 := by
    simpa only [first, Header.model_counter] using Header.next_counter H (modelTr t)
      (by simpa using (show t.counter.val < U64.max by omega))
  obtain ⟨weights, value, combined, _, _, weightsView, valueView⟩ :=
    MaskWeights.combined_refines specs fs (fromWord first.1) shape
  simp only [SlotIrEval.toWord_fromWord, specCount] at weightsView valueView
  let op : MaskOpening := ⟨q.val.map toWord, prox.val.map toWord, columns⟩
  let total := ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase
    (ZK60.Exec.Fp.new (UInt64.ofNat mMsg))
  have modeledStart := trace_start H (fs.val.map MaskWeights.modelFunctional) op (modelTr t)
  simp only [op, List.length_map] at modeledStart
  change tracePrefix H 23 (fs.val.map MaskWeights.modelFunctional) op (modelTr t) =
    (if q.val.length ≠ 1024 then .error (.qLen, first.2)
     else if total ≠ (combinedWeights 23 (fs.val.map MaskWeights.modelFunctional) first.1).2
       then .error (.sum, first.2)
     else modelAfterQ H first.2 (combinedWeights 23 (fs.val.map MaskWeights.modelFunctional) first.1).1
       op.q op.prox columns.length) at modeledStart
  rw [← valueView, ← weightsView, ← columnCountEq] at modeledStart
  rw [verify_start step hash t specs fs q prox columnCount specCount, nativeStart,
    firstRun, bind_ok, uncurry_apply_pair, combined, bind_ok, uncurry_apply_pair]
  simp only [bne_iff_ne]
  by_cases qSize : q.val.length = 1024
  · have qLen : q.len = 1024#usize := UScalar.eq_of_val_eq qSize
    rw [if_neg (not_not_intro qLen)]
    rw [if_neg (not_not_intro qSize)] at modeledStart
    have sumRun := sum_mismatch_refines q value qSize
    change sumMismatch q value = ok (decide (total ≠ toWord value)) at sumRun
    rw [sumRun, bind_ok]
    by_cases sumEq : total = toWord value
    · have sumGuard : decide (total ≠ toWord value) = false := by simp [sumEq]
      rw [sumGuard]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (not_not_intro sumEq)] at modeledStart
      obtain ⟨result, ran, view⟩ := after_q_refines step hash H agrees (nativeTr first.2)
        weights q prox columnCount qSize (by simp only [Header.native_counter]; omega)
      refine ⟨result, ran, ?_⟩
      rw [modeledStart]
      simpa only [modelTr_nativeTr, op] using view
    · have sumGuard : decide (total ≠ toWord value) = true := by simp [sumEq]
      rw [sumGuard]
      simp only [↓reduceIte]
      rw [if_pos sumEq] at modeledStart
      refine ⟨_, rfl, ?_⟩
      rw [modeledStart]
      simp only [observed, refusal, modelTr_nativeTr]
  · have qLen : q.len ≠ 1024#usize := by
      intro eq; apply qSize; exact congrArg UScalar.val eq
    rw [if_pos qLen]
    rw [if_pos qSize] at modeledStart
    refine ⟨_, rfl, ?_⟩
    rw [modeledStart]
    simp only [observed, refusal, modelTr_nativeTr]

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.installed_prefix_refines
