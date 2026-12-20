import FixedInterface
import SlotConstInstalledStageLoop

set_option autoImplicit false
set_option Elab.async false

namespace BlockChecks.Native

open Aeneas.Std Result block_fixed_checks slot_ir_eval
open ZK60.Exec ZK60.Exec.Block
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Ordered (Completed modelRun slotsView censusView)
open SlotVerify (modelTr)

abbrev LoopOutput := core.result.Result Completed slots_loop.LoopRefusal × Transcript ×
  accumulator.Accumulator × slots_loop.History

theorem count_native_acc (acc : accumulator.Accumulator) (expected : Usize) :
    ∃ r, functional_count (alloc.vec.Vec.len acc.functionals) (alloc.vec.Vec.len acc.host_functionals) expected = ok r ∧
      outcome r = countCheck (modelAcc acc).fs.length (modelAcc acc).hostFs.length expected.val := by
  obtain ⟨r, ran, view⟩ := count_run (alloc.vec.Vec.len acc.functionals) (alloc.vec.Vec.len acc.host_functionals) expected
  refine ⟨r, ran, ?_⟩
  simpa [modelAcc] using view

/-- Use the actual output of installed_table_stage_run, retaining its accumulator. -/
theorem count_after_modelRun (P : BlockParams) (names : U32 → String) (proofs : Slice Proof)
    (out : LoopOutput) (recs : List SlotRec) (acc : Acc) (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (t : Tr)
    (modeled : modelRun P names proofs out = .ok (recs, acc, ios, t))
    (expected : Usize) (expectedRep : expected.val = P.nFunctionals) :
    functional_count (alloc.vec.Vec.len out.2.2.1.functionals)
      (alloc.vec.Vec.len out.2.2.1.host_functionals) expected = ok (.Ok ()) ↔
      (acc.fs ++ acc.hostFs).length = P.nFunctionals := by
  rcases out with ⟨status, nativeTr, nativeAcc, hist⟩
  cases status with
  | Err e => simp [modelRun] at modeled
  | Ok completed =>
    have sameAcc : modelAcc nativeAcc = acc :=
      congrArg (fun result : List SlotRec × Acc × List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr => result.2.1)
        (Except.ok.inj modeled)
    obtain ⟨r, ran, view⟩ := count_native_acc nativeAcc expected
    simp only at ran ⊢
    rw [ran, Result.ok.injEq, ← outcome_ok, view, sameAcc, expectedRep, countCheck_acc]

/-- The count check is attached directly to the model equality returned by the installed loop theorem. -/
theorem count_after_installed_loop (H : HIn → Dig) (P : BlockParams) (k : Nat)
    (names : U32 → String) (proofs : Slice Proof) (out : LoopOutput) (completed : Completed)
    (beta gamma alpha : Fp2) (start : Tr)
    (matched : modelRun P names proofs out =
      ZK60.J.Blk.jSlotsLoop H P k beta gamma alpha [] 0
        (proofs.val.map SlotVerify.Whole.proofOf) {} [] start)
    (accepted : out.1 = .Ok completed) (expected : Usize) (expectedRep : expected.val = P.nFunctionals) :
    ZK60.J.Blk.jSlotsLoop H P k beta gamma alpha [] 0
        (proofs.val.map SlotVerify.Whole.proofOf) {} [] start =
      .ok (slotsView P 0 proofs.val completed.val, modelAcc out.2.2.1,
        censusView completed.val, modelTr out.2.1) ∧
    (functional_count (alloc.vec.Vec.len out.2.2.1.functionals)
      (alloc.vec.Vec.len out.2.2.1.host_functionals) expected = ok (.Ok ()) ↔
      ((modelAcc out.2.2.1).fs ++ (modelAcc out.2.2.1).hostFs).length = P.nFunctionals) := by
  have modeled : modelRun P names proofs out =
      .ok (slotsView P 0 proofs.val completed.val, modelAcc out.2.2.1,
        censusView completed.val, modelTr out.2.1) := by simp [modelRun, accepted]
  exact ⟨matched.symm.trans modeled, count_after_modelRun P names proofs out _ _ _ _ modeled expected expectedRep⟩

end BlockChecks.Native

#print axioms BlockChecks.Native.count_native_acc
#print axioms BlockChecks.Native.count_after_modelRun
#print axioms BlockChecks.Native.count_after_installed_loop
