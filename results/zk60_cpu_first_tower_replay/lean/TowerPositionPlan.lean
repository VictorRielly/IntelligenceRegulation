import TowerPositions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 730000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (FirstGeo FoldP)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)

def Planned := Fp2 × List Fp2 × Fp2 × List Nat × Tr

def planResult (result :
    core.result.Result (first_fold.ScalarFold × Vec Usize × Transcript) first_positions.Refusal) :
    Option Planned :=
  match result with
  | .Err _ => none
  | .Ok (fold, positions, t) =>
    some (toWord fold.epsilon, fold.point.val.map toWord, toWord fold.target, positions.val.map UScalar.val, modelTr t)

def planModel (H : HIn → Dig) (G : FirstGeo) (w2Root : Dig)
    (scalar : Option (Fp2 × List Fp2 × Fp2 × Tr)) : Option Planned := do
  let (eps, point, target, t) ← scalar
  let (positions, t) ← (t.absorb H (ascii "b6b-bind-w2-before-old-positions") w2Root.toList).challengeIndices
    H G.a.checks G.a.domain
  pure (eps, point, target, positions, t)

theorem native_installed_plan {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent aRoot hRoot w2Root : Array U8 32#usize) (batch : batch_claims.ClaimBatch)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true))
    (maskSum : field.Fp2) (rounds : Slice (field.Fp2 × field.Fp2)) :
    ∃ result, first_positions.plan_old_columns step hash key installedFirstGeometry (installedScalarBatch batch)
        parent aRoot hRoot w2Root maskSum rounds = ok result ∧
      planResult result =
        planModel H (blockFirstGeometry (toExecDig key) 21) (toExecDig w2Root)
          (firstScalar H (blockFirstGeometry (toExecDig key) 21) (toExecDig key)
            (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot) true (toWord batch.target)
            ⟨toWord maskSum, rounds.val.map modelRound⟩) ∧
      (∀ fold positions ending,
        result = .Ok (fold, positions, ending) → ending.counter.val ≤ 77) := by
  have scalar := native_installed_scalar step hash H agrees key parent aRoot hRoot batch accepted maskSum rounds
  cases calculated : first_fold.replay_first_scalar step hash key installedFirstGeometry (installedScalarBatch batch)
    parent aRoot hRoot maskSum rounds using Result.cases with
  | div => simp [calculated] at scalar
  | vis e k => simp [calculated] at scalar
  | ret result =>
    have matched : scalarView result =
        firstScalar H (blockFirstGeometry (toExecDig key) 21) (toExecDig key)
          (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot) true (toWord batch.target)
          ⟨toWord maskSum, rounds.val.map modelRound⟩ := by
      apply Result.ok_injective
      simpa only [calculated, bind_tc_ok, bind_ok] using scalar
    cases result with
    | Err error =>
      refine ⟨.Err (.Scalar error), ?_, ?_, ?_⟩
      · simp [first_positions.plan_old_columns, calculated]
      · rw [← matched]
        rfl
      · intro _ _ _ refused
        cases refused
    | Ok data =>
      obtain ⟨fold, t⟩ := data
      have count := scalar_counter_bound step hash H agrees key parent aRoot hRoot installedFirstGeometry
        (installedScalarBatch batch) maskSum rounds (installed_batch_fits batch accepted) fold t calculated
      have tight : t.counter.val ≤ 8 := by
        have installed : installedFirstGeometry.rounds.val + 1 = 8 := by
          change (7#usize).val + 1 = 8
          scalar_tac
        rwa [installed] at count
      obtain ⟨positions, indices, ending, executed, model, values, _, counted⟩ :=
        installed_old_positions_of_scalar step hash H agrees key parent aRoot hRoot w2Root
          (installedScalarBatch batch) maskSum rounds fold t tight calculated
      refine ⟨.Ok (fold, positions, nativeTr ending), executed, ?_, ?_⟩
      · rw [← matched]
        have domain : (blockFirstGeometry (toExecDig key) 21).a.domain = 2 ^ 21 := rfl
        have n : (blockFirstGeometry (toExecDig key) 21).a.checks = 275 := rfl
        simp only [planModel, planResult, scalarView, Option.bind_eq_bind, Option.bind_some,
          n, domain, model, values, SlotVerify.modelTr_nativeTr]
        rfl
      · intro _ _ _ acceptedPlan
        cases acceptedPlan
        change ending.counter.toNat ≤ 77
        omega

#print axioms native_installed_plan

end TowerFold
