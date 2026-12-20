import TowerBaseStartCount
import TowerBasePositions
import TowerBaseColumnWords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)

def thenResult {A B : Type} (r : core.result.Result A base_check.Refusal)
    (f : A → Result (core.result.Result B base_check.Refusal)) :
    Result (core.result.Result B base_check.Refusal) :=
  match r with
  | .Ok value => f value
  | .Err reason => ok (.Err reason)

theorem try_result_eq {A B : Type} (r : core.result.Result A base_check.Refusal)
    (f : A → Result (core.result.Result B base_check.Refusal)) :
    (do
      let branch ← core.result.Result.Insts.CoreOpsTry.branch r
      match branch with
      | .Continue value => f value
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual B (core.convert.FromSame base_check.Refusal) residual) =
    thenResult r f := by
  cases r <;> simp [thenResult, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def finishNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape) (root : RustDigest)
    (batch : base_check.Batch) (proof : base_check.Proof) (lambda : field.Fp2)
    (indices : alloc.vec.Vec Usize) (ending : Transcript) :
    Result (core.result.Result Transcript base_check.Refusal) := do
  if indices.len != proof.columns.len then ok (.Err .Geometry) else
    let product ← field.Fp2.mul batch.target lambda
    let expected ← field.Fp2.add proof.mask_target product
    let target ← base_arith.dot batch.weights.deref proof.message.deref
    let differs ← core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 expected target
    if differs then ok (.Err .Terminal) else
      let domain ← base_arith.domain shape.code_log
      match domain with
      | none => ok (.Err .Geometry)
      | some domain =>
        let checked ← base_check.check_columns step hash dataKeys maskKeys shape domain root proof lambda indices.deref
        thenResult checked (fun _ => ok (.Ok ending))

def verifyNative {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape) (root : RustDigest)
    (batch : base_check.Batch) (proof : base_check.Proof) :
    Result (core.result.Result Transcript base_check.Refusal) := do
  let started ← base_check.start step hash shape batch root proof.mask_root proof.mask_target
  thenResult started fun (t, lambda) => do
    let (positions, ending) ← base_check.positions step hash t shape proof.message.deref proof.pads.deref
    thenResult positions fun indices =>
      finishNative step hash dataKeys maskKeys shape root batch proof lambda indices ending

theorem verify_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape) (root : RustDigest)
    (batch : base_check.Batch) (proof : base_check.Proof) :
    base_check.verify step hash dataKeys maskKeys shape root batch proof =
      verifyNative step hash dataKeys maskKeys shape root batch proof := by
  simp only [base_check.verify, verifyNative, finishNative, ← try_result_eq]
  congr 1
  funext started
  congr 1
  funext branch
  cases branch with
  | Continue pair =>
    rcases pair with ⟨t, lambda⟩
    simp only [uncurry_apply_pair]
    congr 1
    funext sampled
    rcases sampled with ⟨positions, ending⟩
    simp only [uncurry_apply_pair]
    congr 1
    funext sampledBranch
    cases sampledBranch with
    | Break residual => rfl
    | Continue indices =>
      dsimp only
      congr 12
      funext product
      congr 1
      funext expected
      congr 1
      funext target
      congr 1
      funext differs
      cases differs <;> simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext domain
      cases domain with
      | none => rfl
      | some domain =>
        dsimp only
        all_goals congr 1
        all_goals funext checked
        all_goals congr 1
        all_goals funext checkedBranch
        all_goals cases checkedBranch <;> rfl
  | Break residual => rfl

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.try_result_eq
#print axioms SlotVerify.TowerBase.verify_normalized
