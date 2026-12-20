import TowerBaseColumnWords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open SlotIrEval (slice_read next_index)
open CpuMerkleAuthenticate (RustDigest)

def checkList {A : Type} (f : A → Option Unit) : List A → Option Unit
  | [] => some ()
  | x :: xs => do let _ ← f x; checkList f xs

theorem checkList_mapM {A : Type} (f : A → Option Unit) (xs : List A) :
    checkList f xs = (xs.mapM f).map (fun _ => ()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [checkList, List.mapM_cons, ih]
    cases first : f x <;> cases rest : xs.mapM f <;> rfl

theorem columns_loop_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape) (domain : Usize)
    (root : RustDigest) (proof : base_check.Proof) (lambda : field.Fp2)
    (positions : Slice Usize) (sameLength : positions.length = proof.columns.length)
    (model : Usize × base_check.Opened → Option Unit)
    (oneColumn : ∀ wanted column, ∃ out,
      base_check.check_column step hash dataKeys maskKeys shape domain root proof lambda wanted column = ok out ∧
      observe id out = model (wanted, column)) (remaining : Nat) :
    ∀ i : Usize, i.val + remaining = positions.length → ∃ out,
      base_check.check_columns_loop step hash dataKeys maskKeys shape domain root
        proof.mask_root proof.mask_target proof.message proof.pads proof.columns lambda positions i = ok out ∧
      observe id out = checkList model ((positions.val.zip proof.columns.val).drop i.val) := by
  induction remaining with
  | zero =>
    intro i ending
    have stop : ¬ i < positions.len := by change ¬ i.val < positions.length; omega
    have empty : (positions.val.zip proof.columns.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      simp only [List.length_zip]
      change min positions.length proof.columns.length ≤ i.val
      omega
    have bodyRun : base_check.check_columns_loop.body step hash dataKeys maskKeys shape domain root
        proof.mask_root proof.mask_target proof.message proof.pads proof.columns lambda positions i =
        ok (done (.Ok ())) := by
      simp only [base_check.check_columns_loop.body, stop, ↓reduceIte]
    refine ⟨.Ok (), ?_, ?_⟩
    · rw [base_check.check_columns_loop, loop]
      simp only [bodyRun, bind_ok]
    · rw [empty]; rfl
  | succ remaining ih =>
    intro i ending
    have inside : i.val < positions.length := by omega
    have columnInside : i.val < proof.columns.length := by omega
    have pairInside : i.val < (positions.val.zip proof.columns.val).length := by
      simp only [List.length_zip]
      exact Nat.lt_min.mpr ⟨inside, columnInside⟩
    obtain ⟨next, increment, moved⟩ := next_index i positions.length inside positions.length_ineq
    obtain ⟨out, columnRun, columnModel⟩ := oneColumn positions.val[i.val] proof.columns.val[i.val]
    have more : i < positions.len := inside
    cases out with
    | Err reason =>
      have bodyRun : base_check.check_columns_loop.body step hash dataKeys maskKeys shape domain root
          proof.mask_root proof.mask_target proof.message proof.pads proof.columns lambda positions i =
          ok (done (.Err reason)) := by
        simp only [base_check.check_columns_loop.body, more, ↓reduceIte,
          slice_read positions i inside, vector_read proof.columns i columnInside, bind_ok]
        rw [columnRun]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨.Err reason, ?_, ?_⟩
      · rw [base_check.check_columns_loop, loop]
        simp only [bodyRun, bind_ok]
      · rw [List.drop_eq_getElem_cons pairInside, checkList, List.getElem_zip, ← columnModel]
        rfl
    | Ok acceptedUnit =>
      cases acceptedUnit
      have bodyRun : base_check.check_columns_loop.body step hash dataKeys maskKeys shape domain root
          proof.mask_root proof.mask_target proof.message proof.pads proof.columns lambda positions i =
          ok (cont next) := by
        simp only [base_check.check_columns_loop.body, more, ↓reduceIte,
          slice_read positions i inside, vector_read proof.columns i columnInside, bind_ok]
        rw [columnRun]
        simp [core.result.Result.Insts.CoreOpsTry.branch, increment]
      obtain ⟨final, restRun, restModel⟩ := ih next (by omega)
      refine ⟨final, ?_, ?_⟩
      · rw [base_check.check_columns_loop, loop]
        simp only [bodyRun, bind_ok]
        exact restRun
      · rw [List.drop_eq_getElem_cons pairInside, checkList, List.getElem_zip, ← columnModel]
        simpa only [observe, id_eq, Bind.bind, Option.bind, moved] using restModel

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.checkList_mapM
#print axioms SlotVerify.TowerBase.columns_loop_refines
