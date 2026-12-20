import ClaimBatchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 2048

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (BlockSrc WTerm claimBatch claimTerms WTerm.ok guard_some_iff)
open SlotIrEval (toWord)
open alloc.vec (Vec)

def emptyBatch (allowZero : Bool) : batch_claims.ClaimBatch :=
  ⟨128#usize, 1048576#usize, 7#usize, field.Fp2.ZERO, Vec.new _, allowZero⟩

theorem no_empty_batch (a h : Slice batch_claims.SourceClaim) (placed : InstalledClaimInputs a h) :
    a.val ≠ [] ∧ h.val ≠ [] := by
  have al := placed.aCount
  have hl := placed.hCount
  exact ⟨fun e => by simp [Slice.length, e] at al, fun e => by simp [Slice.length, e] at hl⟩

theorem installed_batch_path (a h : Slice batch_claims.SourceClaim) (aDraws hDraws : Slice field.Fp2)
    (allowZero : Bool) (placed : InstalledClaimInputs a h)
    (aAudit : batch_claims.audit_claims shieldALayout a false = ok (.Ok ()))
    (hAudit : batch_claims.audit_claims shieldHLayout h true = ok (.Ok ())) :
    batch_claims.from_weighted shieldALayout shieldHLayout a h aDraws hDraws allowZero = (do
      let (aResult, midway) ← batch_claims.weighted_claims (emptyBatch allowZero) shieldALayout 0#usize a aDraws
      let first ← core.result.Result.Insts.CoreOpsTry.branch aResult
      match first with
      | .Continue _ =>
        let (hResult, ending) ← batch_claims.weighted_claims midway shieldHLayout shieldALayout.rows h hDraws
        let second ← core.result.Result.Insts.CoreOpsTry.branch hResult
        match second with
        | .Continue _ => ok (core.result.Result.Ok ending)
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual batch_claims.ClaimBatch
            (core.convert.FromSame batch_claims.ClaimRefusal) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual batch_claims.ClaimBatch
          (core.convert.FromSame batch_claims.ClaimRefusal) residual) := by
  obtain ⟨aExists, hExists⟩ := no_empty_batch a h placed
  have aNotEmpty : core.slice.Slice.is_empty a = ok false := by simp [core.slice.Slice.is_empty, aExists]
  have hNotEmpty : core.slice.Slice.is_empty h = ok false := by simp [core.slice.Slice.is_empty, hExists]
  have widthShift : (20#u32).val < Usize.numBits := by
    rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel
  obtain ⟨w, shift, wVal⟩ := weighted_span 20#u32 widthShift
  have wide : shieldALayout.width_log = 20#u32 := rfl
  have runWidth : (1#usize : Usize) <<< shieldALayout.width_log = ok 1048576#usize := by
    rw [wide, shift]
    congr 1
    exact UScalar.eq_of_val_eq wVal
  have roundCount : UScalar.cast .Usize 7#u32 = 7#usize := by scalar_tac
  obtain ⟨twice, product, twiceVal⟩ := SlotVerify.spec_success
    (Usize.mul_spec (x := 2#usize) (y := 7#usize) (by scalar_tac))
  have twiceExact : twice = 14#usize := UScalar.eq_of_val_eq twiceVal
  subst twice
  obtain ⟨guard, sum, guardVal⟩ := SlotVerify.spec_success
    (Usize.add_spec (x := 1#usize) (y := 14#usize) (by scalar_tac))
  have guardExact : guard = 15#usize := UScalar.eq_of_val_eq guardVal
  subst guard
  have inside : ¬1048576#usize < 15#usize := by scalar_tac
  simp only [batch_claims.from_weighted, aNotEmpty, hNotEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte,
    aAudit, hAudit, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or_some,
    installed_rows_checked, installed_extent_checked, installed_rounds_checked, installed_capacity_checked,
    roundCount, runWidth, product, sum, inside, core.option.Option.is_none, Option.isNone, lift, emptyBatch]
  rfl

end ClaimBind

#print axioms ClaimBind.installed_batch_path
