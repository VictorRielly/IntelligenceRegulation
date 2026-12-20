import ClaimComposition
import ClaimBatchNative

set_option autoImplicit false

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn)
open SlotVerify (HashAgrees modelTr)

/-- The installed bind-and-batch prefix, including source-audit and key refusals. -/
theorem native_installed_claim_bind {E : Type} (ops : StepHash E) (hash : E) (H : HIn → Dig)
    (agrees : HashAgrees ops hash H) (outer : Transcript)
    (openingKey aRoot hRoot : Array U8 32#usize)
    (a h : Slice batch_claims.SourceClaim) (placed : InstalledClaimInputs a h)
    (room : outer.counter.val + 156 ≤ U64.max) :
    (do let r ← batch_claims.bind_claims ops hash outer openingKey aRoot hRoot shieldALayout shieldHLayout a h true
        ok (observeNativeBind r)) =
      ok (modelInstalledBind H (toExecDig openingKey) (modelTr outer) (toExecDig aRoot) (toExecDig hRoot) a h) :=
  native_installed_claim_bind_from_batch ops hash H agrees outer openingKey aRoot hRoot a h placed room
    (fun aDraws hDraws ac hc => native_installed_batch a h aDraws hDraws true placed ac hc)

end ClaimBind

#print axioms ClaimBind.native_installed_claim_bind
