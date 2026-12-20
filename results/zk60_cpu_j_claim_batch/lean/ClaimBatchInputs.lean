import ClaimAuditExec
import ClaimGeometry
import ClaimWeightStep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6144

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (BlockSrc WTerm claimBatch claimTerms WTerm.ok guard_some_iff)
open SlotIrEval (toWord)
open alloc.vec (Vec)

structure InstalledClaimInputs (a h : Slice batch_claims.SourceClaim) : Prop where
  aCount : a.length = 111
  hCount : h.length = 45
  aFits : ∀ c ∈ a.val, ∀ t ∈ c.terms.val, termFits 0#usize t
  hFits : ∀ c ∈ h.val, ∀ t ∈ c.terms.val, termFits shieldALayout.rows t
  pointSize : ∀ c ∈ a.val ++ h.val, ∀ t ∈ c.terms.val, ∀ pts, t.point = some pts →
    pts.length = t.log.val
  bufferFits : (a.val.map (fun c => c.terms.length)).sum + (h.val.map (fun c => c.terms.length)).sum ≤ Usize.max

def batchObservation (r : core.result.Result batch_claims.ClaimBatch batch_claims.ClaimRefusal) :
    Option (Fp2 × List WeightedTerm) :=
  match r with
  | .Err _ => none
  | .Ok b => some (toWord b.target, b.terms.val.map nativeTermValue)

def preparedSource (a h : Slice batch_claims.SourceClaim) : BlockSrc :=
  ⟨a.val.map evaluateClaim, h.val.map evaluateClaim,
    auditPass (auditSpecification shieldALayout false a.val) &&
      auditPass (auditSpecification shieldHLayout true h.val)⟩

def modelBatch (a h : Slice batch_claims.SourceClaim) (allowZero : Bool) (weights : List Fp2) :
    Option (Fp2 × List WeightedTerm) := do
  let src := preparedSource a h
  guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true)
  (claimBatch 7 1048576 allowZero [(0, src.a), (36, src.h)] weights).map
    (fun (target, terms) => (target, terms.map weightedTermValue))

end ClaimBind
