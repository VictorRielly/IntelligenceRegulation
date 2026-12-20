import SourcePointFree
import SourceTermList
import ClaimAuditExec
import ZK60Formal.JBlockVerify

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.J.Blk (balanceOk)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open SlotVerify.Accumulate (modelClaim modelPart)
open SlotIrEval (toWord)
open private wordZero from ClaimAuditExec
open private dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

def checkBalance (balance : accumulator.Claim) : Result Bool := do
  let nonzero ← core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 balance.value field.Fp2.ZERO
  if nonzero then ok false else source_prepare.point_free (alloc.vec.Vec.deref balance.parts)

/-- The two initial H balance checks are exactly the ones in the installed tower entry. -/
theorem native_balance_check (balance : accumulator.Claim) :
    checkBalance balance = ok (balanceOk (modelClaim balance)) := by
  unfold checkBalance
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, SlotVerify.eq_run,
    wordZero]
  by_cases zero : toWord balance.value = Fp2.zero
  · simpa [zero, balanceOk, modelClaim, alloc.vec.Vec.deref] using native_point_free (alloc.vec.Vec.deref balance.parts)
  · simp [zero, balanceOk, modelClaim]

/-- Once its value and points are checked, the last H claim contributes only data terms. -/
theorem native_balance_terms (g : SourceLayout) (layout : batch_claims.ClaimLayout)
    (geometry : LayoutView g layout) (balance : accumulator.Claim)
    (room : balance.parts.val.length * g.messageWords ≤ Usize.max) :
    ∃ result, source_prepare.collect_terms layout (alloc.vec.Vec.deref balance.parts)
        (alloc.vec.Vec.len balance.parts) false = ok result ∧
      observeDataPart result = (do
        guard ((modelClaim balance).parts ≠ [])
        let terms ← (modelClaim balance).parts.mapM (fun part => dataPart g part false)
        some terms.flatten) := by
  let parts := alloc.vec.Vec.deref balance.parts
  let count := alloc.vec.Vec.len balance.parts
  have size : parts.val.length = count.val := by simp [parts, count, alloc.vec.Vec.deref]
  obtain ⟨result, ran, view⟩ := native_collect_terms_result g layout geometry parts count false size.ge room
  have full : parts.val.take count.val = balance.parts.val := by
    simp [parts, count, alloc.vec.Vec.deref]
  have modeled : ((modelClaim balance).parts.mapM (fun part => dataPart g part false)) =
      balance.parts.val.mapM (fun part => dataPart g (modelPart part) false) := by
    rw [modelClaim, List.mapM_map]
    rfl
  refine ⟨result, ran, ?_⟩
  rw [view, full, modeled]
  cases terms : balance.parts.val with
  | nil => simp [modelClaim, count, terms, guard, Option.bind_eq_bind]
  | cons head tail =>
    simp [modelClaim, count, terms, guard, collectModel, Option.bind_eq_bind]
    cases dataPart g (modelPart head) false <;>
      cases tail.mapM (fun part => dataPart g (modelPart part) false) <;> rfl

end ClaimSource

#print axioms ClaimSource.native_balance_check
#print axioms ClaimSource.native_balance_terms
