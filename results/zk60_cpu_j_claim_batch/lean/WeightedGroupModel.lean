import ClaimWeightStep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000
set_option maxRecDepth 1536

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 P64)
open ZK60.B6b.TowerExec (canon)
open SlotIrEval (toWord fromWord toWord_fromWord)
open alloc.vec (Vec)

theorem group_after_claim (old updated : batch_claims.ClaimBatch)
    (first : OrderedPublication) (tail : List OrderedPublication)
    (policy : updated.allow_zero = old.allow_zero)
    (valid : publicationValid old.allow_zero first = true)
    (target : toWord updated.target = addWeightedValue (toWord old.target) first)
    (terms : updated.terms.val.map nativeTermValue = old.terms.val.map nativeTermValue ++ publicationTerms first) :
    groupValue updated tail = groupValue old (first :: tail) := by
  unfold groupValue
  rw [policy, List.all_cons, valid, Bool.true_and]
  split
  · rw [List.foldl_cons, List.flatMap_cons, target, terms, List.append_assoc]
  · rfl

end ClaimBind

#print axioms ClaimBind.group_after_claim
