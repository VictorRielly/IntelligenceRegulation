import TowerFirstBatDef

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 38000
set_option maxRecDepth 128

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Tr Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp WTerm Batch generatorWeights eqW addTerms addPrefix maskTargetAdd)
open SlotVerify (modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerTerm.keyFits from TowerTermRun

theorem suffix_exec (wire : first_bat.BatchGeometry) (cells : Usize) (eps : field.Fp2)
    (point : Slice field.Fp2) (terms : Slice batch_claims.WeightedClaimTerm) (drawn : first_batch.Draws)
    (ending : Transcript) (allow : Bool) (message : Vec field.Fp2) (sections : first_batch.DirectSections)
    (initial : Vec field.Fp2) (updated : Slice field.Fp2)
    (nativeMsg : first_bat.forward_message drawn.samples.deref wire = ok (.Ok message))
    (nativeSections : first_batch.direct_sections drawn.samples.deref wire.source_width wire.source_pad
      wire.mask_words wire.code_log wire.max_log = ok (.Ok sections))
    (nativeAppend : first_batch.append_sections message sections cells = ok (.Ok initial))
    (nativeUpdate : outgoing_weights.apply_first_batch_targets initial.slice wire.source_width wire.source_pad
      point terms drawn.scalar eps = ok (.Ok (), updated)) :
    first_bat.finish_after_draws wire cells eps point terms drawn ending allow =
      ok (.Ok ⟨wire.next_rows, wire.next_width, ⟨updated⟩, drawn.target, ending, allow⟩) := by
  have messageBranch : core.result.Result.Insts.CoreOpsTry.branch
      (.Ok message : core.result.Result (Vec field.Fp2) first_bat.Refusal) = ok (.Continue message) := rfl
  simp only [first_bat.finish_after_draws, nativeMsg, bind_ok, messageBranch, nativeSections,
    nativeAppend, lift, Vec.deref_mut]
  change (do
    let r ← outgoing_weights.apply_first_batch_targets initial.slice wire.source_width wire.source_pad
      point terms drawn.scalar eps
    match r.1 with
    | .Ok _ => ok (core.result.Result.Ok
        (⟨wire.next_rows, wire.next_width, ⟨r.2⟩, drawn.target, ending, allow⟩ : first_bat.OutgoingBatch))
    | .Err _ => ok (core.result.Result.Err first_bat.Refusal.Terms)) = _
  simp only [nativeUpdate, bind_ok, bind_tc_ok]


#print axioms suffix_exec

end TowerBatch
