import FrontierPayloadModel
import FrontierPayloadHash

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open FrontierRead (observe message digest_refines digest_refused)
open D102.TranscriptBridge (toExecBytes toExecBytes_length)

theorem slice_empty_refines (wire : Slice U8) :
    core.slice.Slice.is_empty wire = ok (toExecBytes wire.val).isEmpty := by
  cases values : wire.val with
  | nil => simp [core.slice.Slice.is_empty, Slice.length, values, toExecBytes]
  | cons a rest => simp [core.slice.Slice.is_empty, Slice.length, values, toExecBytes]

theorem leaf_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (key : Option NativeDigest)
    (rows : Usize) (payload : Slice U8) :
    ∃ out, frontier_payload.leaf step hash key rows payload = ok out ∧
      observe toExecDig out = payloadModel H (key.map toExecDig) rows.val (toExecBytes payload.val) := by
  obtain ⟨can, canRun, canSeen⟩ := canonical_loop_refines rows rows.val payload 0#usize (by simp)
  change frontier_payload.canonical_words payload rows = ok can at canRun
  cases can with
  | Err e =>
    refine ⟨.Err e, ?_, ?_⟩
    · simp only [frontier_payload.leaf, canRun, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · simp only [observe] at canSeen
      simp only [payloadModel, ← canSeen, Bind.bind, Except.bind, observe]
  | Ok afterWords =>
    obtain ⟨decoded, digestRun, digestSeen⟩ := digest_refines afterWords
    cases decoded with
    | Err e =>
      refine ⟨.Err e, ?_, ?_⟩
      · simp only [frontier_payload.leaf, canRun, digestRun, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · simp only [observe] at canSeen digestSeen
        simp only [payloadModel, ← canSeen, Bind.bind, Except.bind, ← digestSeen, observe]
    | Ok pair =>
      rcases pair with ⟨salt, ending⟩
      have present : 32 ≤ afterWords.length := by
        by_contra short
        have refused := digest_refused afterWords (by omega)
        have impossible := Result.ok_injective (digestRun.symm.trans refused)
        cases impossible
      have consumed := canonical_words_consumes payload afterWords rows canRun
      have remainingLength := congrArg List.length consumed.1
      simp only [toExecBytes_length, List.length_drop] at remainingLength
      change afterWords.length = payload.length - 8 * rows.val at remainingLength
      have fits : 32 + 8 * rows.val ≤ payload.length := by omega
      cases empty : (toExecBytes ending.val).isEmpty with
      | false =>
        refine ⟨.Err .PayloadExtent, ?_, ?_⟩
        · simp only [frontier_payload.leaf, canRun, digestRun, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
            slice_empty_refines, empty, Bool.false_eq_true, ↓reduceIte]
        · simp only [observe] at canSeen digestSeen
          simp only [payloadModel, ← canSeen, Bind.bind, Except.bind, ← digestSeen,
            empty, Bool.false_eq_true, ↓reduceIte, observe, message]
      | true =>
        obtain ⟨width, words, input, digest, widthRun, wordsRun, inputRun, hashRun, hashValue⟩ :=
          leaf_hash_steps step hash H agrees key rows payload salt fits
        refine ⟨.Ok digest, ?_, ?_⟩
        · simp only [frontier_payload.leaf, canRun, digestRun, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
            slice_empty_refines, empty, ↓reduceIte, widthRun, wordsRun, inputRun, hashRun]
        · simp only [observe] at canSeen digestSeen
          simp only [payloadModel, ← canSeen, Bind.bind, Except.bind, ← digestSeen,
            empty, ↓reduceIte, observe, hashValue]

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.slice_empty_refines
#print axioms SlotVerify.FrontierPayload.leaf_refines
