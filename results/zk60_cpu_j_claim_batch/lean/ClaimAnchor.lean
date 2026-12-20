import SlotVerifyBytes
import ClaimBindModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr ascii startMsg le64)
open D102.TranscriptBridge (toExecBytes u64_to_le_bytes_eq toExecDig_toList)
open SlotVerify (modelTr nativeTr HashAgrees absorb_refines)

private abbrev DigestArray := Array U8 32#usize

private def openingMessage : Array U8 39#usize := Array.make _ [
  104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8,
  118#u8, 49#u8, 47#u8, 98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8,
  117#u8, 114#u8, 99#u8, 101#u8, 45#u8, 98#u8, 97#u8, 116#u8, 45#u8,
  111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8, 97#u8, 110#u8, 99#u8,
  104#u8, 111#u8, 114#u8]

private def profileLabel : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  112#u8, 114#u8, 111#u8, 102#u8, 105#u8, 108#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8]

private def stateLabel : Array U8 15#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8,
  45#u8, 115#u8, 116#u8, 97#u8, 116#u8, 101#u8]

private def counterLabel : Array U8 17#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  99#u8, 111#u8, 117#u8, 110#u8, 116#u8, 101#u8, 114#u8]

theorem native_source_anchor {E : Type} (ops : StepHash E) (hash : E)
    (H : HIn → Dig) (agrees : HashAgrees ops hash H)
    (openingKey profileKey : DigestArray) (t : Transcript) :
    batch_claims.source_anchor ops hash openingKey profileKey t =
      ok (ofExecDig (sourceAnchor H (toExecDig openingKey) (toExecDig profileKey) (modelTr t))) := by
  obtain ⟨digest, computed, exactDigest⟩ := agrees (some openingKey) openingMessage.to_slice
  let parent : Transcript := ⟨digest, 0#u64, some openingKey⟩
  have msg : toExecBytes openingMessage.val = startMsg (ascii "b6b-source-bat-outer-anchor") := by
    decide +kernel
  have parentView : modelTr parent = Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") (toExecDig openingKey) := by
    simp [parent, modelTr, Tr.newTagged, Tr.newKeyed, exactDigest, Array.val_to_slice, msg]
  have keyBytes : toExecBytes profileLabel.val = ascii "b6b-outer-profile-key" := by decide +kernel
  have dataBytes : toExecBytes stateLabel.val = ascii "b6b-outer-state" := by decide +kernel
  have ctrBytes : toExecBytes counterLabel.val = ascii "b6b-outer-counter" := by decide +kernel
  let keyed := (modelTr parent).absorb H (ascii "b6b-outer-profile-key") (toExecDig profileKey).toList
  have withProfile : Transcript.absorb ops parent hash profileLabel.to_slice profileKey.to_slice =
      ok (nativeTr keyed) := by
    simpa only [keyed, Array.val_to_slice, keyBytes, toExecDig_toList] using
      absorb_refines ops hash H agrees parent profileLabel.to_slice profileKey.to_slice (by simp; scalar_tac)
  have encodedState : (modelTr t).state.toList = toExecBytes t.state.val := toExecDig_toList t.state
  let stated := keyed.absorb H (ascii "b6b-outer-state") (modelTr t).state.toList
  have withState : Transcript.absorb ops (nativeTr keyed) hash stateLabel.to_slice t.state.to_slice =
      ok (nativeTr stated) := by
    simpa only [stated, SlotVerify.modelTr_nativeTr, Array.val_to_slice, dataBytes, encodedState] using
      absorb_refines ops hash H agrees (nativeTr keyed) stateLabel.to_slice t.state.to_slice (by simp; scalar_tac)
  let counter := (core.num.U64.to_le_bytes t.counter).to_slice
  have encodedCounter : toExecBytes (core.num.U64.to_le_bytes t.counter).val = le64 (modelTr t).counter :=
    u64_to_le_bytes_eq t.counter
  let anchored := stated.absorbU64 H (ascii "b6b-outer-counter") (modelTr t).counter
  have withCount : Transcript.absorb ops (nativeTr stated) hash counterLabel.to_slice counter =
      ok (nativeTr anchored) := by
    simpa only [anchored, SlotVerify.modelTr_nativeTr, Array.val_to_slice, ctrBytes, Tr.absorbU64,
      counter, encodedCounter] using
      absorb_refines ops hash H agrees (nativeTr stated) counterLabel.to_slice counter (by simp [counter]; scalar_tac)
  unfold batch_claims.source_anchor
  simp only [lift, bind_ok]
  change (do
    let d ← ops.digest hash (some openingKey) openingMessage.to_slice
    let p ← Transcript.absorb ops ⟨d, 0#u64, some openingKey⟩ hash profileLabel.to_slice profileKey.to_slice
    let q ← Transcript.absorb ops p hash stateLabel.to_slice t.state.to_slice
    let final ← Transcript.absorb ops q hash counterLabel.to_slice counter
    ok final.state) = _
  simp only [computed, bind_tc_ok, show (⟨digest, 0#u64, some openingKey⟩ : Transcript) = parent from rfl,
    withProfile, withState, withCount, Result.ok.injEq]
  change ofExecDig anchored.state = ofExecDig (sourceAnchor H (toExecDig openingKey) (toExecDig profileKey) (modelTr t))
  simp only [anchored, stated, keyed, parentView, sourceAnchor]

end ClaimBind

#print axioms ClaimBind.native_source_anchor
