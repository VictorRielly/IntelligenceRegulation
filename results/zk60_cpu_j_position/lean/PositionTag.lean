import PositionBytes

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Position

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block (posTag)
open D102.TranscriptBridge (toExecDig_toList)

theorem tag_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (room : t.counter.val + 2 ≤ U64.max) :
    ∃ actual, position.tag step hash t = ok actual ∧ toExecDig actual = posTag H (modelTr t) := by
  let first := (modelTr t).challengeFp2 H
  let second := first.2.challengeFp2 H
  have firstRoom : (modelTr t).counter.toNat < U64.max := by simp; omega
  have firstCount : first.2.counter.toNat = t.counter.val + 1 := by
    simpa only [first, Header.model_counter] using Header.next_counter H (modelTr t) firstRoom
  have secondRoom : first.2.counter.toNat < U64.max := by omega
  have ar := challenge_refines step hash H agrees t (by omega)
  have br := challenge_refines step hash H agrees (nativeTr first.2) (by simpa using secondRoom)
  simp only [modelTr_nativeTr] at br
  change Transcript.challenge_fp2 step t hash = ok (SlotIrEval.fromWord first.1, nativeTr first.2) at ar
  change Transcript.challenge_fp2 step (nativeTr first.2) hash =
    ok (SlotIrEval.fromWord second.1, nativeTr second.2) at br
  obtain ⟨actual, packed, bytes⟩ := pack_refines (SlotIrEval.fromWord first.1) (SlotIrEval.fromWord second.1)
  refine ⟨actual, ?_, ?_⟩
  · change Std.bind (Transcript.challenge_fp2 step t hash) (fun a =>
      Std.bind (Transcript.challenge_fp2 step a.2 hash) (fun b => position.pack a.1 b.1)) = ok actual
    rw [ar, bind_ok]
    change Std.bind (Transcript.challenge_fp2 step (nativeTr first.2) hash)
      (fun b => position.pack (SlotIrEval.fromWord first.1) b.1) = ok actual
    rw [br, bind_ok]
    exact packed
  · apply Subtype.ext
    change (toExecDig actual).toList = (posTag H (modelTr t)).toList
    rw [toExecDig_toList]
    change D102.TranscriptBridge.toExecBytes actual.val = first.1.toBytes ++ second.1.toBytes
    simpa only [SlotIrEval.toWord_fromWord] using bytes

end SlotVerify.Position

#print axioms SlotVerify.Position.tag_refines
