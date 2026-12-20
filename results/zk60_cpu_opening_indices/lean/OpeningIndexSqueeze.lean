import HeaderDraws

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.OpeningIndex

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open D102.TranscriptBridge (ofExecDig_toExecDig)
open private squeeze_input from SlotVerifyChallenge

theorem squeeze_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (room : t.counter.val < U64.max) :
    opening_indices.squeeze step t hash =
      ok (ofExecDig ((modelTr t).squeeze H).1, nativeTr ((modelTr t).squeeze H).2) := by
  obtain ⟨first, second, last, rFirst, rSecond, rLast, message⟩ := squeeze_input t (by scalar_tac)
  obtain ⟨ctr, advance, ctrVal⟩ := SlotIrEval.spec_success
    (U64.add_spec (x := t.counter) (y := 1#u64) (by scalar_tac))
  obtain ⟨digest, runHash, digestModel⟩ := agrees t.key last.deref
  rw [message] at digestModel
  have countEq : (⟨((modelTr t).counter + 1).toBitVec⟩ : Std.U64) = ctr := by
    apply D102.FieldBridge.uscalar_eq_of_bv
    apply BitVec.eq_of_toNat_eq
    change (((modelTr t).counter + 1).toBitVec).toNat = ctr.val
    rw [UInt64.toNat_toBitVec, UInt64.toNat_add]
    change (t.counter.val + 1) % 2 ^ 64 = ctr.val
    rw [Nat.mod_eq_of_lt (by scalar_tac), ctrVal]
    rfl
  have modelState : toExecDig digest = ((modelTr t).squeeze H).1 := digestModel
  have digestNative : ofExecDig (((modelTr t).squeeze H).1) = digest := by
    rw [← modelState, ofExecDig_toExecDig]
  have next : nativeTr ((modelTr t).squeeze H).2 = { t with state := digest, counter := ctr } := by
    rcases t with ⟨state, counter, key⟩
    simp only [Tr.squeeze, modelTr] at digestNative countEq
    simp only [Tr.squeeze, modelTr, nativeTr, digestNative, countEq, Option.map_map]
    cases key <;> simp
  unfold opening_indices.squeeze
  simp only [lift, bind_ok]
  rw [rFirst, bind_ok, rSecond, bind_ok, rLast, bind_ok, advance, bind_ok, runHash, bind_ok,
    digestNative, next]

theorem squeeze_counter (H : HIn → Dig) (t : Transcript) (room : t.counter.val < U64.max) :
    (nativeTr ((modelTr t).squeeze H).2).counter.val = t.counter.val + 1 := by
  simpa only [Tr.challengeFp2, Header.native_counter, Header.model_counter] using
    Header.next_counter H (modelTr t) (by simpa using room)

end SlotVerify.OpeningIndex

#print axioms SlotVerify.OpeningIndex.squeeze_refines
#print axioms SlotVerify.OpeningIndex.squeeze_counter
