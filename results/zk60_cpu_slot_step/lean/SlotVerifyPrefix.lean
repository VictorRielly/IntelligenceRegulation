import SlotVerifyChallenge
import SlotVerifyClaims
import SlotVerifyRoundCheck

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Slot (SlotDefW SlotProofW SlotOutW SlotErr slotT1 slotC slotVerifyW pbSlot privCount)
open SlotIrEval (toWord fromWord toWord_fromWord modelIr)
open D102.TranscriptBridge (toExecBytes u64_to_le_bytes_eq)

def modelSlot (d : Slot) : SlotDefW :=
  ⟨d.ordinal.val, d.main_rounds.val, d.extension_rounds.val, d.degree.val, d.tables.val.map modelTable,
    d.hosted.val.map modelHosted, modelIr d.ir⟩

def modelProof (p : Proof) : SlotProofW :=
  ⟨toWord p.scalar, p.rounds.val.map (fun row => row.val.map toWord), p.terminals.val.map toWord⟩

def modelOut (o : Verified) : SlotOutW :=
  ⟨toWord o.c, toWord o.claimed, toWord o.final_claim, o.challenges.val.map toWord,
    o.table_values.val.map toWord, toWord o.polynomial, toWord o.mask_value⟩

def modelSlotRefusal : SlotRefusal → SlotErr
  | .ZeroC => .cZero
  | .TerminalCount => .termCount
  | .Sumcheck refusal => .sc (modelRefusal refusal)
  | .DegenerateExtension => .degenerate

def modelResult : core.result.Result Verified SlotRefusal → Except SlotErr SlotOutW
  | .Ok verified => .ok (modelOut verified)
  | .Err refusal => .error (modelSlotRefusal refusal)

def slotLabel : Slice Std.U8 :=
  (Array.make 7#usize [112#u8, 98#u8, 45#u8, 115#u8, 108#u8, 111#u8, 116#u8]).to_slice

private theorem slotLabel_exact : toExecBytes slotLabel.val = pbSlot := by decide

private theorem unpack_pair {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem ordinalWord (s : Std.U64) : UInt64.ofBitVec s.bv = UInt64.ofNat s.val := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt s.bv.isLt).symm

theorem absorb_slot_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (d : Slot) :
    slot_ir_eval.Transcript.absorb step t hash slotLabel (core.num.U64.to_le_bytes d.ordinal).to_slice =
      ok (nativeTr (slotT1 H (modelSlot d) (modelTr t))) := by
  have labelLen : slotLabel.length = 7 := Array.length_to_slice _
  have dataLen : (core.num.U64.to_le_bytes d.ordinal).to_slice.length = 8 := Array.length_to_slice _
  have bound : 63 ≤ Usize.max := by scalar_tac
  rw [absorb_refines step hash H agrees t slotLabel _ (by omega)]
  simp only [slotLabel_exact, Array.val_to_slice, u64_to_le_bytes_eq, ordinalWord, slotT1, modelSlot,
    ZK60.Exec.Tr.absorbU64]

end SlotVerify
