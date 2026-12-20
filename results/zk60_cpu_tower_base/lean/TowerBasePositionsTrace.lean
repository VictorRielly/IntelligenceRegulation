import TowerBaseStartTrace

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.Exec (HIn Dig Tr Fp2 ascii)
open private nat_isPowerOfTwo_eq_isPow2 from TranscriptBridge

def positionsState (H : HIn → Dig) (t : Tr) (message pads : List Fp2) : Tr :=
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") message
  t.absorbFp2 H (ascii "b6b-base-masked-pads") pads

def positionsTail {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (shape : base_check.Shape) (t : Transcript) (message pads : Slice field.Fp2)
    (domain : Usize) : Result (alloc.vec.Vec Usize × Transcript) := do
  let t ← Transcript.absorb_fp2 step t hash Labels.message message
  let t ← Transcript.absorb_fp2 step t hash Labels.pads pads
  opening_indices.indices step t hash shape.checks domain

theorem domain_power (domain : Usize) (codeLog : Nat) (size : domain.val = 2^codeLog) :
    ZK60.Exec.isPow2 domain.val = true := by
  rw [size, ← nat_isPowerOfTwo_eq_isPow2]
  exact decide_eq_true ⟨codeLog, rfl⟩

theorem positions_tail_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (shape : base_check.Shape)
    (t : Transcript) (message pads : Slice field.Fp2) (domain : Usize)
    (size : domain.val = 2^shape.code_log.val)
    (messageFit : 32 + 8 + Labels.message.length + 8 + 16 * message.length ≤ Usize.max)
    (padsFit : 32 + 8 + Labels.pads.length + 8 + 16 * pads.length ≤ Usize.max)
    (room : t.counter.val + (shape.checks.val + 3) / 4 ≤ U64.max) :
    ∃ (out : alloc.vec.Vec Usize) (indices : List Nat) (ending : Tr),
      positionsTail step hash shape t message pads domain = ok (out, nativeTr ending) ∧
      (positionsState H (modelTr t) (message.val.map toWord) (pads.val.map toWord)).challengeIndices
        H shape.checks.val (2^shape.code_log.val) = some (indices, ending) ∧
      out.val.map UScalar.val = indices ∧ out.length = shape.checks.val ∧
      ending.counter.toNat = t.counter.val + (shape.checks.val + 3) / 4 := by
  let state := positionsState H (modelTr t) (message.val.map toWord) (pads.val.map toWord)
  have count : (nativeTr state).counter.val = t.counter.val := rfl
  have newRoom : (nativeTr state).counter.val + (shape.checks.val + 3) / 4 ≤ U64.max := by
    rw [count]
    exact room
  obtain ⟨out, indices, ending, modelRun, run, values, length, counter⟩ :=
    OpeningIndex.indices_refines step hash H agrees (nativeTr state) shape.checks domain
      (domain_power domain shape.code_log.val size) newRoom
  refine ⟨out, indices, ending, ?_, ?_, values, length, ?_⟩
  · rw [positionsTail, absorb_fp2_refines step hash H agrees _ _ _ messageFit, bind_ok,
      absorb_fp2_refines step hash H agrees _ _ _ padsFit, bind_ok]
    simpa only [state, positionsState, modelTr_nativeTr, Labels.message_view, Labels.pads_view]
      using run
  · simpa only [modelTr_nativeTr, size, state] using modelRun
  · simpa only [count] using counter

theorem configured_buffer_fits (bits : System.Platform.numBits = 64) (shape : base_check.Shape)
    (width : shape.width.val ≤ 2^32) (padWidth : shape.pads.val ≤ 2^32)
    (message pads : Slice field.Fp2) (messageSize : message.length = shape.width.val)
    (padsSize : pads.length = shape.pads.val) :
    (32 + 8 + Labels.message.length + 8 + 16 * message.length ≤ Usize.max) ∧
    (32 + 8 + Labels.pads.length + 8 + 16 * pads.length ≤ Usize.max) := by
  have capacity : Usize.max = 2^64 - 1 := by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  rw [capacity, Labels.message_length, Labels.pads_length, messageSize, padsSize]
  omega

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.domain_power
#print axioms SlotVerify.TowerBase.positions_tail_refines
#print axioms SlotVerify.TowerBase.configured_buffer_fits
