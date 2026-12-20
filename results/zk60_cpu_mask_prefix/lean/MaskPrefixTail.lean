import MaskPrefixColumns
import MaskDrawLoop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2 maskQLabel maskProxLabel)

def qLabel : Slice U8 := (Array.make 6#usize [109#u8,97#u8,115#u8,107#u8,45#u8,113#u8]).to_slice
def proxLabel : Slice U8 := (Array.make 9#usize [109#u8,97#u8,115#u8,107#u8,45#u8,112#u8,114#u8,111#u8,120#u8]).to_slice

def nativeAfterDraws {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (t : Transcript) (baseColumns : Usize) (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (draws : alloc.vec.Vec field.Fp2) (prox : Slice field.Fp2) (columnCount : Usize) :
    Result (core.result.Result mask_prefix.Prefix mask_prefix.Refusal × Transcript) := do
  if prox.len != 1024#usize then .ok (.Err .ProxLength, t)
  else
    let t4 ← Transcript.absorb_fp2 step t hash proxLabel prox
    nativeColumns step hash t4 baseColumns weights draws columnCount

def modelAfterDraws (H : HIn → Dig) (t : Tr) (baseColumns : Nat)
    (weights : List (List Fp2)) (draws prox : List Fp2) (columnCount : Nat) :
    Except (ZK60.Exec.MErr × Tr) CheckedPrefix :=
  if prox.length ≠ 1024 then .error (.proxLen, t)
  else modelColumns H (t.absorbFp2 H maskProxLabel prox) baseColumns weights draws columnCount

theorem after_draws_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (baseColumns : Usize) (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (draws : alloc.vec.Vec field.Fp2) (prox : Slice field.Fp2) (columnCount : Usize)
    (room : t.counter.val + 64 ≤ U64.max) :
    ∃ result, nativeAfterDraws step hash t baseColumns weights draws prox columnCount = ok result ∧
      observed result = modelAfterDraws H (modelTr t) baseColumns.val
        (MaskWeights.modelRows weights.val) (draws.val.map SlotIrEval.toWord)
        (prox.val.map SlotIrEval.toWord) columnCount.val := by
  unfold nativeAfterDraws
  simp only [bne_iff_ne]
  by_cases size : prox.val.length = 1024
  · have nativeSize : prox.len = 1024#usize := UScalar.eq_of_val_eq size
    rw [if_neg (not_not_intro nativeSize)]
    have absorb := absorb_fp2_refines step hash H agrees t proxLabel prox (by
      change 32 + 8 + 9 + 8 + 16 * prox.val.length ≤ Usize.max
      rw [size]; scalar_tac)
    have label : D102.TranscriptBridge.toExecBytes proxLabel.val = maskProxLabel := by decide
    rw [label] at absorb
    let ending := (modelTr t).absorbFp2 H maskProxLabel (prox.val.map SlotIrEval.toWord)
    have count : (nativeTr ending).counter.val = t.counter.val := rfl
    obtain ⟨result, ran, view⟩ := columns_refines step hash H agrees (nativeTr ending)
      baseColumns weights draws columnCount (by omega)
    refine ⟨result, ?_, ?_⟩
    · rw [absorb, bind_ok]
      exact ran
    · simpa only [modelAfterDraws, List.length_map, size, ne_eq, not_true_eq_false,
        ↓reduceIte, modelTr_nativeTr, ending] using view
  · have nativeSize : prox.len ≠ 1024#usize := by
      intro eq; apply size; exact congrArg UScalar.val eq
    rw [if_pos nativeSize]
    refine ⟨_, rfl, ?_⟩
    simp only [observed, refusal, modelAfterDraws, List.length_map]
    rw [if_pos size]

def nativeAfterQ {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (t : Transcript) (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (q prox : Slice field.Fp2) (columnCount : Usize) :
    Result (core.result.Result mask_prefix.Prefix mask_prefix.Refusal × Transcript) := do
  let t2 ← Transcript.absorb_fp2 step t hash qLabel q
  let (draws, t3) ← mask_prefix.challenge_vec step t2 hash 48#usize
  nativeAfterDraws step hash t3 50#usize weights draws prox columnCount

def modelAfterQ (H : HIn → Dig) (t : Tr) (weights : List (List Fp2))
    (q prox : List Fp2) (columnCount : Nat) : Except (ZK60.Exec.MErr × Tr) CheckedPrefix :=
  let next := (t.absorbFp2 H maskQLabel q).challengeFp2Vec H 48
  modelAfterDraws H next.2 50 weights next.1 prox columnCount

theorem after_q_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (q prox : Slice field.Fp2) (columnCount : Usize)
    (size : q.val.length = 1024) (room : t.counter.val + 112 ≤ U64.max) :
    ∃ result, nativeAfterQ step hash t weights q prox columnCount = ok result ∧
      observed result = modelAfterQ H (modelTr t) (MaskWeights.modelRows weights.val)
        (q.val.map SlotIrEval.toWord) (prox.val.map SlotIrEval.toWord) columnCount.val := by
  have absorb := absorb_fp2_refines step hash H agrees t qLabel q (by
    change 32 + 8 + 6 + 8 + 16 * q.val.length ≤ Usize.max
    rw [size]; scalar_tac)
  have label : D102.TranscriptBridge.toExecBytes qLabel.val = maskQLabel := by decide
  rw [label] at absorb
  let t2 := (modelTr t).absorbFp2 H maskQLabel (q.val.map SlotIrEval.toWord)
  have t2Count : (nativeTr t2).counter.val = t.counter.val := rfl
  obtain ⟨draws, drawn, view, _⟩ := challenge_vec_refines step hash H agrees (nativeTr t2)
    48#usize (by change (nativeTr t2).counter.val + 48 ≤ U64.max; omega)
  simp only [modelTr_nativeTr] at drawn view
  let r1 := t2.challengeFp2Vec H 48
  change mask_prefix.challenge_vec step (nativeTr t2) hash 48#usize = ok (draws, nativeTr r1.2) at drawn
  change draws.val.map SlotIrEval.toWord = r1.1 at view
  have r1Count : (nativeTr r1.2).counter.val = t.counter.val + 48 := by
    have h := draws_counter H t2 48 (by change (nativeTr t2).counter.val + 48 ≤ U64.max; omega)
    change (nativeTr r1.2).counter.val = (nativeTr t2).counter.val + 48 at h
    omega
  obtain ⟨result, ran, modeled⟩ := after_draws_refines step hash H agrees (nativeTr r1.2)
    50#usize weights draws prox columnCount (by omega)
  refine ⟨result, ?_, ?_⟩
  · rw [nativeAfterQ, absorb, bind_ok, drawn, bind_ok, uncurry_apply_pair]
    exact ran
  · simpa only [modelTr_nativeTr, view, modelAfterQ, r1, t2,
      show (50#usize).val = 50 from rfl] using modeled

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.after_draws_refines
#print axioms SlotVerify.MaskPrefix.after_q_refines
