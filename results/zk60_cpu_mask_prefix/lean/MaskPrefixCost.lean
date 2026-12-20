import MaskPrefixStart

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2 MaskFunctional MaskOpening maskQLabel maskProxLabel)

theorem columns_cost {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (baseColumns : Nat) (weights : List (List Fp2)) (draws : List Fp2) (count : Nat)
    (p : CheckedPrefix) (room : t.counter.val + 64 ≤ U64.max)
    (accepted : modelColumns H (modelTr t) baseColumns weights draws count = .ok p) :
    p.ending.counter.toNat = t.counter.val + 64 ∧ p.indices.length = 256 := by
  obtain ⟨_, positions, ending, modeled, _, _, length, counter⟩ :=
    OpeningIndex.mask_indices_refines step hash H agrees t room
  simp only [modelColumns, modeled] at accepted
  split at accepted
  · cases accepted
  · cases accepted
    exact ⟨counter, length⟩

theorem after_draws_cost {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (baseColumns : Nat) (weights : List (List Fp2)) (draws prox : List Fp2) (count : Nat)
    (p : CheckedPrefix) (room : t.counter.val + 64 ≤ U64.max)
    (accepted : modelAfterDraws H (modelTr t) baseColumns weights draws prox count = .ok p) :
    p.ending.counter.toNat = t.counter.val + 64 ∧ p.indices.length = 256 := by
  unfold modelAfterDraws at accepted
  split at accepted
  · cases accepted
  · let t4 := (modelTr t).absorbFp2 H maskProxLabel prox
    have same : (nativeTr t4).counter.val = t.counter.val := rfl
    have accepted' : modelColumns H (modelTr (nativeTr t4)) baseColumns weights draws count = .ok p := by
      simpa only [modelTr_nativeTr, t4] using accepted
    have h := columns_cost step hash H agrees (nativeTr t4) baseColumns weights draws count p
      (by omega) accepted'
    simpa only [same] using h

theorem after_q_cost {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (weights : List (List Fp2)) (q prox : List Fp2) (count : Nat)
    (p : CheckedPrefix) (room : t.counter.val + 112 ≤ U64.max)
    (accepted : modelAfterQ H (modelTr t) weights q prox count = .ok p) :
    p.ending.counter.toNat = t.counter.val + 112 ∧ p.indices.length = 256 := by
  let t2 := (modelTr t).absorbFp2 H maskQLabel q
  let r1 := t2.challengeFp2Vec H 48
  have t2Count : t2.counter.toNat = t.counter.val := rfl
  have r1Count : (nativeTr r1.2).counter.val = t.counter.val + 48 := by
    have h := draws_counter H t2 48 (by omega)
    change (nativeTr r1.2).counter.val = t2.counter.toNat + 48 at h
    omega
  have accepted' : modelAfterDraws H (modelTr (nativeTr r1.2)) 50 weights r1.1 prox count = .ok p := by
    simpa only [modelTr_nativeTr, modelAfterQ, r1, t2] using accepted
  have h := after_draws_cost step hash H agrees (nativeTr r1.2) 50 weights r1.1 prox count p
    (by omega) accepted'
  exact ⟨by omega, h.2⟩

theorem installed_prefix_cost {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (fs : List MaskFunctional) (op : MaskOpening) (p : CheckedPrefix)
    (room : t.counter.val + 113 ≤ U64.max)
    (accepted : tracePrefix H 23 fs op (modelTr t) = .ok p) :
    p.ending.counter.toNat = t.counter.val + 113 ∧ p.indices.length = 256 := by
  rw [trace_start] at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · let first := (modelTr t).challengeFp2 H
      have firstCount : (nativeTr first.2).counter.val = t.counter.val + 1 := by
        simpa only [Header.native_counter, Header.model_counter, first] using
          Header.next_counter H (modelTr t) (by simpa using (show t.counter.val < U64.max by omega))
      have accepted' : modelAfterQ H (modelTr (nativeTr first.2))
          (ZK60.Exec.combinedWeights 23 fs first.1).1 op.q op.prox op.columns.length = .ok p := by
        simpa only [modelTr_nativeTr, first] using accepted
      have h := after_q_cost step hash H agrees (nativeTr first.2)
        (ZK60.Exec.combinedWeights 23 fs first.1).1 op.q op.prox op.columns.length p (by omega) accepted'
      exact ⟨by omega, h.2⟩

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.columns_cost
#print axioms SlotVerify.MaskPrefix.after_draws_cost
#print axioms SlotVerify.MaskPrefix.after_q_cost
#print axioms SlotVerify.MaskPrefix.installed_prefix_cost
