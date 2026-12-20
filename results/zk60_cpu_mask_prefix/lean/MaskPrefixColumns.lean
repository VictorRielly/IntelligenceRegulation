import MaskPrefixTrace

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskPrefix

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2 mQ mDom)

def nativeColumns {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (t : Transcript) (baseColumns : Usize) (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (draws : alloc.vec.Vec field.Fp2) (columnCount : Usize) :
    Result (core.result.Result mask_prefix.Prefix mask_prefix.Refusal × Transcript) := do
  let (indices, ending) ← opening_indices.indices step t hash 256#usize 4096#usize
  if columnCount != indices.len then .ok (.Err .ColumnCount, ending)
  else .ok (.Ok ⟨baseColumns, weights, draws, indices⟩, ending)

def modelColumns (H : HIn → Dig) (t : Tr) (baseColumns : Nat)
    (weights : List (List Fp2)) (draws : List Fp2) (columnCount : Nat) :
    Except (ZK60.Exec.MErr × Tr) CheckedPrefix :=
  match t.challengeIndices H mQ mDom with
  | none => .error (.indices, t)
  | some (indices, ending) =>
    if columnCount ≠ indices.length then .error (.nCols, ending)
    else .ok ⟨baseColumns, weights, draws, indices, ending⟩

theorem columns_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (baseColumns : Usize) (weights : alloc.vec.Vec (alloc.vec.Vec field.Fp2))
    (draws : alloc.vec.Vec field.Fp2) (columnCount : Usize)
    (room : t.counter.val + 64 ≤ U64.max) :
    ∃ result, nativeColumns step hash t baseColumns weights draws columnCount = ok result ∧
      observed result = modelColumns H (modelTr t) baseColumns.val
        (MaskWeights.modelRows weights.val) (draws.val.map SlotIrEval.toWord) columnCount.val := by
  obtain ⟨indices, positions, ending, modeled, ran, view, _, _⟩ :=
    OpeningIndex.mask_indices_refines step hash H agrees t room
  have length : indices.val.length = positions.length := by
    simpa only [List.length_map] using congrArg List.length view
  unfold nativeColumns
  rw [ran, bind_ok, uncurry_apply_pair]
  simp only [bne_iff_ne]
  by_cases same : columnCount = indices.len
  · rw [if_neg (not_not_intro same)]
    refine ⟨_, rfl, ?_⟩
    have sameLength : columnCount.val = positions.length := by
      have h := congrArg UScalar.val same
      change columnCount.val = indices.val.length at h
      omega
    simp only [observed, modelTr_nativeTr, modelColumns, modeled, sameLength,
      ne_eq, not_true_eq_false, ↓reduceIte, view]
  · rw [if_pos same]
    refine ⟨_, rfl, ?_⟩
    have different : columnCount.val ≠ positions.length := by
      intro eq
      apply same
      apply UScalar.eq_of_val_eq
      change columnCount.val = indices.val.length
      omega
    simp only [observed, refusal, modelTr_nativeTr, modelColumns, modeled]
    rw [if_pos different]

end SlotVerify.MaskPrefix

#print axioms SlotVerify.MaskPrefix.columns_refines
