import MaskDirectBary
import MaskDirectPowers
import MaskDirectDot

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord fromWord slice_read toWord_fromWord)
open ZK60.Exec (dotB mEnc)

def weightRows (weights : Slice (alloc.vec.Vec field.Fp2)) : List (List ZK60.Exec.Fp2) :=
  weights.val.map (fun row => row.val.map toWord)

theorem weight_values_refines (weights : Slice (alloc.vec.Vec field.Fp2))
    (bary : Slice field.Fp) (scale : field.Fp) :
    ∃ out, mask_eval.weight_values weights bary scale = ok out ∧
      out.val.map toWord = (weightRows weights).map
        (fun row => (dotB row (bary.val.map toExecFp)).mulBase (toExecFp scale)) := by
  let f := fun row : alloc.vec.Vec field.Fp2 =>
    fromWord ((dotB (row.val.map toWord) (bary.val.map toExecFp)).mulBase (toExecFp scale))
  let body := fun state : alloc.vec.Vec field.Fp2 × Usize =>
    mask_eval.weight_values_loop.body weights bary scale state.1 state.2
  have atEnd (out : alloc.vec.Vec field.Fp2) (i : Usize) (ending : i.val = weights.val.length) :
      body (out, i) = ok (done out) := by
    have stop : ¬ i < weights.len := by change ¬ i.val < weights.val.length; omega
    simp only [body, mask_eval.weight_values_loop.body, stop, ↓reduceIte]
  have atStep (out : alloc.vec.Vec field.Fp2) (i : Usize) (inside : i.val < weights.val.length) :
      body (out, i) = (do
        let pushed ← alloc.vec.Vec.push out (f weights.val[i.val])
        let next ← i + 1#usize
        ok (cont (pushed, next))) := by
    have more : i < weights.len := inside
    simp only [body, mask_eval.weight_values_loop.body, more, ↓reduceIte,
      slice_read weights i inside, dot_b_refines, bind_ok, SlotVerify.mul_base_run, toWord_fromWord,
      deref_values]
    rfl
  obtain ⟨out, ran, view⟩ := indexed_map weights.val weights.length_ineq f body atEnd atStep
  refine ⟨out, ran, ?_⟩
  simp only [view, weightRows, List.map_map, f, Function.comp_def, toWord_fromWord]

theorem m_enc_refines (powers : Slice field.Fp) (weights : Slice (alloc.vec.Vec field.Fp2))
    (q prox : Slice field.Fp2) (x : field.Fp) (omega512 : ZK60.Exec.Fp)
    (prepared : powers.val.map toExecFp = ZK60.Exec.powList omega512 512) :
    ∃ w qv pv, mask_eval.m_enc powers weights q prox x = ok (w, qv, pv) ∧
      (w.val.map toWord, toWord qv, toWord pv) =
        mEnc omega512 (weightRows weights) (q.val.map toWord) (prox.val.map toWord) (toExecFp x) := by
  obtain ⟨bary, baryRun, baryView⟩ := bary_weights_refines powers x
  have scaleRun := bary_scale512_refines x
  obtain ⟨pointPowers, powersRun, powersView, _⟩ := pow_list_refines x 1024#usize
  obtain ⟨w, weightsRun, weightsView⟩ := weight_values_refines weights bary.deref
    (ofExecFp (ZK60.Exec.baryScale 512 (toExecFp x)))
  refine ⟨w, fromWord (dotB (q.val.map toWord) (pointPowers.val.map toExecFp)),
    fromWord (dotB (prox.val.map toWord) (pointPowers.val.map toExecFp)), ?_, ?_⟩
  · simp only [mask_eval.m_enc, baryRun, bind_ok, scaleRun, powersRun, weightsRun,
      dot_b_refines, deref_values]
  · simp only [deref_values] at weightsView
    simp only [weightsView, powersView, toWord_fromWord, toExecFp_ofExecFp, baryView, prepared,
      mEnc, ZK60.Exec.mMsg]
    rfl

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.weight_values_refines
#print axioms SlotVerify.MaskDirect.m_enc_refines
