import MaskDirectMap
import MaskDirectPairs
import MaskDirectBatch

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskDirect

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (slice_read)
open ZK60.Exec (baryW baryScale zAt)

@[simp] theorem deref_values {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem differences_refines (powers : Slice field.Fp) (x : field.Fp) :
    ∃ out, mask_eval.differences powers x = ok out ∧
      out.val.map toExecFp = (powers.val.map toExecFp).map (fun w => (toExecFp x).sub w) := by
  let f := fun w : field.Fp => ofExecFp ((toExecFp x).sub (toExecFp w))
  let body := fun state : alloc.vec.Vec field.Fp × Usize =>
    mask_eval.differences_loop.body powers x state.1 state.2
  have atEnd (out : alloc.vec.Vec field.Fp) (i : Usize) (ending : i.val = powers.val.length) :
      body (out, i) = ok (done out) := by
    have stop : ¬ i < powers.len := by change ¬ i.val < powers.val.length; omega
    simp only [body, mask_eval.differences_loop.body, stop, ↓reduceIte]
  have atStep (out : alloc.vec.Vec field.Fp) (i : Usize) (inside : i.val < powers.val.length) :
      body (out, i) = (do
        let pushed ← alloc.vec.Vec.push out (f powers.val[i.val])
        let next ← i + 1#usize
        ok (cont (pushed, next))) := by
    have more : i < powers.len := inside
    simp only [body, mask_eval.differences_loop.body, more, ↓reduceIte,
      slice_read powers i inside, fp_sub, bind_ok, f]
  obtain ⟨out, ran, view⟩ := indexed_map powers.val powers.length_ineq f body atEnd atStep
  refine ⟨out, ran, ?_⟩
  simp only [view, List.map_map, f, Function.comp_def, toExecFp_ofExecFp]

theorem bary_weights_refines (powers : Slice field.Fp) (x : field.Fp) :
    ∃ out, mask_eval.bary_weights powers x = ok out ∧
      out.val.map toExecFp = baryW (powers.val.map toExecFp) (toExecFp x) := by
  obtain ⟨diff, diffRun, diffView⟩ := differences_refines powers x
  obtain ⟨inverse, inverseRun, inverseView⟩ := batch_inv_refines diff.deref
  obtain ⟨out, pairRun, pairView⟩ := mul_pair_refines powers inverse.deref
  refine ⟨out, ?_, ?_⟩
  · simp only [mask_eval.bary_weights, diffRun, bind_ok, inverseRun, pairRun]
  · simp only [deref_values] at inverseView pairView
    rw [pairView, inverseView, diffView]
    rfl

theorem bary_scale512_refines (x : field.Fp) : mask_eval.bary_scale512 x =
    ok (ofExecFp (baryScale 512 (toExecFp x))) := by
  simp only [mask_eval.bary_scale512, fp_pow, bind_ok, fp_sub, SlotVerify.fp_new,
    inv_total_refines, SlotVerify.fp_mul, toExecFp_ofExecFp, word_one]
  rfl

end SlotVerify.MaskDirect

#print axioms SlotVerify.MaskDirect.differences_refines
#print axioms SlotVerify.MaskDirect.bary_weights_refines
#print axioms SlotVerify.MaskDirect.bary_scale512_refines
