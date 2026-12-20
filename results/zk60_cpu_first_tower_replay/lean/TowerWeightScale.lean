import SlotVerifyField
import ZK60Formal.BatKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open SlotIrEval (toWord next_index slice_read)
open SlotVerify (spec_success)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open alloc.vec (Vec)

def scaleWords (real imaginary : List Fp) (coset : Fp) : Nat → Fp → Nat → List Fp2
  | _, _, 0 => []
  | i, scale, n + 1 =>
    ⟨(real.getD i Fp.zero).mul scale, (imaginary.getD i Fp.zero).mul scale⟩ ::
      scaleWords real imaginary coset (i + 1) (scale.mul coset) n

theorem scale_words_length (real imaginary : List Fp) (coset : Fp) (i n : Nat) (scale : Fp) :
    (scaleWords real imaginary coset i scale n).length = n := by
  induction n generalizing i scale with
  | zero => rfl
  | succ n ih => simp [scaleWords, ih]

theorem scale_words_canon (real imaginary : List Fp) (coset : Fp) (i n : Nat) (scale : Fp) :
    ∀ w ∈ scaleWords real imaginary coset i scale n, w.Canon := by
  induction n generalizing i scale with
  | zero => simp [scaleWords]
  | succ n ih =>
    intro w member
    rw [scaleWords, List.mem_cons] at member
    rcases member with rfl | inTail
    · exact ⟨Fp.mul_canon _ _, Fp.mul_canon _ _⟩
    · exact ih _ _ _ inTail

theorem scaleWords_toGF (real imaginary : List Fp) (coset : Fp) (i n : Nat) (scale : Fp) :
    (scaleWords real imaginary coset i scale n).map (fun w => (w.c0.toGF, w.c1.toGF)) =
      ZK60.Kernel.Bat.cosetStepFrom (fun k => (real.getD k Fp.zero).toGF)
        (fun k => (imaginary.getD k Fp.zero).toGF) coset.toGF i scale.toGF n := by
  induction n generalizing i scale with
  | zero => rfl
  | succ n ih =>
    simp only [scaleWords, List.map_cons, ZK60.Kernel.Bat.cosetStepFrom, Fp.toGF_mul, ih]

theorem scale_message_refines (real imaginary : Slice field.Fp) (width : Usize) (coset : field.Fp)
    (sameSize : real.length = imaginary.length) (fits : width.val ≤ real.length) :
    ∃ message,
      generator_message.scale_message real imaginary width coset = ok (.Ok message) ∧
      message.val.map toWord =
        scaleWords (real.val.map toExecFp) (imaginary.val.map toExecFp) (toExecFp coset) 0 Fp.one width.val := by
  let realModel := real.val.map toExecFp
  let imaginaryModel := imaginary.val.map toExecFp
  have go (remaining : Nat) : ∀ (i : Usize) (scale : field.Fp) (message : Vec field.Fp2),
      i.val + remaining = width.val → message.length = i.val →
      ∃ finished, generator_message.scale_message_loop real imaginary width coset message i scale = ok finished ∧
        finished.val.map toWord =
          message.val.map toWord ++ scaleWords realModel imaginaryModel (toExecFp coset) i.val (toExecFp scale) remaining := by
    induction remaining with
    | zero =>
      intro i scale message count _
      have stop : ¬ i < width := by
        change ¬ i.val < width.val
        omega
      refine ⟨message, ?_, by simp [scaleWords]⟩
      unfold generator_message.scale_message_loop
      rw [loop]
      simp [generator_message.scale_message_loop.body, stop]
    | succ remaining ih =>
      intro i scale message count past
      have live : i.val < width.val := by omega
      have still : i < width := live
      have atR : i.val < real.length := by omega
      have atI : i.val < imaginary.length := by omega
      let r := real.val[i.val]
      let m := imaginary.val[i.val]
      have getR : Slice.index_usize real i = ok r := slice_read real i atR
      have getI : Slice.index_usize imaginary i = ok m := slice_read imaginary i atI
      let productR := (toExecFp r).mul (toExecFp scale)
      let productI := (toExecFp m).mul (toExecFp scale)
      let word : field.Fp2 := ⟨ofExecFp productR, ofExecFp productI⟩
      let power := ofExecFp ((toExecFp scale).mul (toExecFp coset))
      have view : toWord word = ⟨productR, productI⟩ := by
        change (⟨toExecFp (ofExecFp productR), toExecFp (ofExecFp productI)⟩ : Fp2) = _
        simp only [toExecFp_ofExecFp]
      have available : message.length < Usize.max := by
        have limit : width.val ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨appended, pushRan, appendedVal⟩ := spec_success (Vec.push_spec message word available)
      have widthBound : width.val ≤ Usize.max := by scalar_tac
      obtain ⟨j, inc, jView⟩ := next_index i width.val live widthBound
      have appendedLength : appended.length = j.val := by simp [Vec.length, appendedVal, past, jView]
      obtain ⟨finished, tailRan, tailView⟩ := ih j power appended (by omega) appendedLength
      refine ⟨finished, ?_, ?_⟩
      · have body : generator_message.scale_message_loop.body real imaginary width coset message i scale =
            ok (cont (appended, j, power)) := by
          simp [generator_message.scale_message_loop.body, still, getR, getI, SlotVerify.fp_mul, field.Fp2.new,
            productR, productI, word, pushRan, inc, power]
        unfold generator_message.scale_message_loop
        rw [loop]
        simp only [body, bind_ok]
        exact tailRan
      · have vR : realModel.getD i.val Fp.zero = toExecFp r := by
          simp [realModel, r, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem atR]
        have vI : imaginaryModel.getD i.val Fp.zero = toExecFp m := by
          simp [imaginaryModel, m, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem atI]
        simp only [tailView, appendedVal, List.map_append, List.map_singleton, scaleWords, vR, vI, view,
          productR, productI, power, jView, toExecFp_ofExecFp, List.append_assoc, List.singleton_append]
  let empty := Vec.with_capacity field.Fp2 width
  obtain ⟨message, run, exactWords⟩ := go width.val 0#usize field.Fp.ONE empty (by simp) rfl
  have equal : real.len = imaginary.len := UScalar.eq_of_val_eq sameSize
  have accepted : ¬ imaginary.val.length < width.val := by
    change ¬ imaginary.length < width.val
    omega
  refine ⟨message, ?_, ?_⟩
  · simp only [generator_message.scale_message, equal, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have widthOk : ¬ width > imaginary.len := accepted
    simp only [widthOk, ↓reduceIte]
    change (do let out ← generator_message.scale_message_loop real imaginary width coset empty 0#usize field.Fp.ONE
               ok (core.result.Result.Ok out : core.result.Result (Vec field.Fp2) generator_message.Refusal)) = _
    rw [run, bind_tc_ok]
  · have emptyView : empty.val = [] := rfl
    have oneView : toExecFp field.Fp.ONE = Fp.one := by rw [field.Fp.ONE]; rfl
    simpa only [emptyView, List.map_nil, List.nil_append, oneView, show (0#usize).val = 0 from rfl] using exactWords

#print axioms scaleWords_toGF
#print axioms scale_message_refines

end TowerWeights
