import TowerNttLink
import TowerWeightPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace TowerWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (Shp)
open SlotIrEval (toWord slice_read next_index spec_success)
open alloc.vec (Vec)

private theorem driver_input_refines (words : Slice field.Fp) :
    ∃ out, first_bat.driver_input words = ok out ∧ out.val = words.val := by
  have copy (rem : Nat) : ∀ (out : Vec cpu_ntt_driver.Fp) (i : Usize), i.val + rem = words.length →
    out.val = words.val.take i.val →
    ∃ copied, first_bat.driver_input_loop words out i = ok copied ∧ copied.val = words.val := by
    induction rem with
    | zero =>
      intro out i count view
      have stop : ¬ i < words.len := by change ¬ i.val < words.length; omega
      have full : words.length ≤ i.val := by omega
      refine ⟨out, ?_, view.trans (List.take_of_length_le full)⟩
      unfold first_bat.driver_input_loop
      rw [loop]
      simp [first_bat.driver_input_loop.body, stop]
    | succ rem ih =>
      intro out i count view
      have active : i.val < words.length := by omega
      have live : i < words.len := active
      let word := words.val[i.val]
      have read : Slice.index_usize words i = ok word := slice_read words i active
      have length : out.length = i.val := by
        simp only [Vec.length, view, List.length_take, Nat.min_eq_left active.le]
      have room : out.length < Usize.max := by
        have total : words.length ≤ Usize.max := words.length_ineq
        omega
      obtain ⟨extended, pushed, extendedView⟩ := spec_success (Vec.push_spec out word room)
      obtain ⟨j, inc, jVal⟩ := next_index i words.length active words.length_ineq
      have prefixView : extended.val = words.val.take j.val := by
        rw [extendedView, view, jVal, List.take_succ_eq_append_getElem active]
        rfl
      obtain ⟨copied, ran, looking⟩ := ih extended j (by omega) prefixView
      refine ⟨copied, ?_, looking⟩
      have step : first_bat.driver_input_loop.body words out i = ok (cont (extended, j)) := by
        simp [first_bat.driver_input_loop.body, live, read, pushed, inc]
      unfold first_bat.driver_input_loop
      rw [loop]
      simp only [step, bind_ok]
      exact ran
  exact copy words.length (Vec.with_capacity cpu_ntt_driver.Fp words.len) 0#usize (by simp) rfl

private theorem driver_output_refines (words : Slice cpu_ntt_driver.Fp) :
    ∃ out, first_bat.driver_output words = ok out ∧ out.val = words.val := by
  have transport : first_bat.driver_output words = first_bat.driver_input words := rfl
  rw [transport]
  exact driver_input_refines words

private theorem deref_matches {α : Type} (u v : Vec α) (same : u.val = v.val) :
    u.deref = v.slice := by
  apply Slice.ext
  simpa only [Vec.deref, Slice.from_val, Vec.val] using same

/-- The first BAT computes its message prefix through the extracted forward transform calls. -/
theorem forward_message_refines (pairs : Slice WeightedSample) (s : Shp) (wire : first_bat.BatchGeometry)
    (width : wire.source_width.val = s.width) (codeLog : wire.code_log.val = s.codeLog)
    (size : wire.domain.val = 2 ^ wire.code_log.val) (messageFits : wire.source_width.val ≤ wire.domain.val)
    (rowFits : wire.code_log.val ≤ wire.max_log.val) (tableFits : wire.max_log.val ≤ 32)
    (platform : wire.max_log.val < System.Platform.numBits)
    (positions : pairs.val.all (positionFits wire.domain) = true)
    (canonical : ∀ p ∈ pairs.val, (toWord p.2.1).Canon) :
    ∃ out, first_bat.forward_message pairs wire = ok (.Ok out) ∧
      out.val.map toWord = modelMessage s (pairs.val.map modelSample) := by
  obtain ⟨lanes, real, imag, out, scattered, nttR, nttI, scaled, model⟩ :=
    native_message_prefix pairs s wire.source_width wire.domain wire.code_log wire.max_log
      width codeLog size messageFits rowFits tableFits platform positions canonical
  obtain ⟨beforeR, copyR, rawR⟩ := driver_input_refines lanes.real.deref
  obtain ⟨beforeI, copyI, rawI⟩ := driver_input_refines lanes.imaginary.deref
  have realIn : beforeR.deref = lanes.real.slice :=
    deref_matches _ _ (by simpa only [Vec.deref, Slice.from_val] using rawR)
  have imagIn : beforeI.deref = lanes.imaginary.slice :=
    deref_matches _ _ (by simpa only [Vec.deref, Slice.from_val] using rawI)
  obtain ⟨afterR, putR, forwardR⟩ := driver_output_refines real.deref
  obtain ⟨afterI, putI, forwardI⟩ := driver_output_refines imag.deref
  have realOut : afterR.deref = real.slice :=
    deref_matches _ _ (by simpa only [Vec.deref, Slice.from_val] using forwardR)
  have imagOut : afterI.deref = imag.slice :=
    deref_matches _ _ (by simpa only [Vec.deref, Slice.from_val] using forwardI)
  refine ⟨out, ?_, model⟩
  simp only [first_bat.forward_message, scattered, bind_ok, bind_tc_ok, copyR, copyI, realIn, imagIn,
    extracted_forward_eq, nttR, nttI, putR, putI, realOut, imagOut, scaled]

#print axioms forward_message_refines

end TowerWeights
