import SlotVerifyField
import ZK60Formal.B6bTowerExec

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClaimSource

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (eqW)
open SlotIrEval (toWord fromWord toWord_fromWord)

private def prefixStep (length index : Nat) (product : Fp2) (entry : Fp2 × Nat) : Fp2 :=
  product.mul (if (index >>> (length - entry.2 - 1)) % 2 = 0 then Fp2.one.sub entry.1 else entry.1)

private theorem prefix_bit (key i stop : Usize) (live : i.val < stop.val)
    (width : stop.val ≤ Usize.numBits) :
    ∃ span offset shifted,
      stop - i = ok span ∧ span - 1#usize = ok offset ∧ key >>> offset = ok shifted ∧
      (((shifted &&& 1#usize : Usize) = 0#usize) ↔ (key.val >>> (stop.val - i.val - 1)) % 2 = 0) := by
  obtain ⟨span, spanRun, spanVal⟩ := SlotIrEval.spec_success
    (Usize.sub_spec (x := stop) (y := i) (by omega))
  obtain ⟨offset, offsetRun, offsetVal⟩ := SlotIrEval.spec_success
    (Usize.sub_spec (x := span) (y := 1#usize) (by change 1 ≤ span.val; omega))
  have subtractOne : offset.val = span.val - 1 := offsetVal.1
  have subtractIndex : span.val = stop.val - i.val := spanVal.1
  have offsetFits : offset.val < Usize.numBits := by omega
  have inPlatform : offset.val < System.Platform.numBits := by
    simpa [Usize.numBits, UScalarTy.Usize_numBits_eq] using offsetFits
  obtain ⟨shifted, shiftedRun, shiftedVal, _⟩ := SlotIrEval.spec_success
    (Usize.ShiftRight_spec key offset inPlatform)
  have bitVal : (shifted &&& 1#usize : Usize).val = (key.val >>> (stop.val - i.val - 1)) % 2 := by
    rw [UScalar.val_and, shiftedVal]
    change ((key.val >>> offset.val) &&& 1) = _
    rw [Nat.and_one_is_mod]
    congr 2
    exact subtractOne.trans (congrArg (· - 1) subtractIndex)
  refine ⟨span, offset, shifted, spanRun, offsetRun, shiftedRun, ?_⟩
  constructor
  · intro zero
    simpa only [bitVal, show (0#usize).val = 0 from rfl] using congrArg UScalar.val zero
  · intro zero
    apply UScalar.eq_of_val_eq
    rw [bitVal, zero]
    rfl

private theorem prefix_weight (word : field.Fp2) (shifted : Usize) (bit : Nat)
    (select : ((shifted &&& 1#usize : Usize) = 0#usize) ↔ bit = 0) :
    ∃ weight, (if (shifted &&& 1#usize : Usize) = 0#usize then field.Fp2.sub field.Fp2.ONE word else ok word) = ok weight ∧
      toWord weight = (if bit = 0 then Fp2.one.sub (toWord word) else toWord word) := by
  by_cases zero : bit = 0
  · refine ⟨fromWord (Fp2.one.sub (toWord word)), ?_, ?_⟩
    · rw [ite_eq_left (select.mpr zero), SlotVerify.sub_run, SlotVerify.word_one]
    · simp only [toWord_fromWord, zero, ↓reduceIte]
  · exact ⟨word, ite_eq_right (fun h => zero (select.mp h)), (ite_eq_right zero).symm⟩

/-- The native prefix evaluates the same MSB-first coordinate weights as `eqW`. -/
theorem native_coefficient_prefix (coordinates : Slice field.Fp2) (stop key : Usize)
    (available : stop.val ≤ coordinates.length) (width : stop.val ≤ Usize.numBits) :
    ∃ result, source_prepare.coefficient_prefix coordinates stop key = ok result ∧
      toWord result = eqW ((coordinates.val.map toWord).take stop.val) key.val := by
  have availableList : stop.val ≤ coordinates.val.length := available
  let entries := ((coordinates.val.map toWord).take stop.val).zipIdx
  have count : entries.length = stop.val := by simp [entries, Nat.min_eq_left availableList]
  let inv (_ : Nat) (raw : field.Fp2) (model : Fp2) := toWord raw = model
  have atEnd : ∀ raw i, i.val = entries.length →
      source_prepare.coefficient_prefix_loop.body coordinates stop key raw i = ok (done raw) := by
    intro raw i ending
    have inactive : ¬ i < stop := by
      change ¬ i.val < stop.val
      rw [ending, count]
      exact Nat.lt_irrefl _
    simp [source_prepare.coefficient_prefix_loop.body, inactive]
  have advance : ∀ raw i model (bound : i.val < entries.length), inv i.val raw model →
      ∃ updated next,
        source_prepare.coefficient_prefix_loop.body coordinates stop key raw i = ok (cont (updated, next)) ∧
        next.val = i.val + 1 ∧ inv next.val updated (prefixStep stop.val key.val model entries[i.val]) := by
    intro raw i model bound relation
    have live : i.val < stop.val := count ▸ bound
    have active : i < stop := live
    have below : i.val < coordinates.length := Nat.lt_of_lt_of_le live available
    let coord := coordinates.val[i.val]
    have read : Slice.index_usize coordinates i = ok coord := SlotIrEval.slice_read coordinates i below
    have entry : entries[i.val] = (toWord coord, i.val) := by
      simp only [entries, List.getElem_zipIdx, List.getElem_take, List.getElem_map, Nat.zero_add, coord]
    obtain ⟨span, offset, shifted, spanRun, offsetRun, shiftedRun, select⟩ := prefix_bit key i stop live width
    obtain ⟨weight, weightRun, value⟩ := prefix_weight coord shifted _ select
    obtain ⟨next, increment, ordinal⟩ := SlotIrEval.next_index i coordinates.length below coordinates.length_ineq
    refine ⟨fromWord ((toWord raw).mul (toWord weight)), next, ?_, ordinal, ?_⟩
    · simp only [source_prepare.coefficient_prefix_loop.body, active, ↓reduceIte,
        spanRun, offsetRun, shiftedRun, lift, read, weightRun, SlotIrEval.mul_run, increment, bind_ok]
    · change toWord (fromWord _) = _
      rw [toWord_fromWord, relation, value, entry]
      rfl
  have starting : inv 0 field.Fp2.ONE Fp2.one := SlotVerify.word_one
  obtain ⟨out, ran, agrees⟩ := SlotIrEval.indexed_loop entries (prefixStep stop.val key.val)
    (fun (raw, i) => source_prepare.coefficient_prefix_loop.body coordinates stop key raw i)
    inv atEnd advance entries.length field.Fp2.ONE 0#usize Fp2.one (by simp) starting
  refine ⟨out, ran, ?_⟩
  change toWord out = _ at agrees
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at agrees
  have exactLength : ((coordinates.val.map toWord).take stop.val).length = stop.val := by
    simp [Nat.min_eq_left availableList]
  unfold eqW
  rw [exactLength]
  exact agrees

end ClaimSource

#print axioms ClaimSource.native_coefficient_prefix
