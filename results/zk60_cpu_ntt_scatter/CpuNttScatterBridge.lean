import CpuNttScatter.Funs
import FieldBridge

namespace CpuNttScatter

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_scatter
open D102.FieldBridge (toExecFp ofExecFp)

private theorem sameP : P = field_spike.field.P := by
  rw [P, field_spike.field.P]

private theorem sameEpsilon : EPSILON = field_spike.field.EPSILON := by
  rw [EPSILON, field_spike.field.EPSILON]

private theorem sameNew (x : Std.U64) : Fp.new x = field_spike.field.Fp.new x := by
  simp only [Fp.new, field_spike.field.Fp.new, sameP]

private theorem sameAdd (x y : Fp) : Fp.add x y = field_spike.field.Fp.add x y := by
  simp only [Fp.add, field_spike.field.Fp.add, sameEpsilon, sameNew]

private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

/-- Reverse the low `width` bits of an index. -/
def reverseIndex (width position : Nat) : Nat := (BitVec.ofNat width position).reverse.toNat

theorem reverseIndex_lt (width position : Nat) : reverseIndex width position < 2 ^ width :=
  (BitVec.ofNat width position).reverse.isLt

/-- Bit reversal permutes the legal coefficient indices. -/
theorem reverseIndex_involutive (width position : Nat) (bound : position < 2 ^ width) :
    reverseIndex width (reverseIndex width position) = position := by
  unfold reverseIndex
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.reverse_reverse_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem reverseIndex_succ (n position : Nat) :
    reverseIndex (n + 1) position =
      position % 2 * 2 ^ n + reverseIndex n (position / 2) := by
  let upper := BitVec.ofNat n (position / 2)
  let low := position.testBit 0
  have splitPosition : BitVec.ofNat (n + 1) position = upper.concat low := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, BitVec.getLsbD_concat, upper, low]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_div_two]
  have reverseConcat : (upper.concat low).reverse = upper.reverse.cons low := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_reverse, BitVec.getMsbD_concat,
      BitVec.getLsbD_cons]
    by_cases h : i = n
    · simp [h]
    · have hn : i < n := by omega
      simp [h, hn]
  have lowVal : low.toNat = position % 2 := by
    change (position.testBit 0).toNat = _
    rw [Nat.testBit_zero]
    by_cases h : position % 2 = 1
    · simp [h]
    · have hz : position % 2 = 0 := by omega
      simp [hz]
  unfold reverseIndex
  rw [splitPosition, reverseConcat, BitVec.toNat_cons', Nat.shiftLeft_eq, lowVal]

/-- Agreement with full-word reversal followed by the CPU slot shift. -/
theorem reverseIndex_word_shift (width word position : Nat) (fits : width ≤ word) :
    ((BitVec.ofNat word position).reverse >>> (word - width)).toNat =
      reverseIndex width position := by
  have bits : (BitVec.ofNat word position).reverse >>> (word - width) =
      (BitVec.ofNat width position).reverse.setWidth word := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse,
      BitVec.getLsbD_setWidth, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
    by_cases h : i < width
    · have hn : word - width + i < word := by omega
      have he : word - 1 - (word - width + i) = width - 1 - i := by omega
      have smallBit : width - 1 - i < width := by omega
      have wordBit : width - 1 - i < word := by omega
      simp [hi, h, hn, he, smallBit, wordBit]
    · have hn : ¬ word - width + i < word := by omega
      simp [h, hn]
  rw [bits, BitVec.toNat_setWidth_of_le fits]
  rfl

private theorem reverse_loop (remaining : Nat) :
    ∀ (log : Std.U32) (position reversed : Std.Usize) (done : Nat),
      log.val = remaining → reversed.val < 2 ^ done →
      done + remaining ≤ System.Platform.numBits →
      ∃ result, proposed_bit_reversed_slot_loop position log reversed = ok result ∧
        result.val = reversed.val * 2 ^ remaining + reverseIndex remaining position.val := by
  induction remaining with
  | zero =>
    intro log position reversed done logVal _ _
    have logZero : log = 0#u32 := by scalar_tac
    refine ⟨reversed, ?_, ?_⟩
    · unfold proposed_bit_reversed_slot_loop
      rw [loop]
      simp [proposed_bit_reversed_slot_loop.body, logZero]
    · have h : reverseIndex 0 position.val < 1 := reverseIndex_lt _ _
      simp only [pow_zero, Nat.mul_one]
      omega
  | succ remaining ih =>
    intro log position reversed done logVal revBound platform
    have logNonzero : log ≠ 0#u32 := by scalar_tac
    have fitsSize : 2 ^ (done + 1) ≤ Usize.size := by
      rw [Usize.size, Usize.numBits]
      exact Nat.pow_le_pow_right (by decide) (by change done + 1 ≤ System.Platform.numBits; omega)
    have sizeMax : Usize.max = Usize.size - 1 := by rw [Usize.max, Usize.size]
    have nextBound : 2 * reversed.val + position.val % 2 < 2 ^ (done + 1) := by
      rw [pow_succ]
      omega
    have mulBound : (2#usize).val * reversed.val ≤ Usize.max := by
      change 2 * reversed.val ≤ Usize.max
      omega
    obtain ⟨doubled, runMul, doubledVal⟩ := spec_success (Usize.mul_spec mulBound)
    obtain ⟨bit, runBit, bitVal⟩ := spec_success (Usize.rem_spec position (y := 2#usize) (by decide))
    change doubled.val = 2 * reversed.val at doubledVal
    change bit.val = position.val % 2 at bitVal
    have addBound : doubled.val + bit.val ≤ Usize.max := by omega
    obtain ⟨revNext, runAdd, revNextVal⟩ := spec_success (Usize.add_spec addBound)
    obtain ⟨posNext, runPos, posNextVal⟩ := UScalar.div_spec position (y := 2#usize) (by decide)
    change posNext.val = position.val / 2 at posNextVal
    have geOne : (1#u32).val ≤ log.val := by
      change 1 ≤ log.val
      omega
    obtain ⟨logNext, runLog, logNextVal, _⟩ := spec_success (U32.sub_spec geOne)
    change logNext.val = log.val - 1 at logNextVal
    obtain ⟨result, runRest, resultVal⟩ := ih logNext posNext revNext (done + 1)
      (by omega) (by rwa [revNextVal, doubledVal, bitVal]) (by omega)
    have runBody : proposed_bit_reversed_slot_loop.body position log reversed =
        ok (cont (posNext, logNext, revNext)) := by
      simp [proposed_bit_reversed_slot_loop.body, logNonzero, runMul, runBit, runAdd, runPos, runLog]
    refine ⟨result, ?_, ?_⟩
    · unfold proposed_bit_reversed_slot_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · rw [resultVal, revNextVal, doubledVal, bitVal, posNextVal, reverseIndex_succ, pow_succ]
      ring

theorem proposed_bit_reversed_slot_refines (position : Std.Usize) (log : Std.U32)
    (platform : log.val ≤ System.Platform.numBits) :
    ∃ result, proposed_bit_reversed_slot position log = ok result ∧
      result.val = reverseIndex log.val position.val := by
  obtain ⟨result, run, resultVal⟩ := reverse_loop log.val log position 0#usize 0 rfl
    (by decide) (by simpa using platform)
  exact ⟨result, run, by simpa using resultVal⟩

/-- Add one sparse coefficient at its bit-reversed index. -/
def scatterStep (width : Nat) (row : List ZK60.Exec.Fp) (entry : Nat × ZK60.Exec.Fp) :
    List ZK60.Exec.Fp :=
  let index := reverseIndex width entry.1
  row.set index (row[index]!.add entry.2)

private def modelEntry (entry : Std.Usize × Fp) : Nat × ZK60.Exec.Fp :=
  (entry.1.val, toExecFp entry.2)

private theorem scatter_loop (pairs : Slice (Std.Usize × Fp)) (log : Std.U32)
    (platform : log.val ≤ System.Platform.numBits) (remaining : Nat) :
    ∀ (row : Slice Fp) (j : Std.Usize), row.length = 2 ^ log.val →
      j.val + remaining = pairs.length →
      ∃ result, proposed_bit_reversed_scatter_loop row pairs log j = ok result ∧
        result.val.map toExecFp =
          ((pairs.val.drop j.val).map modelEntry).foldl (scatterStep log.val) (row.val.map toExecFp) := by
  induction remaining with
  | zero =>
    intro row j _ count
    have atEnd : ¬ j < Slice.len pairs := by change ¬ j.val < pairs.length; omega
    have dropped : pairs.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa using count.ge)
    refine ⟨row, ?_, by simp [dropped]⟩
    unfold proposed_bit_reversed_scatter_loop
    rw [loop]
    simp [proposed_bit_reversed_scatter_loop.body, atEnd]
  | succ remaining ih =>
    intro row j rowSize count
    have hasNext : j < Slice.len pairs := by change j.val < pairs.length; omega
    have pairBound : j.val < pairs.length := hasNext
    obtain ⟨entry, runEntry, entryVal⟩ := spec_success (Slice.index_usize_spec pairs j pairBound)
    obtain ⟨index, runIndex, indexVal⟩ := proposed_bit_reversed_slot_refines entry.1 log platform
    have indexBound : index.val < row.length := by
      rw [indexVal, rowSize]
      exact reverseIndex_lt _ _
    obtain ⟨old, runOld, oldVal⟩ := spec_success (Slice.index_usize_spec row index indexBound)
    let value := ofExecFp ((toExecFp old).add (toExecFp entry.2))
    obtain ⟨updated, runUpdate, updatedVal⟩ := spec_success (Slice.update_spec row index value indexBound)
    have nextBound : j.val + (1#usize).val ≤ Usize.max := by
      have pairsFit : pairs.length ≤ Usize.max := pairs.length_ineq
      change j.val + 1 ≤ Usize.max
      omega
    obtain ⟨next, runNext, nextVal⟩ := spec_success (Usize.add_spec nextBound)
    change next.val = j.val + 1 at nextVal
    obtain ⟨result, runRest, resultVal⟩ := ih updated next (by simp [updatedVal, rowSize]) (by omega)
    have runBody : proposed_bit_reversed_scatter_loop.body pairs log row j = ok (cont (updated, next)) := by
      cases entry
      simp [proposed_bit_reversed_scatter_loop.body, hasNext, runEntry, runIndex, runOld,
        sameAdd, D102.FieldBridge.Fp.add_eq, runUpdate, runNext, value]
    refine ⟨result, ?_, ?_⟩
    · unfold proposed_bit_reversed_scatter_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · have oldModel : (row.val.map toExecFp)[index.val]! = toExecFp old := by
        rw [oldVal]
        simp [List.getElem?_eq_getElem indexBound]
      have updateModel : updated.val.map toExecFp =
          scatterStep log.val (row.val.map toExecFp) (modelEntry entry) := by
        rw [updatedVal, Slice.set_val_eq, List.map_set]
        simp [scatterStep, modelEntry, ← indexVal, value, oldModel]
      rw [resultVal, updateModel, nextVal, List.drop_eq_getElem_cons pairBound, ← entryVal]
      rfl

/-- A whole prepared CPU lane, with repeated indices accumulated in input order. -/
theorem proposed_bit_reversed_scatter_refines (row : Slice Fp) (pairs : Slice (Std.Usize × Fp))
    (log : Std.U32) (platform : log.val ≤ System.Platform.numBits)
    (rowSize : row.length = 2 ^ log.val) :
    (do
      let result ← proposed_bit_reversed_scatter row pairs log
      ok (result.val.map toExecFp)) =
    ok ((pairs.val.map modelEntry).foldl (scatterStep log.val) (row.val.map toExecFp)) := by
  obtain ⟨result, run, resultVal⟩ := scatter_loop pairs log platform pairs.length row 0#usize
    rowSize (by simp)
  simp [proposed_bit_reversed_scatter, run, resultVal]

#print axioms reverseIndex_word_shift
#print axioms reverseIndex_involutive
#print axioms proposed_bit_reversed_slot_refines
#print axioms proposed_bit_reversed_scatter_refines

end CpuNttScatter
