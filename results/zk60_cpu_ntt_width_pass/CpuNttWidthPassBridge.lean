import CpuNttWidthPass.Funs
import BatCpuFirstPassBridge

namespace CpuNttWidthPass

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_width_pass
open D102.FieldBridge (toExecFp ofExecFp)

private theorem sameP : P = field_spike.field.P := by
  rw [P, field_spike.field.P]

private theorem sameEpsilon : EPSILON = field_spike.field.EPSILON := by
  rw [EPSILON, field_spike.field.EPSILON]

private theorem sameNew (x : Std.U64) : Fp.new x = field_spike.field.Fp.new x := by
  simp only [Fp.new, field_spike.field.Fp.new, sameP]

private theorem sameAdd (x y : Fp) : Fp.add x y = field_spike.field.Fp.add x y := by
  simp only [Fp.add, field_spike.field.Fp.add, sameEpsilon, sameNew]

private theorem sameSub (x y : Fp) : Fp.sub x y = field_spike.field.Fp.sub x y := by
  simp only [Fp.sub, field_spike.field.Fp.sub, sameEpsilon]

private theorem sameReduce (x : Std.U128) : reduce128 x = field_spike.field.reduce128 x := by
  simp only [reduce128, field_spike.field.reduce128, sameEpsilon, sameNew]

private theorem sameMul (x y : Fp) : Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [Fp.mul, field_spike.field.Fp.mul, sameReduce]


private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

/-- Both outputs of the butterfly at a local index in a group or tile fragment. -/
def butterflyAt (lo hi tw : List ZK60.Exec.Fp) (stride offset j : Nat) :
    ZK60.Exec.Fp × ZK60.Exec.Fp :=
  BatCpuFirstPass.butterfly lo[j]! hi[j]! tw[(offset + j) * stride]!

/-- The serial pass preserves the order of both halves of the group or fragment. -/
def passSpec (lo hi tw : List ZK60.Exec.Fp) (stride offset : Nat) :
    List ZK60.Exec.Fp × List ZK60.Exec.Fp :=
  let pairs := (List.range (min lo.length hi.length)).map (butterflyAt lo hi tw stride offset)
  (pairs.map Prod.fst, pairs.map Prod.snd)

private theorem mapped_index (rows : Slice cpu_ntt_width_pass.Fp) (index : Std.Usize)
    (bound : index.val < rows.length) (x : cpu_ntt_width_pass.Fp)
    (xVal : x = rows.val[index.val]) :
    (rows.val.map toExecFp)[index.val]! = toExecFp x := by
  rw [xVal]
  simp [List.getElem?_eq_getElem bound]

private theorem width_loop_result (lo hi tw : Slice cpu_ntt_width_pass.Fp)
    (stride offset count : Std.Usize) (countLo : count.val ≤ lo.length)
    (countHi : count.val ≤ hi.length) (stridePos : 0 < stride.val)
    (twRange : ∀ j < count.val, (offset.val + j) * stride.val < tw.length)
    (remaining : Nat) :
    ∀ (j : Std.Usize) (low high : alloc.vec.Vec cpu_ntt_width_pass.Fp),
      j.val + remaining = count.val → low.val.length = j.val → high.val.length = j.val →
      ∃ result, proposed_forward_width_pass_loop lo hi tw stride offset count low high j = ok result ∧
        let pairs := (List.range' j.val remaining).map
          (butterflyAt (lo.val.map toExecFp) (hi.val.map toExecFp) (tw.val.map toExecFp)
            stride.val offset.val)
        result.1.val.map toExecFp = low.val.map toExecFp ++ pairs.map Prod.fst ∧
          result.2.val.map toExecFp = high.val.map toExecFp ++ pairs.map Prod.snd := by
  induction remaining with
  | zero =>
    intro j low high countEq _ _
    have atEnd : ¬ j < count := by change ¬ j.val < count.val; omega
    refine ⟨(low, high), ?_, by simp⟩
    unfold proposed_forward_width_pass_loop
    rw [loop]
    simp [proposed_forward_width_pass_loop.body, atEnd]
  | succ remaining ih =>
    intro j low high countEq lowLen highLen
    have hasNext : j < count := by change j.val < count.val; omega
    have countFits : count.val ≤ Usize.max := le_trans countLo lo.length_ineq
    have loBound : j.val < lo.length := by omega
    have hiBound : j.val < hi.length := by omega
    obtain ⟨u, runLo, uVal⟩ := spec_success (Slice.index_usize_spec lo j loBound)
    obtain ⟨v, runHi, vVal⟩ := spec_success (Slice.index_usize_spec hi j hiBound)
    have twBound := twRange j.val hasNext
    have twFits : tw.length ≤ Usize.max := tw.length_ineq
    have offsetBound : offset.val + j.val ≤ Usize.max :=
      le_trans (Nat.le_mul_of_pos_right _ stridePos) (le_trans (Nat.le_of_lt twBound) twFits)
    obtain ⟨position, runOffset, positionVal⟩ := spec_success (Usize.add_spec offsetBound)
    have mulBound : position.val * stride.val ≤ Usize.max := by rw [positionVal]; omega
    obtain ⟨index, runIndex, indexVal⟩ := spec_success (Usize.mul_spec mulBound)
    have indexBound : index.val < tw.length := by rw [indexVal, positionVal]; exact twBound
    obtain ⟨w, runTw, wVal⟩ := spec_success (Slice.index_usize_spec tw index indexBound)
    let values := BatCpuFirstPass.butterfly (toExecFp u) (toExecFp v) (toExecFp w)
    obtain ⟨lowNext, runPushLo, lowNextVal⟩ := spec_success
      (alloc.vec.Vec.push_spec low (ofExecFp values.1) (by omega))
    obtain ⟨highNext, runPushHi, highNextVal⟩ := spec_success
      (alloc.vec.Vec.push_spec high (ofExecFp values.2) (by omega))
    have nextBound : j.val + (1#usize).val ≤ Usize.max := by change j.val + 1 ≤ Usize.max; omega
    obtain ⟨next, runNext, nextVal⟩ := spec_success (Usize.add_spec nextBound)
    change next.val = j.val + 1 at nextVal
    obtain ⟨result, runRest, resultVal⟩ := ih next lowNext highNext (by omega)
      (by simp [lowNextVal, lowLen, nextVal]) (by simp [highNextVal, highLen, nextVal])
    have runBody : proposed_forward_width_pass_loop.body lo hi tw stride offset count low high j =
        ok (cont (lowNext, highNext, next)) := by
      simp only [proposed_forward_width_pass_loop.body, hasNext, ↓reduceIte, runLo, runHi,
        runOffset, runIndex, runTw, bind_ok, sameMul, D102.FieldBridge.Fp.mul_eq,
        sameAdd, D102.FieldBridge.Fp.add_eq, sameSub, D102.FieldBridge.Fp.sub_eq,
        D102.FieldBridge.toExecFp_ofExecFp, runNext]
      change (do
        let low ← low.push (ofExecFp values.1)
        let high ← high.push (ofExecFp values.2)
        ok (cont (low, high, next))) = _
      simp [runPushLo, runPushHi]
    refine ⟨result, ?_, ?_⟩
    · unfold proposed_forward_width_pass_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · have uModel := mapped_index lo j loBound u uVal
      have vModel := mapped_index hi j hiBound v vVal
      have wModel := mapped_index tw index indexBound w wVal
      rw [indexVal, positionVal] at wModel
      have butterflyModel : butterflyAt (lo.val.map toExecFp) (hi.val.map toExecFp)
          (tw.val.map toExecFp) stride.val offset.val j.val = values := by
        simp only [butterflyAt, uModel, vModel, wModel, values]
      simpa [List.range'_succ, lowNextVal, highNextVal, butterflyModel, nextVal] using resultVal

/-- Each prepared pair is updated using the full-table address `(offset + j) * stride`. -/
theorem proposed_forward_width_pass_refines (lo hi tw : Slice cpu_ntt_width_pass.Fp)
    (stride offset : Std.Usize) (stridePos : 0 < stride.val)
    (twRange : ∀ j < min lo.length hi.length, (offset.val + j) * stride.val < tw.length) :
    (do
      let result ← proposed_forward_width_pass lo hi tw stride offset
      ok (result.1.val.map toExecFp, result.2.val.map toExecFp)) =
    ok (passSpec (lo.val.map toExecFp) (hi.val.map toExecFp) (tw.val.map toExecFp)
      stride.val offset.val) := by
  let count := if Slice.len lo < Slice.len hi then Slice.len lo else Slice.len hi
  have countVal : count.val = min lo.length hi.length := by
    unfold count
    split
    · rename_i h
      exact (min_eq_left (Nat.le_of_lt h)).symm
    · rename_i h
      exact (min_eq_right (Nat.le_of_not_gt h)).symm
  obtain ⟨result, run, loResult, hiResult⟩ := width_loop_result lo hi tw stride offset count
    (by rw [countVal]; exact Nat.min_le_left ..)
    (by rw [countVal]; exact Nat.min_le_right ..)
    stridePos (by simpa only [countVal] using twRange) count.val
    0#usize (alloc.vec.Vec.with_capacity _ count) (alloc.vec.Vec.with_capacity _ count)
    (by simp) (by rfl) (by rfl)
  have chooseCount : (if Slice.len lo < Slice.len hi then ok (Slice.len lo) else ok (Slice.len hi)) =
      ok count := by unfold count; split <;> rfl
  unfold proposed_forward_width_pass
  simp only [chooseCount, bind_ok]
  rw [run]
  simp [loResult, hiResult, passSpec, countVal, alloc.vec.Vec.with_capacity, List.range_eq_range']

/-- A tile fragment stays inside the forward table if it stays within the half-group.
    Here the table length is half the maximum transform width, i.e. `half * stride`. -/
theorem twiddle_window_fits (half stride offset count : Nat) (stridePos : 0 < stride)
    (fits : offset + count ≤ half) :
    ∀ j < count, (offset + j) * stride < half * stride := by
  intro j hj
  exact Nat.mul_lt_mul_of_pos_right (by omega) stridePos

/-- The first-width case is the existing width-two pass on one adjacent pair. -/
theorem width_two_is_first_pass (lo hi twiddle : ZK60.Exec.Fp) (stride : Nat) :
    (let pair := passSpec [lo] [hi] [twiddle] stride 0
     pair.1 ++ pair.2) = BatCpuFirstPass.passSpec [lo, hi] twiddle 1 0 [] := by
  simp [passSpec, butterflyAt, BatCpuFirstPass.passSpec]

/-- Concatenating all width-two groups gives the existing adjacent-pair traversal. -/
theorem width_two_groups_refine (rows : List ZK60.Exec.Fp) (twiddle : ZK60.Exec.Fp)
    (stride remaining first : Nat) (prefixValues : List ZK60.Exec.Fp) :
    prefixValues ++ (List.range' first remaining).flatMap
      (fun j =>
        let group := passSpec [rows[2 * j]!] [rows[2 * j + 1]!] [twiddle] stride 0
        group.1 ++ group.2) =
    BatCpuFirstPass.passSpec rows twiddle remaining first prefixValues := by
  induction remaining generalizing first prefixValues with
  | zero => simp [BatCpuFirstPass.passSpec]
  | succ remaining ih =>
    rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc,
      width_two_is_first_pass, ih]
    rfl

#print axioms proposed_forward_width_pass_refines
#print axioms twiddle_window_fits
#print axioms width_two_is_first_pass
#print axioms width_two_groups_refine

end CpuNttWidthPass
