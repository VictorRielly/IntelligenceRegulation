import BatCpuFirstPass.Funs
import FieldBridge

namespace BatCpuFirstPass

open Aeneas Aeneas.Std Result ControlFlow bat_cpu_first_pass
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

/-- The width-two pair of the shared NTT butterfly, in existing executable field arithmetic. -/
def butterfly (lo hi twiddle : ZK60.Exec.Fp) : ZK60.Exec.Fp × ZK60.Exec.Fp :=
  let weighted := hi.mul twiddle
  (lo.add weighted, lo.sub weighted)

theorem cpu_butterfly_refines (lo hi twiddle : Fp) :
    cpu_butterfly lo hi twiddle =
      ok ((butterfly (toExecFp lo) (toExecFp hi) (toExecFp twiddle)).1 |> ofExecFp,
          (butterfly (toExecFp lo) (toExecFp hi) (toExecFp twiddle)).2 |> ofExecFp) := by
  simp [cpu_butterfly, sameMul, D102.FieldBridge.Fp.mul_eq, sameAdd, D102.FieldBridge.Fp.add_eq,
    sameSub, D102.FieldBridge.Fp.sub_eq, butterfly]

/-- The serial width-two traversal over complete consecutive pairs, given the first twiddle. -/
def passSpec (rows : List ZK60.Exec.Fp) (twiddle : ZK60.Exec.Fp) :
    Nat → Nat → List ZK60.Exec.Fp → List ZK60.Exec.Fp
  | 0, _, prefixValues => prefixValues
  | remaining + 1, pair, prefixValues =>
    let next := butterfly (rows[2 * pair]!) (rows[2 * pair + 1]!) twiddle
    passSpec rows twiddle remaining (pair + 1) (prefixValues ++ [next.1, next.2])

private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem pass_loop_result (rows : Slice Fp) (twiddle : Fp) (pairs : Std.Usize)
    (bounds : 2 * pairs.val ≤ rows.length) (remaining : Nat) :
    ∀ (pair : Std.Usize) (output : alloc.vec.Vec Fp),
    pair.val + remaining = pairs.val → output.val.length = 2 * pair.val →
    ∃ result, proposed_cpu_first_pass_loop rows twiddle pairs output pair = ok result ∧
      result.val.map toExecFp =
        passSpec (rows.val.map toExecFp) (toExecFp twiddle) remaining pair.val (output.val.map toExecFp) := by
  induction remaining with
  | zero =>
    intro pair output count _
    have atEnd : ¬ pair < pairs := by change ¬ pair.val < pairs.val; omega
    refine ⟨output, ?_, rfl⟩
    unfold proposed_cpu_first_pass_loop
    rw [loop]
    simp [proposed_cpu_first_pass_loop.body, atEnd]
  | succ remaining ih =>
    intro pair output count size
    have hasNext : pair < pairs := by change pair.val < pairs.val; omega
    have available : rows.length ≤ Usize.max := rows.length_ineq
    have mulBound : (2#usize).val * pair.val ≤ Usize.max := by
      change 2 * pair.val ≤ Usize.max
      omega
    obtain ⟨index, runMul, indexVal⟩ := spec_success (Usize.mul_spec mulBound)
    change index.val = 2 * pair.val at indexVal
    have loBound : index.val < rows.length := by omega
    obtain ⟨lo, runLo, loVal⟩ := spec_success (Slice.index_usize_spec rows index loBound)
    have addBound : index.val + (1#usize).val ≤ Usize.max := by
      change index.val + 1 ≤ Usize.max
      omega
    obtain ⟨right, runAdd, rightVal⟩ := spec_success (Usize.add_spec addBound)
    change right.val = index.val + 1 at rightVal
    have hiBound : right.val < rows.length := by omega
    obtain ⟨hi, runHi, hiVal⟩ := spec_success (Slice.index_usize_spec rows right hiBound)
    let values := butterfly (toExecFp lo) (toExecFp hi) (toExecFp twiddle)
    have runButterfly : cpu_butterfly lo hi twiddle = ok (ofExecFp values.1, ofExecFp values.2) :=
      cpu_butterfly_refines lo hi twiddle
    obtain ⟨one, pushOne, oneVal⟩ := spec_success
      (alloc.vec.Vec.push_spec output (ofExecFp values.1) (by omega))
    have oneLength : one.val.length = 2 * pair.val + 1 := by simp [oneVal, size]
    obtain ⟨two, pushTwo, twoVal⟩ := spec_success
      (alloc.vec.Vec.push_spec one (ofExecFp values.2) (by omega))
    have nextBound : pair.val + (1#usize).val ≤ Usize.max := by
      change pair.val + 1 ≤ Usize.max
      omega
    obtain ⟨nextPair, runNext, nextVal⟩ := spec_success (Usize.add_spec nextBound)
    change nextPair.val = pair.val + 1 at nextVal
    have twoLength : two.val.length = 2 * nextPair.val := by
      simp only [twoVal, List.length_append, List.length_singleton, oneLength, nextVal]
      omega
    obtain ⟨result, runRest, resultVal⟩ :=
      ih nextPair two (by omega) twoLength
    refine ⟨result, ?_, ?_⟩
    · unfold proposed_cpu_first_pass_loop
      rw [loop]
      simp [proposed_cpu_first_pass_loop.body, hasNext, runMul, runLo, runAdd, runHi,
        runButterfly, pushOne, pushTwo, runNext]
      exact runRest
    · have loModel : (rows.val.map toExecFp)[2 * pair.val]! = toExecFp lo := by
        have valid : 2 * pair.val < rows.val.length := by simpa only [indexVal] using loBound
        rw [loVal]
        simp [indexVal, List.getElem?_eq_getElem valid]
      have hiModel : (rows.val.map toExecFp)[2 * pair.val + 1]! = toExecFp hi := by
        have valid : 2 * pair.val + 1 < rows.val.length := by
          simpa only [rightVal, indexVal] using hiBound
        rw [hiVal]
        simp [rightVal, indexVal, List.getElem?_eq_getElem valid]
      simpa [passSpec, loModel, hiModel, twoVal, oneVal, List.map_append, List.append_assoc,
        nextVal, values] using resultVal

/-- Correspondence for an already bit-reversed buffer and the established first twiddle.
    Only complete pairs are traversed. The production NTT passes complete rows. -/
theorem proposed_cpu_first_pass_refines (rows : Slice Fp) (twiddle : Fp) :
    (do
      let output ← proposed_cpu_first_pass rows twiddle
      ok (output.val.map toExecFp)) =
    ok (passSpec (rows.val.map toExecFp) (toExecFp twiddle) (rows.length / 2) 0 []) := by
  obtain ⟨pairs, runDiv, pairCount⟩ := UScalar.div_spec (Slice.len rows) (y := 2#usize) (by decide)
  have pairCount' : pairs.val = rows.length / 2 := by simpa using pairCount
  have fits : 2 * pairs.val ≤ rows.length := by omega
  obtain ⟨output, run, agrees⟩ := pass_loop_result rows twiddle pairs fits pairs.val
    0#usize (alloc.vec.Vec.new Fp) (by simp) (by rfl)
  simp [proposed_cpu_first_pass, runDiv, run, agrees, pairCount']

#print axioms cpu_butterfly_refines
#print axioms proposed_cpu_first_pass_refines

end BatCpuFirstPass
