import CpuNttTwiddles.Funs
import FieldBridge
import ZK60Formal.B6bTowerExec
import ZK60Formal.ExecOpeningCode

namespace CpuNttTwiddles

open Aeneas Aeneas.Std Result ControlFlow cpu_ntt_twiddles
open D102.FieldBridge (toExecFp ofExecFp)

private theorem sameP : P = field_spike.field.P := by
  rw [P, field_spike.field.P]

private theorem sameEpsilon : EPSILON = field_spike.field.EPSILON := by
  rw [EPSILON, field_spike.field.EPSILON]

private theorem sameNew (x : Std.U64) : Fp.new x = field_spike.field.Fp.new x := by
  simp only [Fp.new, field_spike.field.Fp.new, sameP]

private theorem sameReduce (x : Std.U128) : reduce128 x = field_spike.field.reduce128 x := by
  simp only [reduce128, field_spike.field.reduce128, sameEpsilon, sameNew]

private theorem sameMul (x y : Fp) : Fp.mul x y = field_spike.field.Fp.mul x y := by
  simp only [Fp.mul, field_spike.field.Fp.mul, sameReduce]

open ZK60.Exec (P64)
open ZK60.B6b.TowerExec (twoAdicRoot)
open ZK60.Circuit (GF gP)
open ZK60.Exec (rootGF gP_div_two_pow)

private theorem sameOne : Fp.ONE = field_spike.field.Fp.ONE := by
  rw [Fp.ONE, field_spike.field.Fp.ONE]

private theorem sameSquare (a : Fp) : Fp.square a = field_spike.field.Fp.square a := by
  simp only [Fp.square, field_spike.field.Fp.square, sameMul]

private theorem samePow (a : Fp) (e : Std.U64) :
    Fp.pow a e = field_spike.field.Fp.pow a e := by
  simp only [Fp.pow, field_spike.field.Fp.pow, sameOne, Fp.pow_loop, field_spike.field.Fp.pow_loop,
    Fp.pow_loop.body, field_spike.field.Fp.pow_loop.body, sameMul, sameSquare]

private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem adicityVal : TWO_ADICITY.val = 32 := by rw [TWO_ADICITY]; decide

/-- At every supported order, extraction returns the existing executable Lean root. -/
theorem two_adic_root_refines (k : Std.U32) (hk : k.val ≤ 32) :
    Fp.two_adic_root k = ok (ofExecFp (twoAdicRoot k.val)) := by
  have hAdic : k ≤ TWO_ADICITY := by change k.val ≤ TWO_ADICITY.val; simpa [adicityVal]
  have hSub : P - 1#u64 = ok 18446744069414584320#u64 := by rw [P]; rfl
  have hShift : 18446744069414584320#u64 >>> TWO_ADICITY = ok 4294967295#u64 := by
    rw [TWO_ADICITY]; rfl
  obtain ⟨delta, runDelta, deltaVal, _⟩ := spec_success (U32.sub_spec hAdic)
  rw [adicityVal] at deltaVal
  obtain ⟨exponent, runExponent, expVal, _⟩ := spec_success
    (U64.ShiftLeft_spec (1#u64) delta (by rw [deltaVal]; omega))
  have expEq : UInt64.ofBitVec exponent.bv = UInt64.ofNat (2 ^ (32 - k.val)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofBitVec]
    change exponent.val = _
    simpa [deltaVal, Nat.shiftLeft_eq, show (1#u64).val = 1 from rfl,
      U64.size, U64.numBits] using expVal
  have r32 : (toExecFp GENERATOR).pow (UInt64.ofBitVec (4294967295#u64).bv) =
      (ZK60.Exec.Fp.pow ⟨7⟩ ((P64 - 1) >>> 32)) := by
    have hGen : toExecFp GENERATOR = ⟨7⟩ := by rw [GENERATOR]; rfl
    rw [hGen]
    rfl
  simp only [Fp.two_adic_root, massert, hAdic, ↓reduceIte, hSub, bind_ok, hShift,
    runDelta, runExponent, samePow, D102.FieldBridge.Fp.pow_eq, r32,
    D102.FieldBridge.toExecFp_ofExecFp, expEq, twoAdicRoot]

private theorem execRoot_toGF {k : Nat} (hk : k ≤ 32) : (twoAdicRoot k).toGF = rootGF k := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - k))).toNat = 2 ^ (32 - k) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le 32 k)) (by decide)
  rw [twoAdicRoot, ZK60.Exec.Fp.toGF_pow, ZK60.Exec.Fp.toGF_pow, h1, h2, rootGF,
    gP_div_two_pow hk, Nat.mul_comm (2 ^ (32 - k)) 4294967295, pow_mul,
    show (⟨7⟩ : ZK60.Exec.Fp) = ZK60.Exec.seven from rfl, ZK60.Exec.seven_toGF]

private theorem twiddle_loop (w : Fp) (count : Std.Usize) (remaining : Nat) :
    ∀ (j : Std.Usize) (out : alloc.vec.Vec Fp) (cur : Fp),
      j.val + remaining = count.val → out.val.length = j.val →
      (toExecFp cur).toGF = (toExecFp w).toGF ^ j.val →
      ∃ result, proposed_forward_twiddles_loop w count out cur j = ok result ∧
        result.val.map (fun x => (toExecFp x).toGF) =
          out.val.map (fun x => (toExecFp x).toGF) ++
            (List.range' j.val remaining).map (fun i => (toExecFp w).toGF ^ i) := by
  induction remaining with
  | zero =>
    intro j out cur countEq _ _
    have atEnd : ¬ j < count := by change ¬ j.val < count.val; omega
    refine ⟨out, ?_, by simp⟩
    unfold proposed_forward_twiddles_loop
    rw [loop]
    simp [proposed_forward_twiddles_loop.body, atEnd]
  | succ remaining ih =>
    intro j out cur countEq size curPower
    have hasNext : j < count := by change j.val < count.val; omega
    have fits : count.val ≤ Usize.max := by scalar_tac
    obtain ⟨pushed, runPush, pushedVal⟩ := spec_success
      (alloc.vec.Vec.push_spec out cur (by omega))
    have addBound : j.val + (1#usize).val ≤ Usize.max := by
      change j.val + 1 ≤ Usize.max
      omega
    obtain ⟨next, runNext, nextVal⟩ := spec_success (Usize.add_spec addBound)
    change next.val = j.val + 1 at nextVal
    let curNext := ofExecFp ((toExecFp cur).mul (toExecFp w))
    have curNextPower : (toExecFp curNext).toGF = (toExecFp w).toGF ^ next.val := by
      simp [curNext, ZK60.Exec.Fp.toGF_mul, curPower, nextVal, pow_succ]
    obtain ⟨result, runRest, resultVal⟩ := ih next pushed curNext (by omega)
      (by simp [pushedVal, size, nextVal]) curNextPower
    refine ⟨result, ?_, ?_⟩
    · have runBody : proposed_forward_twiddles_loop.body w count out cur j =
          ok (cont (pushed, curNext, next)) := by
        simp only [proposed_forward_twiddles_loop.body, hasNext, ↓reduceIte, runPush, bind_ok,
          sameMul, D102.FieldBridge.Fp.mul_eq, runNext, curNext]
      unfold proposed_forward_twiddles_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · simpa [List.range'_succ, pushedVal, curPower, nextVal] using resultVal

/-- The forward table has the shipped length and stores the natural-order powers of the Lean root. -/
theorem proposed_forward_twiddles_refines (k : Std.U32) (hk : k.val ≤ 32)
    (hPlatform : k.val < System.Platform.numBits) :
    (do
      let out ← proposed_forward_twiddles k
      ok (out.val.map (fun x => (toExecFp x).toGF))) =
    ok ((List.range' 0 (max 1 (2 ^ k.val / 2))).map (fun i => rootGF k.val ^ i)) := by
  have hSmall : 2 ^ k.val < Usize.size := by
    rw [Usize.size, Usize.numBits]
    change 2 ^ k.val < 2 ^ System.Platform.numBits
    exact Nat.pow_lt_pow_right (by decide) hPlatform
  obtain ⟨len, runShift, lenVal, _⟩ := spec_success
    (Usize.ShiftLeft_spec (1#usize) k hPlatform)
  have lenVal' : len.val = 2 ^ k.val := by
    simpa [Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.mod_eq_of_lt hSmall] using lenVal
  obtain ⟨half, runDiv, halfVal⟩ := UScalar.div_spec len (y := 2#usize) (by decide)
  have halfVal' : half.val = 2 ^ k.val / 2 := by simpa [lenVal'] using halfVal
  let count := if half < 1#usize then 1#usize else half
  have countVal : count.val = max 1 (2 ^ k.val / 2) := by
    by_cases h : half < 1#usize
    · have hn : 2 ^ k.val / 2 < 1 := by simpa [← halfVal'] using h
      simp [count, h, max_eq_left (Nat.le_of_lt hn)]
    · have hn : 1 ≤ 2 ^ k.val / 2 := by rw [← halfVal']; exact Nat.le_of_not_gt h
      simp [count, h, halfVal', max_eq_right hn]
  let w := ofExecFp (twoAdicRoot k.val)
  obtain ⟨result, run, agrees⟩ := twiddle_loop w count count.val 0#usize
    (alloc.vec.Vec.with_capacity Fp count) Fp.ONE (by simp) (by rfl)
    (by simp [sameOne, D102.FieldBridge.ONE_eq, ZK60.Exec.Fp.one_toGF])
  have chooseCount : (if half < 1#usize then ok 1#usize else ok half) = ok count := by
    simp [count]; split <;> rfl
  unfold proposed_forward_twiddles
  rw [two_adic_root_refines k hk, bind_ok, runShift, bind_ok, runDiv, bind_ok, chooseCount, bind_ok]
  change (do
    let out ← proposed_forward_twiddles_loop w count (alloc.vec.Vec.with_capacity Fp count) Fp.ONE 0#usize
    ok (out.val.map (fun x => (toExecFp x).toGF))) = _
  rw [run]
  simp [agrees, alloc.vec.Vec.with_capacity, w, execRoot_toGF hk, countVal]

#print axioms two_adic_root_refines
#print axioms proposed_forward_twiddles_refines

end CpuNttTwiddles
