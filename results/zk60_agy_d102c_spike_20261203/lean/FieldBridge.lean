/-
D102(c) P0 Spike: Bridge proofs linking Aeneas-extracted `field.rs` (`FieldSpikeWhile.lean`)
to our existing executable model `ZK60Formal.ExecField` (`ZK60.Exec.Fp`, `ZK60.Exec.Fp2`)
and Mathlib's `GF = ZMod gP` / `K = GF[u]/(u^2 - 7)` inside Lean v4.34.1.
-/
import Aeneas
import FieldSpikeWhile
import ZK60Formal.ExecField

namespace D102.FieldBridge

open Aeneas Aeneas.Std Result
open field_spike.field
open ZK60.Exec (P64 EPS)

/-- Exact BitVec-64 bijection between Aeneas `field.Fp` (`Std.U64`) and `ZK60.Exec.Fp` (`UInt64`). -/
def toExecFp (a : Fp) : ZK60.Exec.Fp := ⟨UInt64.ofBitVec a.bv⟩
def ofExecFp (a : ZK60.Exec.Fp) : Fp := ⟨a.v.toBitVec⟩

def toExecFp2 (a : Fp2) : ZK60.Exec.Fp2 := ⟨toExecFp a.c0, toExecFp a.c1⟩
def ofExecFp2 (a : ZK60.Exec.Fp2) : Fp2 := ⟨ofExecFp a.c0, ofExecFp a.c1⟩

@[simp] theorem toExecFp_ofExecFp (a : ZK60.Exec.Fp) : toExecFp (ofExecFp a) = a := by
  cases a; rfl

@[simp] theorem ofExecFp_toExecFp (a : Fp) : ofExecFp (toExecFp a) = a := by
  cases a; rfl

@[simp] theorem toExecFp2_ofExecFp2 (a : ZK60.Exec.Fp2) : toExecFp2 (ofExecFp2 a) = a := by
  cases a; simp [toExecFp2, ofExecFp2]

@[simp] theorem ofExecFp2_toExecFp2 (a : Fp2) : ofExecFp2 (toExecFp2 a) = a := by
  cases a; simp [toExecFp2, ofExecFp2]

theorem toExecFp_toNat (a : Fp) : (toExecFp a).v.toNat = a.val := rfl

theorem uscalar_eq_of_bv {ty} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simpa using h

theorem fp_eq_iff (a b : Fp) : a = b ↔ toExecFp a = toExecFp b := by
  constructor
  · intro h; rw [h]
  · intro h; have := congrArg ofExecFp h; simpa using this

theorem fp2_eq_iff (a b : Fp2) : a = b ↔ toExecFp2 a = toExecFp2 b := by
  constructor
  · intro h; rw [h]
  · intro h; have := congrArg ofExecFp2 h; simpa using this

theorem P_bv : P.bv = P64.toBitVec := by unfold P; decide
theorem P_val : P.val = P64.toNat := by unfold P; decide
theorem EPS_bv : EPSILON.bv = EPS.toBitVec := by unfold EPSILON; decide
theorem EPS_val : EPSILON.val = 2 ^ 32 - 1 := by unfold EPSILON; decide
theorem NONRESIDUE_eq : toExecFp NONRESIDUE = ZK60.Exec.seven := by unfold NONRESIDUE; decide
theorem ZERO_eq : toExecFp Fp.ZERO = ZK60.Exec.Fp.zero := by unfold Fp.ZERO; decide
theorem ONE_eq : toExecFp Fp.ONE = ZK60.Exec.Fp.one := by unfold Fp.ONE; decide

private theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; norm_num

private theorem u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]; norm_num

private theorem uscalar_inBounds_of_le_max {ty} {n : Nat} (h : n ≤ UScalar.max ty) :
    UScalar.inBounds ty n := by
  simp only [UScalar.max] at h
  have hpos : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  change n < 2 ^ ty.numBits
  omega

private theorem uscalar_sub_ok {ty} (x y : UScalar ty) (hle : y.val ≤ x.val) :
    x - y = ok ⟨x.bv - y.bv⟩ := by
  show UScalar.sub x y = _
  unfold UScalar.sub
  have hnotlt : ¬ x.val < y.val := Nat.not_lt.mpr hle
  simp only [hnotlt, ↓reduceIte]
  congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub_of_le hle]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt)

private theorem uscalar_mul_ok {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    x * y = ok ⟨x.bv * y.bv⟩ := by
  show UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt Result.ofOption
  have hin : UScalar.inBounds ty (x.val * y.val) := uscalar_inBounds_of_le_max h
  have hcb : UScalar.check_bounds ty (x.val * y.val) :=
    (UScalar.check_bounds_eq_inBounds ty _).mpr hin
  simp only [hcb, ↓reduceDIte]
  congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
  simp only [UScalar.ofNatCore, BitVec.toNat_mul]
  exact (Nat.mod_eq_of_lt hin).symm

private theorem uscalar_shr_ok {ty tys} (x : UScalar ty) (s : IScalar tys)
    (hge : s.val ≥ 0) (hlt : s.val.toNat < ty.numBits) :
    x >>> s = ok ⟨x.bv.ushiftRight s.val.toNat⟩ := by
  show UScalar.shiftRight_IScalar x s = _
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight
  simp only [hge, ↓reduceIte, hlt]

theorem Fp.new_eq (v : Std.U64) :
    Fp.new v = ok (ofExecFp (ZK60.Exec.Fp.new (UInt64.ofBitVec v.bv))) := by
  unfold Fp.new ZK60.Exec.Fp.new
  by_cases h : v ≥ P
  · have hge : UInt64.ofBitVec v.bv ≥ P64 := by
      show P64.toNat ≤ v.val
      rw [← P_val]; exact h
    simp only [h, ↓reduceIte, hge]
    rw [uscalar_sub_ok v P h, bind_ok]
    congr 1; apply uscalar_eq_of_bv; simp only [ofExecFp, P_bv]; rfl
  · have hnge : ¬ (UInt64.ofBitVec v.bv ≥ P64) := by
      intro hc; apply h; show P.val ≤ v.val; rw [P_val]; exact hc
    simp only [h, ↓reduceIte, hnge]
    rfl

theorem Fp.add_eq (a b : Fp) :
    Fp.add a b = ok (ofExecFp ((toExecFp a).add (toExecFp b))) := by
  unfold Fp.add ZK60.Exec.Fp.add
  simp only [lift, bind_ok]
  rcases hp : core.num.U64.overflowing_add a b with ⟨r, c⟩
  simp only [uncurry_apply_pair]
  have hadd : r.bv = (toExecFp a).v.toBitVec + (toExecFp b).v.toBitVec := by
    have h1 : r = (core.num.U64.overflowing_add a b).1 := (congrArg Prod.fst hp).symm
    rw [h1]; rfl
  have hcarry : c = true ↔ (toExecFp a).v + (toExecFp b).v < (toExecFp a).v := by
    have ho := core.num.U64.overflowing_add_eq a b
    rw [hp, u64_max_eq] at ho
    dsimp only at ho
    have h1 : ((toExecFp a).v + (toExecFp b).v).toNat = (a.val + b.val) % 2 ^ 64 := UInt64.toNat_add _ _
    have ha : a.val < 2 ^ 64 := a.bv.isLt
    have hb : b.val < 2 ^ 64 := b.bv.isLt
    rw [UInt64.lt_iff_toNat_lt, h1, toExecFp_toNat]
    split_ifs at ho with hgt
    · simp only [ho.2, true_iff]; omega
    · simp only [ho.2, Bool.false_eq_true, false_iff]; omega
  by_cases hc : c = true
  · have hc' := hcarry.mp hc
    simp only [hc, ↓reduceIte, hc', bind_ok]
    rw [Fp.new_eq]
    refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add,
      core.num.U64.wrapping_add_bv_eq, hadd, EPS_bv]
  · have hcf : c = false := Bool.eq_false_iff.mpr hc
    have hnc' : ¬ ((toExecFp a).v + (toExecFp b).v < (toExecFp a).v) := fun h => hc (hcarry.mpr h)
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, hnc', bind_ok]
    rw [Fp.new_eq]
    refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, hadd]

theorem Fp.sub_eq (a b : Fp) :
    Fp.sub a b = ok (ofExecFp ((toExecFp a).sub (toExecFp b))) := by
  unfold Fp.sub ZK60.Exec.Fp.sub
  simp only [lift, bind_ok]
  rcases hp : core.num.U64.overflowing_sub a b with ⟨r, bor⟩
  simp only [uncurry_apply_pair]
  have hsub : r.bv = (toExecFp a).v.toBitVec - (toExecFp b).v.toBitVec := by
    have h1 : r = (core.num.U64.overflowing_sub a b).1 := (congrArg Prod.fst hp).symm
    rw [h1]; rfl
  have hbor : bor = true ↔ (toExecFp a).v < (toExecFp b).v := by
    have ho := core.num.U64.overflowing_sub_eq a b
    rw [hp] at ho
    dsimp only at ho
    rw [UInt64.lt_iff_toNat_lt, toExecFp_toNat, toExecFp_toNat]
    split_ifs at ho with hlt
    · simp only [ho.2, true_iff]; exact hlt
    · simp only [ho.2, Bool.false_eq_true, false_iff]; exact hlt
  by_cases hb : bor = true
  · have hb' := hbor.mp hb
    simp only [hb, ↓reduceIte, hb', lift, bind_ok]
    congr 1; apply uscalar_eq_of_bv
    change (core.num.U64.wrapping_sub r EPSILON).bv = ((toExecFp a).v - (toExecFp b).v - EPS).toBitVec
    simp only [core.num.U64.wrapping_sub_bv_eq, UInt64.toBitVec_sub, hsub, EPS_bv]
  · have hbf : bor = false := Bool.eq_false_iff.mpr hb
    have hnb' : ¬ ((toExecFp a).v < (toExecFp b).v) := fun h => hb (hbor.mpr h)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hnb']
    congr 1; apply uscalar_eq_of_bv
    change r.bv = ((toExecFp a).v - (toExecFp b).v).toBitVec
    simp only [UInt64.toBitVec_sub, hsub]

theorem Fp.neg_eq (a : Fp) (ha : (toExecFp a).Canon) :
    Fp.neg a = ok (ofExecFp (toExecFp a).neg) := by
  unfold Fp.neg ZK60.Exec.Fp.neg
  by_cases h0 : a = 0#u64
  · subst h0
    have h0' : (toExecFp 0#u64).v = 0 := by decide
    simp only [↓reduceIte, h0', ofExecFp_toExecFp]
  · have h0' : (toExecFp a).v ≠ 0 := by
      intro hc; apply h0; rw [fp_eq_iff]; cases a; simpa [toExecFp] using hc
    simp only [h0, ↓reduceIte, h0']
    have hle : a.val ≤ P.val := by
      rw [P_val]
      unfold ZK60.Exec.Fp.Canon at ha
      rw [toExecFp_toNat, ZK60.Exec.Fp.gP_val] at ha
      rw [ZK60.Exec.P64_toNat]; omega
    rw [uscalar_sub_ok P a hle, bind_ok]
    apply congrArg ok; apply uscalar_eq_of_bv
    change P.bv - a.bv = (P64 - (toExecFp a).v).toBitVec
    simp only [UInt64.toBitVec_sub, P_bv]; rfl

theorem reduce128_eq (x : Std.U128) :
    reduce128 x = ok (ofExecFp (ZK60.Exec.Fp.reduce128 x.val)) := by
  unfold reduce128 ZK60.Exec.Fp.reduce128
  simp only [lift, bind_ok]
  have hsh64 : x >>> 64#i32 = ok (⟨x.bv.ushiftRight 64⟩ : Std.U128) := by
    have h := uscalar_shr_ok x 64#i32 (by decide) (by decide)
    have hnat : (64#i32).val.toNat = 64 := by decide
    simpa [hnat] using h
  rw [hsh64, bind_ok]
  set xlo : Std.U64 := UScalar.cast .U64 x
  set xhi : Std.U64 := UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : Std.U128)
  have hsh32 : xhi >>> 32#i32 = ok (⟨xhi.bv.ushiftRight 32⟩ : Std.U64) := by
    have h := uscalar_shr_ok xhi 32#i32 (by decide) (by decide)
    have hnat : (32#i32).val.toNat = 32 := by decide
    simpa [hnat] using h
  rw [hsh32, bind_ok]
  set xhihi : Std.U64 := ⟨xhi.bv.ushiftRight 32⟩
  set xhilo : Std.U64 := xhi &&& EPSILON
  have hlo_eq : UInt64.ofBitVec xlo.bv = ZK60.Exec.Fp.lo64 x.val := by
    apply UInt64.toNat_inj.mp
    change (x.bv.setWidth 64).toNat = (UInt64.ofNat x.val).toNat
    rw [BitVec.toNat_setWidth, UInt64.toNat_ofNat']; rfl
  have hhi_eq : UInt64.ofBitVec xhi.bv = ZK60.Exec.Fp.hi64 x.val := by
    apply UInt64.toNat_inj.mp
    change ((x.bv >>> (64 : ℕ)).setWidth 64).toNat = (UInt64.ofNat (x.val >>> 64)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt64.toNat_ofNat']; rfl
  have hmul_noovf : xhilo.val * EPSILON.val ≤ UScalar.max .U64 := by
    have h1 : xhilo.val ≤ 2 ^ 32 - 1 := by
      have : xhilo.val = xhi.val &&& EPSILON.val := BitVec.toNat_and xhi.bv EPSILON.bv
      rw [this, EPS_val, Nat.and_two_pow_sub_one_eq_mod]
      have := Nat.mod_lt xhi.val (by norm_num : 0 < 2 ^ 32)
      omega
    rw [EPS_val, u64_max_eq]
    calc xhilo.val * (2 ^ 32 - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ 64 - 1 := by norm_num
  have ht1_ok : xhilo * EPSILON = ok ⟨xhilo.bv * EPSILON.bv⟩ :=
    uscalar_mul_ok xhilo EPSILON hmul_noovf
  have ht1_eq : UInt64.ofBitVec (xhilo.bv * EPSILON.bv) = ZK60.Exec.Fp.r128t1 (ZK60.Exec.Fp.hi64 x.val) := by
    rw [← hhi_eq]
    apply UInt64.eq_of_toBitVec_eq
    simp [ZK60.Exec.Fp.r128t1, xhilo, EPS_bv]
  rcases hsub : core.num.U64.overflowing_sub xlo xhihi with ⟨t0, borrow⟩
  simp only [uncurry_apply_pair]
  have ht0_bv : t0.bv = xlo.bv - xhihi.bv := by
    have h1 : t0 = (core.num.U64.overflowing_sub xlo xhihi).1 := (congrArg Prod.fst hsub).symm
    rw [h1]; rfl
  have hbor : borrow = true ↔ UInt64.ofBitVec xlo.bv < UInt64.ofBitVec xhihi.bv := by
    have ho := core.num.U64.overflowing_sub_eq xlo xhihi
    rw [hsub] at ho; dsimp only at ho
    rw [UInt64.lt_iff_toNat_lt]
    split_ifs at ho with hlt
    · simp only [ho.2, true_iff]; exact hlt
    · simp only [ho.2, Bool.false_eq_true, false_iff]; exact hlt
  set t01 : Std.U64 := if borrow = true then core.num.U64.wrapping_sub t0 EPSILON else t0
  have ht01_bind : (if borrow = true then ok (core.num.U64.wrapping_sub t0 EPSILON) else ok t0) = ok t01 := by
    by_cases h : borrow = true <;> simp [t01, h]
  have ht0_eq : UInt64.ofBitVec t01.bv = ZK60.Exec.Fp.r128t0 (ZK60.Exec.Fp.lo64 x.val) (ZK60.Exec.Fp.hi64 x.val) := by
    rw [← hlo_eq, ← hhi_eq]
    unfold ZK60.Exec.Fp.r128t0
    have hhh : UInt64.ofBitVec xhihi.bv = UInt64.ofBitVec xhi.bv >>> 32 := by
      apply UInt64.toNat_inj.mp
      simp [xhihi, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [← hhh]
    by_cases hb : borrow = true
    · have hb' := hbor.mp hb
      simp only [t01, hb, ↓reduceIte, hb']
      apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_sub,
        core.num.U64.wrapping_sub_bv_eq, ht0_bv, EPS_bv]
    · have hbf := Bool.eq_false_iff.mpr hb
      have hnb' : ¬ (UInt64.ofBitVec xlo.bv < UInt64.ofBitVec xhihi.bv) := fun h => hb (hbor.mpr h)
      simp only [t01, hbf, Bool.false_eq_true, ↓reduceIte, hnb']
      apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_sub, ht0_bv]
  rw [ht01_bind, bind_ok, ht1_ok, bind_ok]
  set t1 : Std.U64 := ⟨xhilo.bv * EPSILON.bv⟩
  rcases hadd : core.num.U64.overflowing_add t01 t1 with ⟨res, carry⟩
  simp only [uncurry_apply_pair]
  have hres_bv : res.bv = t01.bv + t1.bv := by
    have h1 : res = (core.num.U64.overflowing_add t01 t1).1 := (congrArg Prod.fst hadd).symm
    rw [h1]; rfl
  have hcarry : carry = true ↔ UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv < UInt64.ofBitVec t01.bv := by
    have ho := core.num.U64.overflowing_add_eq t01 t1
    rw [hadd, u64_max_eq] at ho; dsimp only at ho
    have h1 : (UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv).toNat = (t01.val + t1.val) % 2 ^ 64 :=
      UInt64.toNat_add _ _
    have ht01v : (UInt64.ofBitVec t01.bv).toNat = t01.val := rfl
    have ha : t01.val < 2 ^ 64 := t01.bv.isLt
    have hb : t1.val < 2 ^ 64 := t1.bv.isLt
    rw [UInt64.lt_iff_toNat_lt, h1, ht01v]
    split_ifs at ho with hgt
    · simp only [ho.2, true_iff]; omega
    · simp only [ho.2, Bool.false_eq_true, false_iff]; omega
  set res1 : Std.U64 := if carry = true then core.num.U64.wrapping_add res EPSILON else res
  have hres1_bind : (if carry = true then ok (core.num.U64.wrapping_add res EPSILON) else ok res) = ok res1 := by
    by_cases h : carry = true <;> simp [res1, h]
  rw [hres1_bind, bind_ok, Fp.new_eq]
  refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
  rw [← ht0_eq, ← ht1_eq]
  have ht1_bv : t1.bv = xhilo.bv * EPSILON.bv := rfl
  rw [← ht1_bv]
  unfold ZK60.Exec.Fp.r128res
  by_cases hc : carry = true
  · have hc' := hcarry.mp hc
    simp only [res1, hc, ↓reduceIte, hc']
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, core.num.U64.wrapping_add_bv_eq, hres_bv, EPS_bv]
  · have hcf := Bool.eq_false_iff.mpr hc
    have hnc' : ¬ (UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv < UInt64.ofBitVec t01.bv) :=
      fun h => hc (hcarry.mpr h)
    simp only [res1, hcf, Bool.false_eq_true, ↓reduceIte, hnc']
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, hres_bv]

theorem Fp.from_u128_eq (x : Std.U128) :
    Fp.from_u128 x = ok (ofExecFp (ZK60.Exec.Fp.fromU128 x.val)) :=
  reduce128_eq x

theorem Fp.mul_eq (a b : Fp) :
    Fp.mul a b = ok (ofExecFp ((toExecFp a).mul (toExecFp b))) := by
  unfold Fp.mul ZK60.Exec.Fp.mul
  simp only [lift, bind_ok]
  set i : Std.U128 := UScalar.cast .U128 a
  set i1 : Std.U128 := UScalar.cast .U128 b
  have hi : i.val = a.val := by
    change (a.bv.setWidth 128).toNat = a.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans a.bv.isLt (by norm_num))
  have hi1 : i1.val = b.val := by
    change (b.bv.setWidth 128).toNat = b.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by norm_num))
  have hnoovf : i.val * i1.val ≤ UScalar.max .U128 := by
    rw [hi, hi1, u128_max_eq]
    have ha : a.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt a.bv.isLt
    have hb : b.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt b.bv.isLt
    calc a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul ha hb
      _ ≤ 2 ^ 128 - 1 := by norm_num
  rw [uscalar_mul_ok i i1 hnoovf, bind_ok, reduce128_eq]
  congr 3
  change (i.bv * i1.bv).toNat = a.bv.toNat * b.bv.toNat
  rw [BitVec.toNat_mul]
  change (i.val * i1.val) % 2 ^ 128 = a.val * b.val
  rw [hi, hi1]
  exact Nat.mod_eq_of_lt (by
    calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.bv.isLt b.bv.isLt
      _ = 2 ^ 128 := by norm_num)

theorem Fp.square_eq (a : Fp) :
    Fp.square a = ok (ofExecFp (toExecFp a).square) := Fp.mul_eq a a

theorem Fp.double_eq (a : Fp) :
    Fp.double a = ok (ofExecFp ((toExecFp a).add (toExecFp a))) := Fp.add_eq a a

theorem Fp.is_zero_eq (a : Fp) :
    Fp.is_zero a = ok ((toExecFp a).v == 0) := by
  unfold Fp.is_zero
  by_cases h : a = 0#u64
  · subst h
    have h0 : (toExecFp 0#u64).v == 0 := by decide
    simp [h0]
  · have h' : (toExecFp a).v ≠ 0 := by
      intro hc; apply h; rw [fp_eq_iff]; cases a; simpa [toExecFp] using hc
    simp [h, h']

theorem Fp.pow_loop_eq (e : Std.U64) (base acc : Fp) :
    Fp.pow_loop e base acc =
      ok (ofExecFp (ZK60.Exec.Fp.powAux (toExecFp base) (toExecFp acc) (UInt64.ofBitVec e.bv))) := by
  suffices ∀ n : ℕ, ∀ (e : Std.U64), e.val = n → ∀ (base acc : Fp),
      Fp.pow_loop e base acc =
        ok (ofExecFp (ZK60.Exec.Fp.powAux (toExecFp base) (toExecFp acc) (UInt64.ofBitVec e.bv))) from
    this e.val e rfl base acc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn base acc
    conv_lhs => unfold Fp.pow_loop; rw [loop]; dsimp only [Fp.pow_loop.body]
    rw [ZK60.Exec.Fp.powAux]
    by_cases h0 : e > 0#u64
    · have hne : UInt64.ofBitVec e.bv ≠ 0 := by
        intro hc
        have : e.val = 0 := by simpa using congrArg UInt64.toNat hc
        have : 0 < e.val := h0
        omega
      simp only [h0, ↓reduceIte, hne, _root_.dite_false]
      have hsh1 : e >>> 1#i32 = ok (⟨e.bv.ushiftRight 1⟩ : Std.U64) := by
        have h := uscalar_shr_ok e 1#i32 (by decide) (by decide)
        have hnat : (1#i32).val.toNat = 1 := by decide
        simpa [hnat] using h
      have hsh1_eq : UInt64.ofBitVec (e.bv.ushiftRight 1) = UInt64.ofBitVec e.bv >>> 1 := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hsh1_lt : (⟨e.bv.ushiftRight 1⟩ : Std.U64).val < n := by
        rw [← hn]
        change (e.bv >>> (1 : ℕ)).toNat < e.bv.toNat
        rw [BitVec.toNat_ushiftRight]
        have : 0 < e.bv.toNat := h0
        simp only [Nat.shiftRight_eq_div_pow]
        omega
      have hand_iff : (e &&& 1#u64) = 1#u64 ↔ (UInt64.ofBitVec e.bv &&& 1) = 1 := by
        constructor <;> intro h
        · apply UInt64.eq_of_toBitVec_eq; exact congrArg UScalar.bv h
        · apply uscalar_eq_of_bv; exact congrArg UInt64.toBitVec h
      conv_lhs => arg 1; simp only [lift, bind_ok]
      by_cases h1 : (e &&& 1#u64) = 1#u64
      · have h1' := hand_iff.mp h1
        simp only [h1, ↓reduceIte, h1']
        conv_lhs => arg 1; rw [Fp.mul_eq, bind_ok, Fp.square_eq, bind_ok, hsh1, bind_ok]
        rw [bind_ok]
        dsimp only
        change Fp.pow_loop ⟨e.bv.ushiftRight 1⟩ (ofExecFp (toExecFp base).square)
            (ofExecFp ((toExecFp acc).mul (toExecFp base))) = _
        rw [ih _ hsh1_lt _ rfl, toExecFp_ofExecFp, toExecFp_ofExecFp, hsh1_eq]
        rfl
      · have h1' : ¬ ((UInt64.ofBitVec e.bv &&& 1) = 1) := fun h => h1 (hand_iff.mpr h)
        simp only [h1, ↓reduceIte, h1']
        conv_lhs => arg 1; rw [bind_ok, Fp.square_eq, bind_ok, hsh1, bind_ok]
        rw [bind_ok]
        dsimp only
        change Fp.pow_loop ⟨e.bv.ushiftRight 1⟩ (ofExecFp (toExecFp base).square) acc = _
        rw [ih _ hsh1_lt _ rfl, toExecFp_ofExecFp, hsh1_eq]
        rfl
    · have heq : UInt64.ofBitVec e.bv = 0 := by
        apply UInt64.toNat_inj.mp
        have hle : ¬ (0 < e.val) := h0
        change e.val = 0
        omega
      simp only [h0, ↓reduceIte, heq, _root_.dite_true, bind_ok, ofExecFp_toExecFp]

theorem Fp.pow_eq (a : Fp) (e : Std.U64) :
    Fp.pow a e = ok (ofExecFp ((toExecFp a).pow (UInt64.ofBitVec e.bv))) := by
  unfold Fp.pow ZK60.Exec.Fp.pow
  rw [Fp.pow_loop_eq, ONE_eq]

theorem Fp.inv_eq (a : Fp) (h0 : a ≠ 0#u64) :
    Fp.inv a = ok (ofExecFp (toExecFp a).inv) := by
  unfold Fp.inv ZK60.Exec.Fp.inv
  have hne : (a != 0#u64) = true := bne_iff_ne.mpr h0
  simp only [massert, hne, ↓reduceIte, bind_ok]
  have hle : (2#u64).val ≤ P.val := by
    have hP : P.val = 18446744069414584321 := by rw [P_val]; decide
    have h2 : (2#u64).val = 2 := by scalar_tac
    omega
  rw [uscalar_sub_ok P 2#u64 hle, bind_ok, Fp.pow_eq]
  refine congrArg (fun u => ok (ofExecFp ((toExecFp a).pow u))) ?_
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, BitVec.toNat_sub_of_le hle]
  have h2 : (2#u64).val = 2 := by scalar_tac
  change P.val - (2#u64).val = (P64 - 2).toNat
  rw [P_val, h2]; decide

/-! ### Extension field `Fp2` bridge theorems -/

theorem Fp2.add_eq (a b : Fp2) :
    Fp2.add a b = ok (ofExecFp2 ((toExecFp2 a).add (toExecFp2 b))) := by
  unfold Fp2.add ZK60.Exec.Fp2.add
  simp [Fp.add_eq, ofExecFp2, toExecFp2]

theorem Fp2.sub_eq (a b : Fp2) :
    Fp2.sub a b = ok (ofExecFp2 ((toExecFp2 a).sub (toExecFp2 b))) := by
  unfold Fp2.sub ZK60.Exec.Fp2.sub
  simp [Fp.sub_eq, ofExecFp2, toExecFp2]

theorem Fp2.neg_eq (a : Fp2) (ha : (toExecFp2 a).Canon) :
    Fp2.neg a = ok (ofExecFp2 (toExecFp2 a).neg) := by
  unfold Fp2.neg ZK60.Exec.Fp2.neg
  simp [Fp.neg_eq _ ha.1, Fp.neg_eq _ ha.2, ofExecFp2, toExecFp2]

theorem Fp2.mul_eq (a b : Fp2) :
    Fp2.mul a b = ok (ofExecFp2 ((toExecFp2 a).mul (toExecFp2 b))) := by
  unfold Fp2.mul ZK60.Exec.Fp2.mul
  simp [Fp.mul_eq, Fp.add_eq, NONRESIDUE_eq, ofExecFp2, toExecFp2]

theorem Fp2.mul_base_eq (a : Fp2) (r : Fp) :
    Fp2.mul_base a r = ok (ofExecFp2 ((toExecFp2 a).mulBase (toExecFp r))) := by
  unfold Fp2.mul_base ZK60.Exec.Fp2.mulBase
  simp [Fp.mul_eq, ofExecFp2, toExecFp2]

theorem Fp2.add_base_eq (a : Fp2) (r : Fp) :
    Fp2.add_base a r = ok (ofExecFp2 ((toExecFp2 a).addBase (toExecFp r))) := by
  unfold Fp2.add_base ZK60.Exec.Fp2.addBase
  simp [Fp.add_eq, ofExecFp2, toExecFp2]

theorem Fp2.sub_base_eq (a : Fp2) (r : Fp) :
    Fp2.sub_base a r = ok (ofExecFp2 ((toExecFp2 a).subBase (toExecFp r))) := by
  unfold Fp2.sub_base ZK60.Exec.Fp2.subBase
  simp [Fp.sub_eq, ofExecFp2, toExecFp2]

theorem Fp2.square_eq (a : Fp2) :
    Fp2.square a = ok (ofExecFp2 ((toExecFp2 a).mul (toExecFp2 a))) :=
  Fp2.mul_eq a a

theorem Fp2.double_eq (a : Fp2) :
    Fp2.double a = ok (ofExecFp2 ((toExecFp2 a).add (toExecFp2 a))) :=
  Fp2.add_eq a a

theorem Fp2.inv_eq (a : Fp2) (ha : (toExecFp2 a).Canon) (h0 : toExecFp2 a ≠ ZK60.Exec.Fp2.zero) :
    Fp2.inv a = ok (ofExecFp2 (toExecFp2 a).inv) := by
  unfold Fp2.inv ZK60.Exec.Fp2.inv
  simp only [Fp.square_eq, Fp.mul_eq, Fp.sub_eq, Fp.neg_eq _ ha.2, bind_ok,
    toExecFp_ofExecFp, NONRESIDUE_eq]
  have hnorm_ne : ofExecFp (toExecFp2 a).norm ≠ 0#u64 := by
    intro hc
    have hnorm0 : (toExecFp2 a).norm.toGF = 0 := by
      have hv : (toExecFp2 a).norm.v = 0 := by
        have := congrArg toExecFp hc
        simp only [toExecFp_ofExecFp] at this
        have h0v : (toExecFp 0#u64).v = 0 := by decide
        simpa [h0v] using congrArg ZK60.Exec.Fp.v this
      simp [ZK60.Exec.Fp.toGF, hv]
    exact ZK60.Exec.Fp2.norm_ne_zero (toExecFp2 a) ha h0 hnorm0
  change (do let ninv ← Fp.inv (ofExecFp (toExecFp2 a).norm); _) = _
  rw [Fp.inv_eq _ hnorm_ne]
  simp only [bind_tc_ok, toExecFp_ofExecFp, ofExecFp2, toExecFp2]

end D102.FieldBridge
