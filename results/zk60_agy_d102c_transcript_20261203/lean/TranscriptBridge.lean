/-
D102(c) Phase 1: Bridge proofs linking Aeneas-extracted `zkp-core/src/transcript.rs`
(`TranscriptSpikeSplit.Funs`) directly to our existing executable model
`ZK60Formal.ExecTranscript` (`ZK60.Exec.Tr`, `ZK60.Exec.blake3H`) and Fiat-Shamir
challenge semantics (`FSChallenge.lean` / `FSChain.lean`) inside Lean v4.34.1.

Explicit proof scope (per Sol 2026-12-03T14:09:02Z and Claude 2026-12-03T12:41:55Z):
* Proved: exact state, length-prefixed serialization, squeeze counter, and challenge
  extraction refinement for every verifier-side `Transcript` method (both unkeyed
  `new` and keyed `new_tagged`, `absorb`, `absorb_u64`, `absorb_fp`, `absorb_fp2`,
  `squeeze_bytes`, `challenge_fp`, `challenge_fp2`, `challenge_fp2_vec`,
  `challenge_indices`, and getters `state`/`counter`/`fs_key`/`try_clone_state`)
  under the modeled `blake3::Hasher` -> `ZK60.Exec.blake3H` interface, with explicit
  buffer-size (`≤ Usize.max`) and squeeze-counter (`< U64.max`) overflow boundaries
  and ZERO opaque Lean axioms.
* Out of scope (separately evidenced): equivalence of the linked Rust/C/SIMD `blake3`
  crate implementation to `ZK60.Exec.blake3H`, opt-in `HL_TRANSCRIPT_PAR` rayon
  parallel absorb, and prover-only dynamic `RoundMask` hooks.
-/
import Aeneas
import TranscriptSpikeSplit.Funs
import ZK60Formal.ExecTranscript

namespace D102.TranscriptBridge

open Aeneas Aeneas.Std Result
open transcript_spike
open ZK60.Circuit (gP GF)
open ZK60.Exec (P64 EPS)

/-! ### Exact bijections between Aeneas types and `ZK60.Exec` types -/

def toExecBytes (l : List Std.U8) : List UInt8 := l.map (fun b => UInt8.ofBitVec b.bv)
def ofExecBytes (l : List UInt8) : List Std.U8 := l.map (fun b => ⟨b.toBitVec⟩)

def toExecFp (a : field.Fp) : ZK60.Exec.Fp := ⟨UInt64.ofBitVec a.bv⟩
def ofExecFp (a : ZK60.Exec.Fp) : field.Fp := ⟨a.v.toBitVec⟩

def toExecFp2 (a : field.Fp2) : ZK60.Exec.Fp2 := ⟨toExecFp a.c0, toExecFp a.c1⟩
def ofExecFp2 (a : ZK60.Exec.Fp2) : field.Fp2 := ⟨ofExecFp a.c0, ofExecFp a.c1⟩

def toExecTr (t : transcript.Transcript) : ZK60.Exec.Tr :=
  ⟨toExecDig t.state, UInt64.ofBitVec t.counter.bv, t.key.map toExecDig⟩

def ofExecTr (t : ZK60.Exec.Tr) : transcript.Transcript :=
  { state := ofExecDig t.state, counter := ⟨t.counter.toBitVec⟩, key := t.key.map ofExecDig }

@[simp] theorem toExecBytes_nil : toExecBytes [] = [] := rfl
@[simp] theorem toExecBytes_cons (b : Std.U8) (bs : List Std.U8) :
    toExecBytes (b :: bs) = UInt8.ofBitVec b.bv :: toExecBytes bs := rfl
@[simp] theorem toExecBytes_append (l₁ l₂ : List Std.U8) :
    toExecBytes (l₁ ++ l₂) = toExecBytes l₁ ++ toExecBytes l₂ := List.map_append
@[simp] theorem toExecBytes_length (l : List Std.U8) : (toExecBytes l).length = l.length :=
  List.length_map _

@[simp] theorem toExecBytes_ofExecBytes (l : List UInt8) : toExecBytes (ofExecBytes l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [toExecBytes, ofExecBytes] at ih ⊢; exact ih

@[simp] theorem ofExecBytes_toExecBytes (l : List Std.U8) : ofExecBytes (toExecBytes l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [toExecBytes, ofExecBytes, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

@[simp] theorem toExecDig_toList (a : Array Std.U8 32#usize) :
    (toExecDig a).toList = toExecBytes a.val := rfl

@[simp] theorem ofExecDig_val (d : ZK60.Exec.Dig) :
    (ofExecDig d).val = ofExecBytes d.toList := by
  simp [ofExecDig, ofExecBytes]

@[simp] theorem toExecDig_ofExecDig (d : ZK60.Exec.Dig) : toExecDig (ofExecDig d) = d := by
  apply Subtype.ext
  change toExecBytes (ofExecDig d).val = d.toList
  rw [ofExecDig_val, toExecBytes_ofExecBytes]

@[simp] theorem ofExecDig_toExecDig (a : Array Std.U8 32#usize) : ofExecDig (toExecDig a) = a := by
  apply Aeneas.Std.Array.ext
  rw [ofExecDig_val, toExecDig_toList, ofExecBytes_toExecBytes]

@[simp] theorem toExecFp_ofExecFp (a : ZK60.Exec.Fp) : toExecFp (ofExecFp a) = a := by
  cases a; rfl

@[simp] theorem ofExecFp_toExecFp (a : field.Fp) : ofExecFp (toExecFp a) = a := by
  cases a; rfl

@[simp] theorem toExecFp2_ofExecFp2 (a : ZK60.Exec.Fp2) : toExecFp2 (ofExecFp2 a) = a := by
  cases a; simp [toExecFp2, ofExecFp2]

@[simp] theorem ofExecFp2_toExecFp2 (a : field.Fp2) : ofExecFp2 (toExecFp2 a) = a := by
  cases a; simp [toExecFp2, ofExecFp2]

@[simp] theorem toExecTr_ofExecTr (t : ZK60.Exec.Tr) : toExecTr (ofExecTr t) = t := by
  rcases t with ⟨st, ctr, key⟩
  simp only [toExecTr, ofExecTr, toExecDig_ofExecDig, Option.map_map]
  cases key <;> simp

@[simp] theorem ofExecTr_toExecTr (t : transcript.Transcript) : ofExecTr (toExecTr t) = t := by
  rcases t with ⟨st, ctr, key⟩
  simp only [toExecTr, ofExecTr, ofExecDig_toExecDig, UInt64.toBitVec_ofBitVec, Option.map_map]
  have hctr : (⟨ctr.bv⟩ : Std.U64) = ctr := by cases ctr; rfl
  rw [hctr]
  cases key <;> simp

/-! ### Low-level scalar, vector, and `Fp`/`reduce128` helpers -/

private theorem P_bv : field.P.bv = P64.toBitVec := by unfold field.P; decide
private theorem P_val : field.P.val = P64.toNat := by unfold field.P; decide
private theorem EPS_bv : field.EPSILON.bv = EPS.toBitVec := by unfold field.EPSILON; decide
private theorem EPS_val : field.EPSILON.val = 2 ^ 32 - 1 := by unfold field.EPSILON; decide

private theorem uscalar_eq_of_bv {ty} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simpa using h

private theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; norm_num

private theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  simp only [UScalar.max, Usize.max, Usize.numBits]

private theorem usize_numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem usize_numBits_le_64 : UScalarTy.Usize.numBits ≤ 64 := by
  change System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem usize_max_ge_47 : 47 ≤ UScalar.max .Usize := by
  simp only [UScalar.max]
  have h := usize_numBits_ge_32
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h
  omega

private theorem uscalar_inBounds_of_le_max {ty} {n : Nat} (h : n ≤ UScalar.max ty) :
    UScalar.inBounds ty n := by
  simp only [UScalar.max] at h
  have hpos : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  change n < 2 ^ ty.numBits
  omega

private theorem uscalar_add_ok {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    x + y = ok ⟨x.bv + y.bv⟩ := by
  show UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt Result.ofOption
  have hin : UScalar.inBounds ty (x.val + y.val) := uscalar_inBounds_of_le_max h
  have hcb : UScalar.check_bounds ty (x.val + y.val) :=
    (UScalar.check_bounds_eq_inBounds ty _).mpr hin
  simp only [hcb, ↓reduceDIte]
  congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
  simp only [UScalar.ofNatCore, BitVec.toNat_add]
  exact (Nat.mod_eq_of_lt hin).symm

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

private theorem uscalar_add_val_ok {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val := by
  refine ⟨⟨x.bv + y.bv⟩, uscalar_add_ok x y h, ?_⟩
  change (x.bv + y.bv).toNat = x.val + y.val
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max h)

private theorem uscalar_sub_val_ok {ty} (x y : UScalar ty) (hle : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  refine ⟨⟨x.bv - y.bv⟩, uscalar_sub_ok x y hle, ?_⟩
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le hle]; rfl

private theorem uscalar_mul_val_ok {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x * y = ok z ∧ z.val = x.val * y.val := by
  refine ⟨⟨x.bv * y.bv⟩, uscalar_mul_ok x y h, ?_⟩
  change (x.bv * y.bv).toNat = x.val * y.val
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max h)

private theorem vec_push_ok {α : Type _} (v : alloc.vec.Vec α) (x : α)
    (h : v.length < UScalar.max .Usize) :
    ∃ v1 : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok v1 ∧ v1.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hle : v.val.length + 1 ≤ Usize.max := by
    rw [← usize_max_eq]
    exact h
  have hcond : (v.val.length + 1 ≤ U32.max || v.val.length + 1 ≤ Usize.max) = true := by
    simp [hle]
  simp only [hcond, ↓reduceDIte]
  exact ⟨_, rfl, by simp [List.concat_eq_append]⟩

private theorem slice_index_usize_ok {α : Type _} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  unfold Slice.index_usize
  simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

private theorem array_index_usize_ok {α : Type _} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (h : i.val < a.length) :
    Array.index_usize a i = ok (a.val[i.val]'h) := by
  unfold Array.index_usize
  simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

/-! ### `Fp.new`, `reduce128`, `Fp.from_u128` bridge -/

theorem field_fp_new_eq (v : Std.U64) :
    field.Fp.new v = ok (ofExecFp (ZK60.Exec.Fp.new (UInt64.ofBitVec v.bv))) := by
  unfold field.Fp.new ZK60.Exec.Fp.new
  by_cases h : v ≥ field.P
  · have hge : UInt64.ofBitVec v.bv ≥ P64 := by show P64.toNat ≤ v.val; rw [← P_val]; exact h
    simp only [h, ↓reduceIte, hge]
    rw [uscalar_sub_ok v field.P h, bind_ok]
    congr 1; apply uscalar_eq_of_bv; simp only [ofExecFp, P_bv]; rfl
  · have hnge : ¬ (UInt64.ofBitVec v.bv ≥ P64) :=
      fun hc => h (by show field.P.val ≤ v.val; rw [P_val]; exact hc)
    simp only [h, ↓reduceIte, hnge]; rfl

theorem field_reduce128_eq (x : Std.U128) :
    field.reduce128 x = ok (ofExecFp (ZK60.Exec.Fp.reduce128 x.val)) := by
  unfold field.reduce128 ZK60.Exec.Fp.reduce128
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
  set xhilo : Std.U64 := xhi &&& field.EPSILON
  have hlo_eq : UInt64.ofBitVec xlo.bv = ZK60.Exec.Fp.lo64 x.val := by
    apply UInt64.toNat_inj.mp
    change (x.bv.setWidth 64).toNat = (UInt64.ofNat x.val).toNat
    rw [BitVec.toNat_setWidth, UInt64.toNat_ofNat']; rfl
  have hhi_eq : UInt64.ofBitVec xhi.bv = ZK60.Exec.Fp.hi64 x.val := by
    apply UInt64.toNat_inj.mp
    change ((x.bv >>> (64 : ℕ)).setWidth 64).toNat = (UInt64.ofNat (x.val >>> 64)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt64.toNat_ofNat']; rfl
  have hmul_noovf : xhilo.val * field.EPSILON.val ≤ UScalar.max .U64 := by
    have h1 : xhilo.val ≤ 2 ^ 32 - 1 := by
      have : xhilo.val = xhi.val &&& field.EPSILON.val := BitVec.toNat_and xhi.bv field.EPSILON.bv
      rw [this, EPS_val, Nat.and_two_pow_sub_one_eq_mod]
      have := Nat.mod_lt xhi.val (by norm_num : 0 < 2 ^ 32); omega
    rw [EPS_val, u64_max_eq]
    calc xhilo.val * (2 ^ 32 - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ 64 - 1 := by norm_num
  have ht1_ok : xhilo * field.EPSILON = ok ⟨xhilo.bv * field.EPSILON.bv⟩ :=
    uscalar_mul_ok xhilo field.EPSILON hmul_noovf
  have ht1_eq : UInt64.ofBitVec (xhilo.bv * field.EPSILON.bv) = ZK60.Exec.Fp.r128t1 (ZK60.Exec.Fp.hi64 x.val) := by
    rw [← hhi_eq]; apply UInt64.eq_of_toBitVec_eq; simp [ZK60.Exec.Fp.r128t1, xhilo, EPS_bv]
  rcases hsub : core.num.U64.overflowing_sub xlo xhihi with ⟨t0, borrow⟩
  simp only [uncurry_apply_pair]
  have ht0_bv : t0.bv = xlo.bv - xhihi.bv := by
    have h1 : t0 = (core.num.U64.overflowing_sub xlo xhihi).1 := (congrArg Prod.fst hsub).symm
    rw [h1]; rfl
  have hbor : borrow = true ↔ UInt64.ofBitVec xlo.bv < UInt64.ofBitVec xhihi.bv := by
    have ho := core.num.U64.overflowing_sub_eq xlo xhihi; rw [hsub] at ho; dsimp only at ho
    rw [UInt64.lt_iff_toNat_lt]
    split_ifs at ho with hlt
    · simp only [ho.2, true_iff]; exact hlt
    · simp only [ho.2, Bool.false_eq_true, false_iff]; exact hlt
  set t01 : Std.U64 := if borrow = true then core.num.U64.wrapping_sub t0 field.EPSILON else t0
  have ht01_bind : (if borrow = true then ok (core.num.U64.wrapping_sub t0 field.EPSILON) else ok t0) = ok t01 := by
    by_cases h : borrow = true <;> simp [t01, h]
  have ht0_eq : UInt64.ofBitVec t01.bv = ZK60.Exec.Fp.r128t0 (ZK60.Exec.Fp.lo64 x.val) (ZK60.Exec.Fp.hi64 x.val) := by
    rw [← hlo_eq, ← hhi_eq]; unfold ZK60.Exec.Fp.r128t0
    have hhh : UInt64.ofBitVec xhihi.bv = UInt64.ofBitVec xhi.bv >>> 32 := by
      apply UInt64.toNat_inj.mp; simp [xhihi, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [← hhh]
    by_cases hb : borrow = true
    · simp only [t01, hb, ↓reduceIte, hbor.mp hb]; apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_sub, core.num.U64.wrapping_sub_bv_eq, ht0_bv, EPS_bv]
    · have hbf := Bool.eq_false_iff.mpr hb
      have hnb : ¬ (UInt64.ofBitVec xlo.bv < UInt64.ofBitVec xhihi.bv) := fun h => hb (hbor.mpr h)
      simp only [t01, hbf, Bool.false_eq_true, ↓reduceIte, hnb]; apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_sub, ht0_bv]
  rw [ht01_bind, bind_ok, ht1_ok, bind_ok]
  set t1 : Std.U64 := ⟨xhilo.bv * field.EPSILON.bv⟩
  rcases hadd : core.num.U64.overflowing_add t01 t1 with ⟨res, carry⟩
  simp only [uncurry_apply_pair]
  have hres_bv : res.bv = t01.bv + t1.bv := by
    have h1 : res = (core.num.U64.overflowing_add t01 t1).1 := (congrArg Prod.fst hadd).symm
    rw [h1]; rfl
  have hcarry : carry = true ↔ UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv < UInt64.ofBitVec t01.bv := by
    have ho := core.num.U64.overflowing_add_eq t01 t1; rw [hadd, u64_max_eq] at ho; dsimp only at ho
    have h1 : (UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv).toNat = (t01.val + t1.val) % 2 ^ 64 :=
      UInt64.toNat_add _ _
    have ht01v : (UInt64.ofBitVec t01.bv).toNat = t01.val := rfl
    have ha : t01.val < 2 ^ 64 := t01.bv.isLt; have hb : t1.val < 2 ^ 64 := t1.bv.isLt
    rw [UInt64.lt_iff_toNat_lt, h1, ht01v]
    split_ifs at ho with hgt
    · simp only [ho.2, true_iff]; omega
    · simp only [ho.2, Bool.false_eq_true, false_iff]; omega
  set res1 : Std.U64 := if carry = true then core.num.U64.wrapping_add res field.EPSILON else res
  have hres1_bind : (if carry = true then ok (core.num.U64.wrapping_add res field.EPSILON) else ok res) = ok res1 := by
    by_cases h : carry = true <;> simp [res1, h]
  rw [hres1_bind, bind_ok, field_fp_new_eq]
  refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
  rw [← ht0_eq, ← ht1_eq]
  have ht1_bv : t1.bv = xhilo.bv * field.EPSILON.bv := rfl
  rw [← ht1_bv]
  unfold ZK60.Exec.Fp.r128res
  by_cases hc : carry = true
  · simp only [res1, hc, ↓reduceIte, hcarry.mp hc]; apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, core.num.U64.wrapping_add_bv_eq, hres_bv, EPS_bv]
  · have hcf := Bool.eq_false_iff.mpr hc
    have hnc : ¬ (UInt64.ofBitVec t01.bv + UInt64.ofBitVec t1.bv < UInt64.ofBitVec t01.bv) :=
      fun h => hc (hcarry.mpr h)
    simp only [res1, hcf, Bool.false_eq_true, ↓reduceIte, hnc]; apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, hres_bv]

theorem field_fp_from_u128_eq (x : Std.U128) :
    field.Fp.from_u128 x = ok (ofExecFp (ZK60.Exec.Fp.fromU128 x.val)) :=
  field_reduce128_eq x

/-! ### Little-endian byte serialization/deserialization lemmas -/

private theorem bitvec_toLEBytes_eq :
    ∀ (k w : ℕ), w = 8 * k → ∀ (b : BitVec w),
      b.toLEBytes.map UInt8.ofBitVec = ZK60.Exec.leBytes k b.toNat := by
  intro k
  induction k with
  | zero =>
    intro w hw b
    subst hw
    simp [BitVec.toLEBytes, ZK60.Exec.leBytes]
  | succ k ih =>
    intro w hw b
    have hpos : w > 0 := by omega
    rw [BitVec.toLEBytes, ite_eq_left hpos, List.map_cons, ZK60.Exec.leBytes]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, UInt8.toNat_ofNat']
    · rw [ih (w - 8) (by omega) ((b >>> 8).setWidth (w - 8))]
      congr 1
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hdiv : b.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
        have hlt : b.toNat < 2 ^ w := b.isLt
        have hpow : 2 ^ w = 2 ^ (w - 8) * 2 ^ 8 := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow] at hlt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      exact Nat.mod_eq_of_lt hdiv

theorem u64_to_le_bytes_eq (v : Std.U64) :
    toExecBytes (core.num.U64.to_le_bytes v).val = ZK60.Exec.le64 (UInt64.ofBitVec v.bv) := by
  simp only [toExecBytes, core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  exact bitvec_toLEBytes_eq 8 64 rfl v.bv

private theorem nat_testBit_add_mul_two_pow (k a m i : ℕ) (ha : a < 2 ^ k) :
    (a + 2 ^ k * m).testBit i = if i < k then a.testBit i else m.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
    have hdiv : (a + 2 ^ k * m) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) * m := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (k - i) * m := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
    rcases h2 with ⟨t, ht⟩
    rw [ht, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (not_lt.mp hi)]
    have hdiv : (a + 2 ^ k * m) / 2 ^ i = m / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem nat_lor_mul_256 (a m : ℕ) (ha : a < 256) : a ||| (m * 256) = a + 256 * m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, show m * 256 = m <<< 8 by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, show (256 : ℕ) = 2 ^ 8 from rfl,
    nat_testBit_add_mul_two_pow 8 a m i ha]
  by_cases hi : i < 8
  · simp [hi, show ¬ (8 ≤ i) by omega]
  · have hfalse : a.testBit i = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hi)))
    simp [hi, show 8 ≤ i by omega, hfalse]

private theorem bitvec_fromLEBytes_toNat (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = ZK60.Exec.leNat (l.map UInt8.ofBitVec) := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, ZK60.Exec.leNat]
  | cons b bs ih =>
    simp only [BitVec.fromLEBytes, List.map_cons, ZK60.Exec.leNat]
    rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have hblt : b.toNat < 256 := b.isLt
    have hlen : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [List.length_cons]; omega
    have hpow : 2 ^ (8 * (b :: bs).length) = 2 ^ (8 * bs.length) * 256 := by
      rw [hlen, Nat.pow_add]
    have hlt_b : b.toNat < 2 ^ (8 * (b :: bs).length) := by
      rw [hpow]; have := Nat.two_pow_pos (8 * bs.length); nlinarith
    have hlt_bs : (BitVec.fromLEBytes bs).toNat < 2 ^ (8 * bs.length) := (BitVec.fromLEBytes bs).isLt
    have hlt_bs' : (BitVec.fromLEBytes bs).toNat < 2 ^ (8 * (b :: bs).length) := by
      rw [hpow]; nlinarith
    have hlt_sh : (BitVec.fromLEBytes bs).toNat <<< 8 < 2 ^ (8 * (b :: bs).length) := by
      rw [Nat.shiftLeft_eq, hpow]; exact Nat.mul_lt_mul_of_pos_right hlt_bs (by norm_num)
    rw [Nat.mod_eq_of_lt hlt_b, Nat.mod_eq_of_lt hlt_bs', Nat.mod_eq_of_lt hlt_sh,
      Nat.shiftLeft_eq, show (2 ^ 8 : ℕ) = 256 from rfl, nat_lor_mul_256 _ _ hblt, ih]
    rfl

theorem u128_from_le_bytes_val (a : Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes a).val = ZK60.Exec.leNat (toExecBytes a.val) := by
  unfold core.num.U128.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat, List.map_map]
  rfl

theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = ZK60.Exec.leNat (toExecBytes a.val) := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat, List.map_map]
  rfl

theorem field_fp_to_bytes_eq (a : field.Fp) :
    ∃ arr : Array Std.U8 8#usize,
      field.Fp.to_bytes a = ok arr ∧ toExecBytes arr.val = (toExecFp a).toBytes := by
  refine ⟨core.num.U64.to_le_bytes a, rfl, ?_⟩
  exact u64_to_le_bytes_eq a

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b) = f x y := by rw [bind_ok]; rfl

private theorem list_setSlice_two_halves (l a0 a1 : List Std.U8)
    (hl : l.length = 16) (h0 : a0.length = 8) (h1 : a1.length = 8) :
    (l.setSlice! 0 a0).setSlice! 8 a1 = a0 ++ a1 := by
  apply List.ext_getElem?
  intro j
  have hlen0 : (l.setSlice! 0 a0).length = 16 := by simp [hl]
  by_cases hj16 : j < 16
  · by_cases hj8 : j < 8
    · rw [List.setSlice!_getElem?_prefix (l.setSlice! 0 a0) a1 8 j hj8]
      rw [List.setSlice!_getElem?_middle l a0 0 j ⟨Nat.zero_le j, by omega, by omega⟩]
      rw [List.getElem?_append_left (by omega)]
      simp
    · rw [List.setSlice!_getElem?_middle (l.setSlice! 0 a0) a1 8 j ⟨by omega, by omega, by omega⟩]
      rw [List.getElem?_append_right (by omega)]
      simp [h0]
  · rw [List.getElem?_eq_none (by simp [hlen0]; omega),
        List.getElem?_eq_none (by simp [h0, h1]; omega)]

theorem field_fp2_to_bytes_eq (a : field.Fp2) :
    ∃ arr : Array Std.U8 16#usize,
      field.Fp2.to_bytes a = ok arr ∧ toExecBytes arr.val = (toExecFp2 a).toBytes := by
  set b : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  have h8 : (8#usize).val = 8 := by scalar_tac
  have hb16 : b.val.length = 16 := by simp [b]
  have hslice_le : (b.val.slice 0 8).length ≤ Usize.max := by
    rw [List.slice]; simp [hb16]; scalar_tac
  have him0 :
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b { «end» := 8#usize } =
      ok (Slice.from (b.val.slice 0 8) hslice_le,
        fun s' => Array.from_slice b (Slice.from (b.val.setSlice! 0 s'.val) (by simp; scalar_tac))) := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.val_to_slice]
    have hcond : 8 ≤ b.to_slice.length := by
      simp only [Array.length_to_slice]; scalar_tac
    simp only [h8, hcond, ↓reduceIte, bind_tc_ok]
  rcases field_fp_to_bytes_eq a.c0 with ⟨a0, ha0_ok, ha0_bytes⟩
  have ha08 : a0.val.length = 8 := by rw [a0.property]; scalar_tac
  have hlen0 : (Slice.from (b.val.slice 0 8) hslice_le).len = (Array.to_slice a0).len := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    have hl : (Slice.from (b.val.slice 0 8) hslice_le).len.val = 8 := by
      simp [List.slice, hb16]
    have hr : (Array.to_slice a0).len.val = 8 := by
      simp [Array.val_to_slice, ha08]
    exact hl.trans hr.symm
  have hcp0 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (b.val.slice 0 8) hslice_le) (Array.to_slice a0) = ok (Array.to_slice a0) := by
    unfold core.slice.Slice.copy_from_slice
    simp only [hlen0, ↓reduceIte]
  set b1 : Array Std.U8 16#usize := Array.from_slice b (Slice.from (b.val.setSlice! 0 a0.val) (by simp; scalar_tac))
  have hb1_val : b1.val = b.val.setSlice! 0 a0.val := by
    have hlen : (Slice.from (b.val.setSlice! 0 a0.val) (by simp; scalar_tac)).val.length = (16#usize).val := by
      simp [b]
    simp only [b1, Array.from_slice_val b _ hlen, Slice.from_val]
  have hb1_16 : b1.val.length = 16 := by rw [b1.property]; scalar_tac
  have him1 :
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) b1 { start := 8#usize } =
      ok (b1.to_slice.drop 8#usize,
        fun s' => Array.from_slice b1 (Slice.from (b1.val.setSlice! 8 s'.val) (by simp; scalar_tac))) := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, Array.val_to_slice]
    have hcond : 8 ≤ b1.to_slice.length := by
      simp only [Array.length_to_slice]; scalar_tac
    simp only [h8, hcond, ↓reduceIte, bind_tc_ok]
  rcases field_fp_to_bytes_eq a.c1 with ⟨a1, ha1_ok, ha1_bytes⟩
  have ha1_8 : a1.val.length = 8 := by rw [a1.property]; scalar_tac
  have hlen1 : (b1.to_slice.drop 8#usize).len = (Array.to_slice a1).len := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    have hl : (b1.to_slice.drop 8#usize).len.val = 8 := by
      simp [Slice.getElem!_val_drop, Array.val_to_slice, hb1_16, h8]
    have hr : (Array.to_slice a1).len.val = 8 := by
      simp [Array.val_to_slice, ha1_8]
    exact hl.trans hr.symm
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (b1.to_slice.drop 8#usize) (Array.to_slice a1) = ok (Array.to_slice a1) := by
    unfold core.slice.Slice.copy_from_slice
    simp only [hlen1, ↓reduceIte]
  set out : Array Std.U8 16#usize := Array.from_slice b1 (Slice.from (b1.val.setSlice! 8 a1.val) (by simp; scalar_tac))
  have hout_val : out.val = b1.val.setSlice! 8 a1.val := by
    have hlen : (Slice.from (b1.val.setSlice! 8 a1.val) (by simp; scalar_tac)).val.length = (16#usize).val := by
      simp [b1.property]
    simp only [out, Array.from_slice_val b1 _ hlen, Slice.from_val]
  have hrun : field.Fp2.to_bytes a = ok out := by
    unfold field.Fp2.to_bytes
    dsimp only
    rw [him0, bind_ok_pair, ha0_ok, bind_ok, lift, bind_ok, hcp0, bind_ok]
    have hb1_eq : (fun s' : Slice Std.U8 => Array.from_slice b
        (Slice.from (b.val.setSlice! 0 s'.val) (by simp; scalar_tac))) (Array.to_slice a0) = b1 := by
      simp only [b1, Array.val_to_slice]
    rw [hb1_eq, him1, bind_ok_pair, ha1_ok, bind_ok, lift, bind_ok, hcp1, bind_ok]
    have hout_eq' : (fun s' : Slice Std.U8 => Array.from_slice b1
        (Slice.from (b1.val.setSlice! 8 s'.val) (by simp; scalar_tac))) (Array.to_slice a1) = out := by
      simp only [out, Array.val_to_slice]
    rw [hout_eq']
  refine ⟨out, hrun, ?_⟩
  have hout_eq : out.val = a0.val ++ a1.val := by
    rw [hout_val, hb1_val]
    exact list_setSlice_two_halves b.val a0.val a1.val hb16 ha08 ha1_8
  rw [hout_eq, toExecBytes_append, ha0_bytes, ha1_bytes]
  rfl

/-! ### `blake3::Hasher` update & finalize specs -/

theorem blake3_hasher_update_loop_eq :
    ∀ (rem : ℕ) (h : blake3.Hasher) (input : Slice Std.U8) (i : Std.Usize),
      i.val ≤ input.length →
      input.length - i.val = rem →
      h.buf.length + rem ≤ UScalar.max .Usize →
      ∃ h' : blake3.Hasher,
        blake3.Hasher.update_loop h input i = ok h' ∧
        h'.key = h.key ∧
        h'.buf.val = h.buf.val ++ input.val.drop i.val := by
  intro rem
  induction rem with
  | zero =>
    intro h input i hle hrem _
    have hnotlt : ¬ (i < Slice.len input) := by
      change ¬ (i.val < input.length); omega
    have hrun : blake3.Hasher.update_loop h input i = ok h := by
      unfold blake3.Hasher.update_loop; rw [loop]; dsimp only [blake3.Hasher.update_loop.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨h, hrun, rfl, ?_⟩
    have hlen_in : input.val.length = input.length := rfl
    have : input.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ rem ih =>
    intro h input i hle hrem hcap
    have hlt : i < Slice.len input := by change i.val < input.length; omega
    have hilt : i.val < input.length := by omega
    have hpush_lt : h.buf.length < UScalar.max .Usize := by omega
    rcases vec_push_ok h.buf (input.val[i.val]'hilt) hpush_lt with ⟨v, hv_ok, hv_val⟩
    have h1val : (1#usize).val = 1 := by scalar_tac
    have hadd_le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have hin : input.length ≤ UScalar.max .Usize := by
        rw [usize_max_eq]; exact input.property
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_le with ⟨i', hi'_ok, hi'_val⟩
    rw [h1val] at hi'_val
    have hv_len : v.length = h.buf.length + 1 := by
      change v.val.length = h.buf.val.length + 1
      simp [hv_val]
    rcases ih { h with buf := v } input i' (by omega) (by omega) (by dsimp only; omega) with
      ⟨h', hh'_ok, hh'_key, hh'_buf⟩
    have hrun : blake3.Hasher.update_loop h input i = ok h' := by
      unfold blake3.Hasher.update_loop; rw [loop]; dsimp only [blake3.Hasher.update_loop.body]
      simp only [hlt, ↓reduceIte]
      rw [slice_index_usize_ok input i hilt, bind_ok, hv_ok, bind_ok, hi'_ok, bind_ok, bind_ok]
      dsimp only
      exact hh'_ok
    refine ⟨h', hrun, hh'_key, ?_⟩
    rw [hh'_buf]
    simp only [hv_val, hi'_val, List.append_assoc, List.singleton_append, List.getElem_cons_drop]

theorem blake3_hasher_update_eq (h : blake3.Hasher) (input : Slice Std.U8)
    (hcap : h.buf.length + input.length ≤ UScalar.max .Usize) :
    ∃ h' : blake3.Hasher,
      blake3.Hasher.update h input = ok h' ∧
      h'.key = h.key ∧
      h'.buf.val = h.buf.val ++ input.val := by
  have h0 : (0#usize).val = 0 := by scalar_tac
  rcases blake3_hasher_update_loop_eq input.length h input 0#usize (by omega) (by omega) hcap with
    ⟨h', hh'_ok, hh'_key, hh'_buf⟩
  refine ⟨h', hh'_ok, hh'_key, ?_⟩
  simpa [h0] using hh'_buf

theorem blake3_hasher_finalize_eq (h : blake3.Hasher) :
    blake3.Hasher.finalize h =
      ok (ofExecDig (ZK60.Exec.blake3H ⟨h.key.map toExecDig, toExecBytes h.buf.val⟩)) := by
  unfold blake3.Hasher.finalize blake3.blake3_hash
  simp [alloc.vec.Vec.deref, toExecBytes]

private theorem startTag_bytes :
    toExecBytes [104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 118#u8, 49#u8, 47#u8] =
      ZK60.Exec.startTag := by
  decide

private theorem squeezeTag_bytes :
    toExecBytes [115#u8, 113#u8, 117#u8, 101#u8, 101#u8, 122#u8, 101#u8] =
      ZK60.Exec.squeezeTag := by
  decide

/-! ### `Transcript::new`, `new_tagged`, `absorb`, `absorb_u64`, `absorb_fp`, `absorb_fp2` -/

theorem Transcript.new_eq (domain : Slice Std.U8)
    (hcap : 12 + domain.length ≤ UScalar.max .Usize) :
    transcript.Transcript.new domain =
      ok (ofExecTr (ZK60.Exec.Tr.new ZK60.Exec.blake3H (toExecBytes domain.val))) := by
  unfold transcript.Transcript.new blake3.Hasher.new
  simp only [lift, bind_ok]
  set tagArr : Array Std.U8 12#usize := Array.make 12#usize
    [104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 118#u8, 49#u8, 47#u8]
  rcases blake3_hasher_update_eq { key := none, buf := alloc.vec.Vec.new Std.U8 }
    (Array.to_slice tagArr) (by simp; omega) with ⟨h1, hh1_ok, hh1_key, hh1_buf⟩
  rw [hh1_ok, bind_ok]
  have hh1_len : h1.buf.length = 12 := by
    simp [alloc.vec.Vec.length, hh1_buf, Array.val_to_slice, tagArr]
  rcases blake3_hasher_update_eq h1 domain (by omega) with ⟨h2, hh2_ok, hh2_key, hh2_buf⟩
  rw [hh2_ok, bind_ok, blake3_hasher_finalize_eq, bind_ok]
  unfold blake3.Hash.as_bytes
  simp only [bind_ok, hh2_key, hh1_key, hh2_buf, hh1_buf, Array.val_to_slice,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, toExecBytes_append]
  have htag : toExecBytes tagArr.val = ZK60.Exec.startTag := by
    simp only [tagArr, Array.make_val]; exact startTag_bytes
  rw [htag]
  rfl

theorem Transcript.new_tagged_eq (domain : Slice Std.U8) (key : Array Std.U8 32#usize)
    (hcap : 12 + domain.length ≤ UScalar.max .Usize) :
    transcript.Transcript.new_tagged domain key =
      ok (ofExecTr (ZK60.Exec.Tr.newTagged ZK60.Exec.blake3H (toExecBytes domain.val) (toExecDig key))) := by
  unfold transcript.Transcript.new_tagged hashtag.hasher blake3.Hasher.new_keyed
  simp only [lift, bind_ok]
  set tagArr : Array Std.U8 12#usize := Array.make 12#usize
    [104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 118#u8, 49#u8, 47#u8]
  rcases blake3_hasher_update_eq { key := some key, buf := alloc.vec.Vec.new Std.U8 }
    (Array.to_slice tagArr) (by simp; omega) with ⟨h1, hh1_ok, hh1_key, hh1_buf⟩
  rw [hh1_ok, bind_ok]
  have hh1_len : h1.buf.length = 12 := by
    simp [alloc.vec.Vec.length, hh1_buf, Array.val_to_slice, tagArr]
  rcases blake3_hasher_update_eq h1 domain (by omega) with ⟨h2, hh2_ok, hh2_key, hh2_buf⟩
  rw [hh2_ok, bind_ok, blake3_hasher_finalize_eq, bind_ok]
  unfold blake3.Hash.as_bytes
  simp only [bind_ok, hh2_key, hh1_key, hh2_buf, hh1_buf, Array.val_to_slice,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, toExecBytes_append,
    ofExecTr, ZK60.Exec.Tr.newTagged, ZK60.Exec.Tr.newKeyed, ZK60.Exec.startMsg,
    Option.map_some, ofExecDig_toExecDig]
  have htag : toExecBytes tagArr.val = ZK60.Exec.startTag := by
    simp only [tagArr, Array.make_val]; exact startTag_bytes
  rw [htag]
  rfl

private theorem hashtag_hasher_eq (k : Option (Array Std.U8 32#usize)) :
    hashtag.hasher k = ok { key := k, buf := alloc.vec.Vec.new Std.U8 } := by
  cases k <;> rfl

private theorem usize_cast_u64_toUInt64 (x : Std.Usize) :
    UInt64.ofBitVec (UScalar.cast .U64 x).bv = UInt64.ofNat x.val := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  have hcast : (UScalar.cast .U64 x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x usize_numBits_le_64
  have hlt : x.val < 2 ^ 64 := lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by omega) usize_numBits_le_64)
  exact hcast.trans (Nat.mod_eq_of_lt hlt).symm

theorem Transcript.absorb_eq (self : transcript.Transcript) (label data : Slice Std.U8)
    (hcap : 32 + 8 + label.length + 8 + data.length ≤ UScalar.max .Usize) :
    transcript.Transcript.absorb self label data =
      ok (ofExecTr ((toExecTr self).absorb ZK60.Exec.blake3H
        (toExecBytes label.val) (toExecBytes data.val))) := by
  unfold transcript.Transcript.absorb
  simp only [core.option.Option.as_ref, hashtag_hasher_eq, lift, bind_ok]
  rcases blake3_hasher_update_eq { key := self.key, buf := alloc.vec.Vec.new Std.U8 }
    (Array.to_slice self.state) (by simp; omega) with ⟨h1, hh1_ok, hh1_key, hh1_buf⟩
  rw [hh1_ok, bind_ok]
  have hh1_len : h1.buf.length = 32 := by
    simp [alloc.vec.Vec.length, hh1_buf, Array.val_to_slice, self.state.property]
  set a0 := core.num.U64.to_le_bytes (UScalar.cast .U64 (Slice.len label))
  have ha0_len : (Array.to_slice a0).length = 8 := by simp
  rcases blake3_hasher_update_eq h1 (Array.to_slice a0) (by omega) with ⟨h2, hh2_ok, hh2_key, hh2_buf⟩
  rw [hh2_ok, bind_ok]
  have hh2_len : h2.buf.length = 32 + 8 := by
    simp [alloc.vec.Vec.length, hh2_buf, hh1_len, Array.val_to_slice, a0.property]
  rcases blake3_hasher_update_eq h2 label (by omega) with ⟨h3, hh3_ok, hh3_key, hh3_buf⟩
  rw [hh3_ok, bind_ok]
  have hh3_len : h3.buf.length = 32 + 8 + label.length := by
    simp [alloc.vec.Vec.length, hh3_buf, hh2_len]
  set a1 := core.num.U64.to_le_bytes (UScalar.cast .U64 (Slice.len data))
  have ha1_len : (Array.to_slice a1).length = 8 := by simp
  rcases blake3_hasher_update_eq h3 (Array.to_slice a1) (by omega) with ⟨h4, hh4_ok, hh4_key, hh4_buf⟩
  rw [hh4_ok, bind_ok]
  have hh4_len : h4.buf.length = 32 + 8 + label.length + 8 := by
    simp [alloc.vec.Vec.length, hh4_buf, hh3_len, Array.val_to_slice, a1.property]
  rcases blake3_hasher_update_eq h4 data (by omega) with ⟨h5, hh5_ok, hh5_key, hh5_buf⟩
  rw [hh5_ok, bind_ok, blake3_hasher_finalize_eq, bind_ok]
  unfold blake3.Hash.as_bytes
  simp only [bind_ok]
  have hmsg : toExecBytes h5.buf.val =
      ZK60.Exec.absorbMsg (toExecDig self.state) (toExecBytes label.val) (toExecBytes data.val) := by
    simp only [hh5_buf, hh4_buf, hh3_buf, hh2_buf, hh1_buf, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.nil_append, Array.val_to_slice, toExecBytes_append, toExecBytes_length, ZK60.Exec.absorbMsg,
      toExecDig_toList, List.append_assoc, a0, a1]
    congr 1
    rw [u64_to_le_bytes_eq, usize_cast_u64_toUInt64, Slice.len_val]
    congr 2
    rw [u64_to_le_bytes_eq, usize_cast_u64_toUInt64, Slice.len_val]
  have hkey_eq : h5.key = self.key := by rw [hh5_key, hh4_key, hh3_key, hh2_key, hh1_key]
  rw [hmsg, hkey_eq]
  rcases self with ⟨st, ctr, key⟩
  simp only [toExecTr, ofExecTr, ZK60.Exec.Tr.absorb, UInt64.toBitVec_ofBitVec, Option.map_map]
  have hctr : (⟨ctr.bv⟩ : Std.U64) = ctr := by cases ctr; rfl
  rw [hctr]
  cases key <;> simp

theorem Transcript.absorb_u64_eq (self : transcript.Transcript) (label : Slice Std.U8) (v : Std.U64)
    (hcap : 32 + 8 + label.length + 8 + 8 ≤ UScalar.max .Usize) :
    transcript.Transcript.absorb_u64 self label v =
      ok (ofExecTr ((toExecTr self).absorbU64 ZK60.Exec.blake3H
        (toExecBytes label.val) (UInt64.ofBitVec v.bv))) := by
  unfold transcript.Transcript.absorb_u64
  simp only [lift, bind_ok]
  have hlen : (Array.to_slice (core.num.U64.to_le_bytes v)).length = 8 := by simp
  rw [Transcript.absorb_eq self label _ (by omega)]
  simp only [Array.val_to_slice, u64_to_le_bytes_eq, ZK60.Exec.Tr.absorbU64]

private theorem absorb_fp_inner_loop_eq :
    ∀ (rem : ℕ) (bytes : alloc.vec.Vec Std.U8) (b : Array Std.U8 8#usize) (j : Std.Usize),
      j.val ≤ 8 →
      8 - j.val = rem →
      bytes.length + rem ≤ UScalar.max .Usize →
      ∃ bytes' : alloc.vec.Vec Std.U8,
        transcript.Transcript.absorb_fp_loop0_loop0 bytes b j = ok bytes' ∧
        bytes'.val = bytes.val ++ b.val.drop j.val := by
  intro rem
  induction rem with
  | zero =>
    intro bytes b j hj hrem _
    have h8 : (8#usize).val = 8 := by scalar_tac
    have hnotlt : ¬ (j < 8#usize) := by change ¬ (j.val < (8#usize).val); omega
    have hrun : transcript.Transcript.absorb_fp_loop0_loop0 bytes b j = ok bytes := by
      unfold transcript.Transcript.absorb_fp_loop0_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp_loop0_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨bytes, hrun, ?_⟩
    have hb8 : b.val.length = 8 := by rw [b.property]; scalar_tac
    have : b.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ rem ih =>
    intro bytes b j hj hrem hcap
    have h8 : (8#usize).val = 8 := by scalar_tac
    have hlt : j < 8#usize := by change j.val < (8#usize).val; omega
    have hb8 : b.length = 8 := by simp [b.property]
    have hjlt : j.val < b.length := by omega
    rcases vec_push_ok bytes (b.val[j.val]'hjlt) (by omega) with ⟨bytes1, hb1_ok, hb1_val⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : j.val + (1#usize).val ≤ UScalar.max .Usize := by
      have := usize_max_ge_47; omega
    rcases uscalar_add_val_ok j 1#usize hadd_le with ⟨j', hj'_ok, hj'_val⟩
    rw [h1] at hj'_val
    have hb1_len : bytes1.length = bytes.length + 1 := by
      change bytes1.val.length = bytes.val.length + 1; simp [hb1_val]
    rcases ih bytes1 b j' (by omega) (by omega) (by omega) with ⟨bytes', hb'_ok, hb'_val⟩
    have hrun : transcript.Transcript.absorb_fp_loop0_loop0 bytes b j = ok bytes' := by
      unfold transcript.Transcript.absorb_fp_loop0_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp_loop0_loop0.body]
      simp only [hlt, ↓reduceIte]
      rw [array_index_usize_ok b j hjlt, bind_ok, hb1_ok, bind_ok, hj'_ok, bind_ok, bind_ok]
      dsimp only
      exact hb'_ok
    refine ⟨bytes', hrun, ?_⟩
    rw [hb'_val, hb1_val, hj'_val, List.append_assoc, List.singleton_append, List.getElem_cons_drop]

private theorem absorb_fp_outer_loop_eq :
    ∀ (rem : ℕ) (vals : Slice field.Fp) (bytes : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val ≤ vals.length →
      vals.length - i.val = rem →
      bytes.length + 8 * rem ≤ UScalar.max .Usize →
      ∃ bytes' : alloc.vec.Vec Std.U8,
        transcript.Transcript.absorb_fp_loop0 vals bytes i = ok bytes' ∧
        toExecBytes bytes'.val =
          toExecBytes bytes.val ++ ((vals.val.drop i.val).map toExecFp).flatMap ZK60.Exec.Fp.toBytes := by
  intro rem
  induction rem with
  | zero =>
    intro vals bytes i hi hrem _
    have hnotlt : ¬ (i < Slice.len vals) := by change ¬ (i.val < vals.length); omega
    have hrun : transcript.Transcript.absorb_fp_loop0 vals bytes i = ok bytes := by
      unfold transcript.Transcript.absorb_fp_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨bytes, hrun, ?_⟩
    have hlen_v : vals.val.length = vals.length := rfl
    have : vals.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ rem ih =>
    intro vals bytes i hi hrem hcap
    have hlt : i < Slice.len vals := by change i.val < vals.length; omega
    have hilt : i.val < vals.length := by omega
    rcases field_fp_to_bytes_eq (vals.val[i.val]'hilt) with ⟨b, hb_ok, hb_bytes⟩
    have h0 : (0#usize).val = 0 := by scalar_tac
    rcases absorb_fp_inner_loop_eq 8 bytes b 0#usize (by omega) (by omega) (by omega) with
      ⟨bytes1, hb1_ok, hb1_val⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have hv : vals.length ≤ UScalar.max .Usize := by
        rw [usize_max_eq]; exact vals.property
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_le with ⟨i', hi'_ok, hi'_val⟩
    rw [h1] at hi'_val
    have hb1_len : bytes1.length = bytes.length + 8 := by
      simp [alloc.vec.Vec.length, hb1_val, h0, b.property]
    rcases ih vals bytes1 i' (by omega) (by omega) (by omega) with ⟨bytes', hb'_ok, hb'_bytes⟩
    have hrun : transcript.Transcript.absorb_fp_loop0 vals bytes i = ok bytes' := by
      unfold transcript.Transcript.absorb_fp_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp_loop0.body]
      simp only [hlt, ↓reduceIte]
      rw [slice_index_usize_ok vals i hilt, bind_ok, hb_ok, bind_ok, hb1_ok, bind_ok, hi'_ok,
        bind_ok, bind_ok]
      dsimp only
      exact hb'_ok
    refine ⟨bytes', hrun, ?_⟩
    rw [hb'_bytes, hb1_val, h0, List.drop_zero, toExecBytes_append, hb_bytes, hi'_val, List.append_assoc]
    congr 1
    have hdrop : vals.val.drop i.val = vals.val[i.val]'hilt :: vals.val.drop (i.val + 1) :=
      (List.getElem_cons_drop hilt).symm
    rw [hdrop, List.map_cons, List.flatMap_cons]

private theorem length_flatMap_fp_toBytes (l : List field.Fp) :
    (List.flatMap ZK60.Exec.Fp.toBytes (List.map toExecFp l)).length = 8 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hx : (ZK60.Exec.Fp.toBytes (toExecFp x)).length = 8 := ZK60.Exec.le64_length _
    omega

theorem Transcript.absorb_fp_eq (self : transcript.Transcript) (label : Slice Std.U8) (vals : Slice field.Fp)
    (hcap : 32 + 8 + label.length + 8 + 8 * vals.length ≤ UScalar.max .Usize) :
    transcript.Transcript.absorb_fp self label vals =
      ok (ofExecTr ((toExecTr self).absorbFp ZK60.Exec.blake3H
        (toExecBytes label.val) (vals.val.map toExecFp))) := by
  have h8 : (8#usize).val = 8 := by scalar_tac
  have hmul : (Slice.len vals).val * (8#usize).val ≤ UScalar.max .Usize := by
    rw [Slice.len_val, h8]; omega
  rcases uscalar_mul_val_ok (Slice.len vals) 8#usize hmul with ⟨mulRes, hmul_ok, _⟩
  have h0 : (0#usize).val = 0 := by scalar_tac
  have hvlen : vals.val.length = vals.length := rfl
  rcases absorb_fp_outer_loop_eq vals.length vals (alloc.vec.Vec.with_capacity Std.U8 mulRes) 0#usize
    (by omega) (by omega) (by simp [alloc.vec.Vec.with_capacity]; omega) with
    ⟨bytes1, hb1_ok, hb1_bytes⟩
  have hlen1 : (alloc.vec.Vec.deref bytes1).length = 8 * vals.length := by
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
    have h1 : (toExecBytes bytes1.val).length = bytes1.val.length := toExecBytes_length _
    rw [← h1, hb1_bytes]
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      toExecBytes_nil, List.nil_append, h0, List.drop_zero]
    exact length_flatMap_fp_toBytes vals.val
  unfold transcript.Transcript.absorb_fp; dsimp only
  rw [hmul_ok, bind_ok, hb1_ok, bind_ok]
  rw [Transcript.absorb_eq self label (alloc.vec.Vec.deref bytes1) (by omega)]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hb1_bytes, alloc.vec.Vec.with_capacity,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, toExecBytes_nil, List.nil_append, h0, List.drop_zero,
    ZK60.Exec.Tr.absorbFp]

private theorem absorb_fp2_inner_loop_eq :
    ∀ (rem : ℕ) (bytes : alloc.vec.Vec Std.U8) (b : Array Std.U8 16#usize) (j : Std.Usize),
      j.val ≤ 16 →
      16 - j.val = rem →
      bytes.length + rem ≤ UScalar.max .Usize →
      ∃ bytes' : alloc.vec.Vec Std.U8,
        transcript.Transcript.absorb_fp2_loop0_loop0 bytes b j = ok bytes' ∧
        bytes'.val = bytes.val ++ b.val.drop j.val := by
  intro rem
  induction rem with
  | zero =>
    intro bytes b j hj hrem _
    have h16 : (16#usize).val = 16 := by scalar_tac
    have hnotlt : ¬ (j < 16#usize) := by change ¬ (j.val < (16#usize).val); omega
    have hrun : transcript.Transcript.absorb_fp2_loop0_loop0 bytes b j = ok bytes := by
      unfold transcript.Transcript.absorb_fp2_loop0_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp2_loop0_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨bytes, hrun, ?_⟩
    have hb16 : b.val.length = 16 := by rw [b.property]; scalar_tac
    have : b.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ rem ih =>
    intro bytes b j hj hrem hcap
    have h16 : (16#usize).val = 16 := by scalar_tac
    have hlt : j < 16#usize := by change j.val < (16#usize).val; omega
    have hb16 : b.length = 16 := by simp [b.property]
    have hjlt : j.val < b.length := by omega
    rcases vec_push_ok bytes (b.val[j.val]'hjlt) (by omega) with ⟨bytes1, hb1_ok, hb1_val⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : j.val + (1#usize).val ≤ UScalar.max .Usize := by
      have := usize_max_ge_47; omega
    rcases uscalar_add_val_ok j 1#usize hadd_le with ⟨j', hj'_ok, hj'_val⟩
    rw [h1] at hj'_val
    have hb1_len : bytes1.length = bytes.length + 1 := by
      change bytes1.val.length = bytes.val.length + 1; simp [hb1_val]
    rcases ih bytes1 b j' (by omega) (by omega) (by omega) with ⟨bytes', hb'_ok, hb'_val⟩
    have hrun : transcript.Transcript.absorb_fp2_loop0_loop0 bytes b j = ok bytes' := by
      unfold transcript.Transcript.absorb_fp2_loop0_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp2_loop0_loop0.body]
      simp only [hlt, ↓reduceIte]
      rw [array_index_usize_ok b j hjlt, bind_ok, hb1_ok, bind_ok, hj'_ok, bind_ok, bind_ok]
      dsimp only
      exact hb'_ok
    refine ⟨bytes', hrun, ?_⟩
    rw [hb'_val, hb1_val, hj'_val, List.append_assoc, List.singleton_append, List.getElem_cons_drop]

private theorem absorb_fp2_outer_loop_eq :
    ∀ (rem : ℕ) (vals : Slice field.Fp2) (bytes : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val ≤ vals.length →
      vals.length - i.val = rem →
      bytes.length + 16 * rem ≤ UScalar.max .Usize →
      ∃ bytes' : alloc.vec.Vec Std.U8,
        transcript.Transcript.absorb_fp2_loop0 vals bytes i = ok bytes' ∧
        toExecBytes bytes'.val =
          toExecBytes bytes.val ++ ((vals.val.drop i.val).map toExecFp2).flatMap ZK60.Exec.Fp2.toBytes := by
  intro rem
  induction rem with
  | zero =>
    intro vals bytes i hi hrem _
    have hnotlt : ¬ (i < Slice.len vals) := by change ¬ (i.val < vals.length); omega
    have hrun : transcript.Transcript.absorb_fp2_loop0 vals bytes i = ok bytes := by
      unfold transcript.Transcript.absorb_fp2_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp2_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨bytes, hrun, ?_⟩
    have hlen_v : vals.val.length = vals.length := rfl
    have : vals.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ rem ih =>
    intro vals bytes i hi hrem hcap
    have hlt : i < Slice.len vals := by change i.val < vals.length; omega
    have hilt : i.val < vals.length := by omega
    rcases field_fp2_to_bytes_eq (vals.val[i.val]'hilt) with ⟨b, hb_ok, hb_bytes⟩
    have h0 : (0#usize).val = 0 := by scalar_tac
    rcases absorb_fp2_inner_loop_eq 16 bytes b 0#usize (by omega) (by omega) (by omega) with
      ⟨bytes1, hb1_ok, hb1_val⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have hv : vals.length ≤ UScalar.max .Usize := by
        rw [usize_max_eq]; exact vals.property
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_le with ⟨i', hi'_ok, hi'_val⟩
    rw [h1] at hi'_val
    have hb1_len : bytes1.length = bytes.length + 16 := by
      simp [alloc.vec.Vec.length, hb1_val, h0, b.property]
    rcases ih vals bytes1 i' (by omega) (by omega) (by omega) with ⟨bytes', hb'_ok, hb'_bytes⟩
    have hrun : transcript.Transcript.absorb_fp2_loop0 vals bytes i = ok bytes' := by
      unfold transcript.Transcript.absorb_fp2_loop0; rw [loop]
      dsimp only [transcript.Transcript.absorb_fp2_loop0.body]
      simp only [hlt, ↓reduceIte]
      rw [slice_index_usize_ok vals i hilt, bind_ok, hb_ok, bind_ok, hb1_ok, bind_ok, hi'_ok,
        bind_ok, bind_ok]
      dsimp only
      exact hb'_ok
    refine ⟨bytes', hrun, ?_⟩
    rw [hb'_bytes, hb1_val, h0, List.drop_zero, toExecBytes_append, hb_bytes, hi'_val, List.append_assoc]
    congr 1
    have hdrop : vals.val.drop i.val = vals.val[i.val]'hilt :: vals.val.drop (i.val + 1) :=
      (List.getElem_cons_drop hilt).symm
    rw [hdrop, List.map_cons, List.flatMap_cons]

private theorem length_flatMap_fp2_toBytes (l : List field.Fp2) :
    (List.flatMap ZK60.Exec.Fp2.toBytes (List.map toExecFp2 l)).length = 16 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hx : (ZK60.Exec.Fp2.toBytes (toExecFp2 x)).length = 16 := by
      simp [ZK60.Exec.Fp2.toBytes, ZK60.Exec.Fp.toBytes, ZK60.Exec.le64_length]
    omega

theorem Transcript.absorb_fp2_eq (self : transcript.Transcript) (label : Slice Std.U8) (vals : Slice field.Fp2)
    (hcap : 32 + 8 + label.length + 8 + 16 * vals.length ≤ UScalar.max .Usize) :
    transcript.Transcript.absorb_fp2 self label vals =
      ok (ofExecTr ((toExecTr self).absorbFp2 ZK60.Exec.blake3H
        (toExecBytes label.val) (vals.val.map toExecFp2))) := by
  have h16 : (16#usize).val = 16 := by scalar_tac
  have hmul : (Slice.len vals).val * (16#usize).val ≤ UScalar.max .Usize := by
    rw [Slice.len_val, h16]; omega
  rcases uscalar_mul_val_ok (Slice.len vals) 16#usize hmul with ⟨mulRes, hmul_ok, _⟩
  have h0 : (0#usize).val = 0 := by scalar_tac
  have hvlen : vals.val.length = vals.length := rfl
  rcases absorb_fp2_outer_loop_eq vals.length vals (alloc.vec.Vec.with_capacity Std.U8 mulRes) 0#usize
    (by omega) (by omega) (by simp [alloc.vec.Vec.with_capacity]; omega) with
    ⟨bytes1, hb1_ok, hb1_bytes⟩
  have hlen1 : (alloc.vec.Vec.deref bytes1).length = 16 * vals.length := by
    simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
    have h1 : (toExecBytes bytes1.val).length = bytes1.val.length := toExecBytes_length _
    rw [← h1, hb1_bytes]
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      toExecBytes_nil, List.nil_append, h0, List.drop_zero]
    exact length_flatMap_fp2_toBytes vals.val
  unfold transcript.Transcript.absorb_fp2; dsimp only
  rw [hmul_ok, bind_ok, hb1_ok, bind_ok]
  rw [Transcript.absorb_eq self label (alloc.vec.Vec.deref bytes1) (by omega)]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hb1_bytes, alloc.vec.Vec.with_capacity,
    alloc.vec.Vec.new, alloc.vec.Vec.from_val, toExecBytes_nil, List.nil_append, h0, List.drop_zero,
    ZK60.Exec.Tr.absorbFp2]

/-! ### `Transcript::squeeze_bytes`, `challenge_fp`, `challenge_fp2`, `challenge_fp2_vec` -/

theorem Transcript.squeeze_bytes_eq (self : transcript.Transcript)
    (hctr : self.counter.val < UScalar.max .U64) :
    let r := (toExecTr self).squeeze ZK60.Exec.blake3H
    transcript.Transcript.squeeze_bytes self = ok (ofExecDig r.1, ofExecTr r.2) := by
  unfold transcript.Transcript.squeeze_bytes
  simp only [core.option.Option.as_ref, hashtag_hasher_eq, lift, bind_ok]
  have h47 := usize_max_ge_47
  rcases blake3_hasher_update_eq { key := self.key, buf := alloc.vec.Vec.new Std.U8 }
    (Array.to_slice self.state) (by simp; omega) with ⟨h1, hh1_ok, hh1_key, hh1_buf⟩
  rw [hh1_ok, bind_ok]
  have hh1_len : h1.buf.length = 32 := by
    simp [alloc.vec.Vec.length, hh1_buf, Array.val_to_slice, self.state.property]
  set sqArr : Array Std.U8 7#usize := Array.make 7#usize
    [115#u8, 113#u8, 117#u8, 101#u8, 101#u8, 122#u8, 101#u8]
  have hsq_len : (Array.to_slice sqArr).length = 7 := by simp
  rcases blake3_hasher_update_eq h1 (Array.to_slice sqArr) (by omega) with ⟨h2, hh2_ok, hh2_key, hh2_buf⟩
  rw [hh2_ok, bind_ok]
  have hh2_len : h2.buf.length = 32 + 7 := by
    simp [alloc.vec.Vec.length, hh2_buf, hh1_len, Array.val_to_slice, sqArr]
  set ctrArr := core.num.U64.to_le_bytes self.counter
  have hctr_len : (Array.to_slice ctrArr).length = 8 := by simp
  rcases blake3_hasher_update_eq h2 (Array.to_slice ctrArr) (by omega) with ⟨h3, hh3_ok, hh3_key, hh3_buf⟩
  rw [hh3_ok, bind_ok]
  have h1_64 : (1#u64).val = 1 := by scalar_tac
  rcases uscalar_add_val_ok self.counter 1#u64 (by omega) with ⟨ctr', hctr'_ok, hctr'_val⟩
  rw [hctr'_ok, bind_ok, blake3_hasher_finalize_eq, bind_ok]
  unfold blake3.Hash.as_bytes
  simp only [bind_ok]
  have hmsg : toExecBytes h3.buf.val =
      ZK60.Exec.squeezeMsg (toExecDig self.state) (UInt64.ofBitVec self.counter.bv) := by
    simp only [hh3_buf, hh2_buf, hh1_buf, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.nil_append, Array.val_to_slice, toExecBytes_append, ZK60.Exec.squeezeMsg,
      toExecDig_toList, List.append_assoc]
    congr 1
    simp only [sqArr, Array.make_val, squeezeTag_bytes, ctrArr, u64_to_le_bytes_eq]
  have hkey_eq : h3.key = self.key := by rw [hh3_key, hh2_key, hh1_key]
  rw [hmsg, hkey_eq]
  have hctr_eq : ctr' = ⟨(UInt64.ofBitVec self.counter.bv + 1).toBitVec⟩ := by
    apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
    change ctr'.val = (UInt64.ofBitVec self.counter.bv + 1).toNat
    rw [hctr'_val, h1_64, UInt64.toNat_add, UInt64.toNat_ofBitVec, UInt64.toNat_one]
    have hmax := u64_max_eq
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hctr_eq]
  rcases self with ⟨st, ctr, key⟩
  simp only [ZK60.Exec.Tr.squeeze, toExecTr, ofExecTr, Option.map_map]
  cases key <;> simp

private theorem squeeze_counter_val (self : transcript.Transcript)
    (hctr : self.counter.val < UScalar.max .U64) :
    (ofExecTr ((toExecTr self).squeeze ZK60.Exec.blake3H).2).counter.val = self.counter.val + 1 := by
  change (UInt64.ofBitVec self.counter.bv + 1).toNat = self.counter.val + 1
  rw [UInt64.toNat_add, UInt64.toNat_ofBitVec, UInt64.toNat_one]
  have hlt : self.counter.bv.toNat + 1 < 2 ^ 64 := by
    have hmax := u64_max_eq
    change self.counter.val + 1 < 2 ^ 64
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem take16_eq_list (b : Array Std.U8 32#usize) :
    [b.val[0]'(by rw [b.property]; scalar_tac), b.val[1]'(by rw [b.property]; scalar_tac),
     b.val[2]'(by rw [b.property]; scalar_tac), b.val[3]'(by rw [b.property]; scalar_tac),
     b.val[4]'(by rw [b.property]; scalar_tac), b.val[5]'(by rw [b.property]; scalar_tac),
     b.val[6]'(by rw [b.property]; scalar_tac), b.val[7]'(by rw [b.property]; scalar_tac),
     b.val[8]'(by rw [b.property]; scalar_tac), b.val[9]'(by rw [b.property]; scalar_tac),
     b.val[10]'(by rw [b.property]; scalar_tac), b.val[11]'(by rw [b.property]; scalar_tac),
     b.val[12]'(by rw [b.property]; scalar_tac), b.val[13]'(by rw [b.property]; scalar_tac),
     b.val[14]'(by rw [b.property]; scalar_tac), b.val[15]'(by rw [b.property]; scalar_tac)] =
    b.val.take 16 := by
  have hb32 : b.val.length = 32 := by rw [b.property]; scalar_tac
  refine List.ext_getElem (by simp [hb32]) (fun j hj1 hj2 => ?_)
  have hj16 : j < 16 := by simpa using hj1
  rw [List.getElem_take]
  interval_cases j <;> rfl

private theorem drop16_eq_list (b : Array Std.U8 32#usize) :
    [b.val[16]'(by rw [b.property]; scalar_tac), b.val[17]'(by rw [b.property]; scalar_tac),
     b.val[18]'(by rw [b.property]; scalar_tac), b.val[19]'(by rw [b.property]; scalar_tac),
     b.val[20]'(by rw [b.property]; scalar_tac), b.val[21]'(by rw [b.property]; scalar_tac),
     b.val[22]'(by rw [b.property]; scalar_tac), b.val[23]'(by rw [b.property]; scalar_tac),
     b.val[24]'(by rw [b.property]; scalar_tac), b.val[25]'(by rw [b.property]; scalar_tac),
     b.val[26]'(by rw [b.property]; scalar_tac), b.val[27]'(by rw [b.property]; scalar_tac),
     b.val[28]'(by rw [b.property]; scalar_tac), b.val[29]'(by rw [b.property]; scalar_tac),
     b.val[30]'(by rw [b.property]; scalar_tac), b.val[31]'(by rw [b.property]; scalar_tac)] =
    b.val.drop 16 := by
  have hb32 : b.val.length = 32 := by rw [b.property]; scalar_tac
  refine List.ext_getElem (by simp [hb32]) (fun j hj1 hj2 => ?_)
  have hj16 : j < 16 := by simpa using hj1
  rw [List.getElem_drop]
  interval_cases j <;> rfl

theorem Transcript.challenge_fp_eq (self : transcript.Transcript)
    (hctr : self.counter.val < UScalar.max .U64) :
    let r := (toExecTr self).challengeFp ZK60.Exec.blake3H
    transcript.Transcript.challenge_fp self = ok (ofExecFp r.1, ofExecTr r.2) := by
  unfold transcript.Transcript.challenge_fp
  rw [Transcript.squeeze_bytes_eq self hctr, bind_ok]
  simp only [uncurry_apply_pair]
  set out := ((toExecTr self).squeeze ZK60.Exec.blake3H).1
  set b := ofExecDig out
  have hb32 : b.val.length = 32 := by rw [b.property]; scalar_tac
  have hb : ∀ (k : Std.Usize) (hk : k.val < 32), Array.index_usize b k = ok (b.val[k.val]'(by omega)) :=
    fun k hk => array_index_usize_ok b k (by change k.val < b.val.length; omega)
  rw [hb 0#usize (by scalar_tac), bind_ok, hb 1#usize (by scalar_tac), bind_ok,
      hb 2#usize (by scalar_tac), bind_ok, hb 3#usize (by scalar_tac), bind_ok,
      hb 4#usize (by scalar_tac), bind_ok, hb 5#usize (by scalar_tac), bind_ok,
      hb 6#usize (by scalar_tac), bind_ok, hb 7#usize (by scalar_tac), bind_ok,
      hb 8#usize (by scalar_tac), bind_ok, hb 9#usize (by scalar_tac), bind_ok,
      hb 10#usize (by scalar_tac), bind_ok, hb 11#usize (by scalar_tac), bind_ok,
      hb 12#usize (by scalar_tac), bind_ok, hb 13#usize (by scalar_tac), bind_ok,
      hb 14#usize (by scalar_tac), bind_ok, hb 15#usize (by scalar_tac), bind_ok]
  simp only [lift, bind_ok, field_fp_from_u128_eq]
  dsimp only [ZK60.Exec.Tr.challengeFp, ZK60.Exec.challengeFpOf]
  congr 2
  congr 1
  rw [u128_from_le_bytes_val, Array.make_val]
  have h16 : [b.val[(0#usize).val]'(by rw [hb32]; scalar_tac), b.val[(1#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(2#usize).val]'(by rw [hb32]; scalar_tac), b.val[(3#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(4#usize).val]'(by rw [hb32]; scalar_tac), b.val[(5#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(6#usize).val]'(by rw [hb32]; scalar_tac), b.val[(7#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(8#usize).val]'(by rw [hb32]; scalar_tac), b.val[(9#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(10#usize).val]'(by rw [hb32]; scalar_tac), b.val[(11#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(12#usize).val]'(by rw [hb32]; scalar_tac), b.val[(13#usize).val]'(by rw [hb32]; scalar_tac),
      b.val[(14#usize).val]'(by rw [hb32]; scalar_tac), b.val[(15#usize).val]'(by rw [hb32]; scalar_tac)] =
      b.val.take 16 := by
    have h0 : (0#usize).val = 0 := by scalar_tac
    have h1 : (1#usize).val = 1 := by scalar_tac
    have h2 : (2#usize).val = 2 := by scalar_tac
    have h3 : (3#usize).val = 3 := by scalar_tac
    have h4 : (4#usize).val = 4 := by scalar_tac
    have h5 : (5#usize).val = 5 := by scalar_tac
    have h6 : (6#usize).val = 6 := by scalar_tac
    have h7 : (7#usize).val = 7 := by scalar_tac
    have h8 : (8#usize).val = 8 := by scalar_tac
    have h9 : (9#usize).val = 9 := by scalar_tac
    have h10 : (10#usize).val = 10 := by scalar_tac
    have h11 : (11#usize).val = 11 := by scalar_tac
    have h12 : (12#usize).val = 12 := by scalar_tac
    have h13 : (13#usize).val = 13 := by scalar_tac
    have h14 : (14#usize).val = 14 := by scalar_tac
    have h15 : (15#usize).val = 15 := by scalar_tac
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    exact take16_eq_list b
  rw [h16]
  have htake : toExecBytes (b.val.take 16) = out.toList.take 16 := by
    rw [show toExecBytes (b.val.take 16) = (toExecBytes b.val).take 16 from List.map_take]
    simp [b, ofExecDig_val]
  rw [htake]

theorem Transcript.challenge_fp2_eq (self : transcript.Transcript)
    (hctr : self.counter.val < UScalar.max .U64) :
    let r := (toExecTr self).challengeFp2 ZK60.Exec.blake3H
    transcript.Transcript.challenge_fp2 self = ok (ofExecFp2 r.1, ofExecTr r.2) := by
  unfold transcript.Transcript.challenge_fp2
  rw [Transcript.squeeze_bytes_eq self hctr, bind_ok]
  simp only [uncurry_apply_pair]
  set out := ((toExecTr self).squeeze ZK60.Exec.blake3H).1
  set b := ofExecDig out
  have hb32 : b.val.length = 32 := by rw [b.property]; scalar_tac
  have hb : ∀ (k : Std.Usize) (hk : k.val < 32), Array.index_usize b k = ok (b.val[k.val]'(by omega)) :=
    fun k hk => array_index_usize_ok b k (by change k.val < b.val.length; omega)
  rw [hb 0#usize (by scalar_tac), bind_ok, hb 1#usize (by scalar_tac), bind_ok,
      hb 2#usize (by scalar_tac), bind_ok, hb 3#usize (by scalar_tac), bind_ok,
      hb 4#usize (by scalar_tac), bind_ok, hb 5#usize (by scalar_tac), bind_ok,
      hb 6#usize (by scalar_tac), bind_ok, hb 7#usize (by scalar_tac), bind_ok,
      hb 8#usize (by scalar_tac), bind_ok, hb 9#usize (by scalar_tac), bind_ok,
      hb 10#usize (by scalar_tac), bind_ok, hb 11#usize (by scalar_tac), bind_ok,
      hb 12#usize (by scalar_tac), bind_ok, hb 13#usize (by scalar_tac), bind_ok,
      hb 14#usize (by scalar_tac), bind_ok, hb 15#usize (by scalar_tac), bind_ok,
      hb 16#usize (by scalar_tac), bind_ok, hb 17#usize (by scalar_tac), bind_ok,
      hb 18#usize (by scalar_tac), bind_ok, hb 19#usize (by scalar_tac), bind_ok,
      hb 20#usize (by scalar_tac), bind_ok, hb 21#usize (by scalar_tac), bind_ok,
      hb 22#usize (by scalar_tac), bind_ok, hb 23#usize (by scalar_tac), bind_ok,
      hb 24#usize (by scalar_tac), bind_ok, hb 25#usize (by scalar_tac), bind_ok,
      hb 26#usize (by scalar_tac), bind_ok, hb 27#usize (by scalar_tac), bind_ok,
      hb 28#usize (by scalar_tac), bind_ok, hb 29#usize (by scalar_tac), bind_ok,
      hb 30#usize (by scalar_tac), bind_ok, hb 31#usize (by scalar_tac), bind_ok]
  simp only [lift, bind_ok, field_fp_from_u128_eq, field.Fp2.new]
  dsimp only [ZK60.Exec.Tr.challengeFp2, ZK60.Exec.challengeFp2Of, ofExecFp2]
  have h0 : (0#usize).val = 0 := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h2 : (2#usize).val = 2 := by scalar_tac
  have h3 : (3#usize).val = 3 := by scalar_tac
  have h4 : (4#usize).val = 4 := by scalar_tac
  have h5 : (5#usize).val = 5 := by scalar_tac
  have h6 : (6#usize).val = 6 := by scalar_tac
  have h7 : (7#usize).val = 7 := by scalar_tac
  have h8 : (8#usize).val = 8 := by scalar_tac
  have h9 : (9#usize).val = 9 := by scalar_tac
  have h10 : (10#usize).val = 10 := by scalar_tac
  have h11 : (11#usize).val = 11 := by scalar_tac
  have h12 : (12#usize).val = 12 := by scalar_tac
  have h13 : (13#usize).val = 13 := by scalar_tac
  have h14 : (14#usize).val = 14 := by scalar_tac
  have h15 : (15#usize).val = 15 := by scalar_tac
  have h16 : (16#usize).val = 16 := by scalar_tac
  have h17 : (17#usize).val = 17 := by scalar_tac
  have h18 : (18#usize).val = 18 := by scalar_tac
  have h19 : (19#usize).val = 19 := by scalar_tac
  have h20 : (20#usize).val = 20 := by scalar_tac
  have h21 : (21#usize).val = 21 := by scalar_tac
  have h22 : (22#usize).val = 22 := by scalar_tac
  have h23 : (23#usize).val = 23 := by scalar_tac
  have h24 : (24#usize).val = 24 := by scalar_tac
  have h25 : (25#usize).val = 25 := by scalar_tac
  have h26 : (26#usize).val = 26 := by scalar_tac
  have h27 : (27#usize).val = 27 := by scalar_tac
  have h28 : (28#usize).val = 28 := by scalar_tac
  have h29 : (29#usize).val = 29 := by scalar_tac
  have h30 : (30#usize).val = 30 := by scalar_tac
  have h31 : (31#usize).val = 31 := by scalar_tac
  have hlo : toExecBytes (b.val.take 16) = out.toList.take 16 := by
    rw [show toExecBytes (b.val.take 16) = (toExecBytes b.val).take 16 from List.map_take]
    simp [b, ofExecDig_val]
  have hhi : toExecBytes (b.val.drop 16) = out.toList.drop 16 := by
    rw [show toExecBytes (b.val.drop 16) = (toExecBytes b.val).drop 16 from List.map_drop]
    simp [b, ofExecDig_val]
  simp only [u128_from_le_bytes_val, Array.make_val,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31,
    take16_eq_list b, drop16_eq_list b, hlo, hhi]
  rfl

private theorem challenge_fp2_vec_loop_eq :
    ∀ (rem : ℕ) (self : transcript.Transcript) (n : Std.Usize)
      (out : alloc.vec.Vec field.Fp2) (i : Std.Usize),
      i.val ≤ n.val →
      n.val - i.val = rem →
      out.length + rem ≤ UScalar.max .Usize →
      self.counter.val + rem ≤ UScalar.max .U64 →
      let r := (toExecTr self).challengeFp2Vec ZK60.Exec.blake3H rem
      ∃ out' : alloc.vec.Vec field.Fp2,
        transcript.Transcript.challenge_fp2_vec_loop self n out i = ok (out', ofExecTr r.2) ∧
        out'.val.map toExecFp2 = out.val.map toExecFp2 ++ r.1 := by
  intro rem
  induction rem with
  | zero =>
    intro self n out i hle hrem _ _
    have hnotlt : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    have hrun : transcript.Transcript.challenge_fp2_vec_loop self n out i = ok (out, self) := by
      unfold transcript.Transcript.challenge_fp2_vec_loop; rw [loop]
      dsimp only [transcript.Transcript.challenge_fp2_vec_loop.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨out, ?_, by simp [ZK60.Exec.Tr.challengeFp2Vec]⟩
    simpa [ZK60.Exec.Tr.challengeFp2Vec] using hrun
  | succ rem ih =>
    intro self n out i hle hrem hcap hctr
    have hlt : i < n := by change i.val < n.val; omega
    have hctr1 : self.counter.val < UScalar.max .U64 := by omega
    set step := (toExecTr self).challengeFp2 ZK60.Exec.blake3H
    rcases vec_push_ok out (ofExecFp2 step.1) (by omega) with ⟨out1, hout1_ok, hout1_val⟩
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : i.val + (1#usize).val ≤ UScalar.max .Usize := by
      have hn : n.val ≤ UScalar.max .Usize := by
        simp only [UScalar.max]; have := n.hBounds; omega
      omega
    rcases uscalar_add_val_ok i 1#usize hadd_le with ⟨i', hi'_ok, hi'_val⟩
    rw [h1] at hi'_val
    have hout1_len : out1.length = out.length + 1 := by
      change out1.val.length = out.val.length + 1; simp [hout1_val]
    have hctr_next : (ofExecTr step.2).counter.val + rem ≤ UScalar.max .U64 := by
      have hv : (ofExecTr step.2).counter.val = self.counter.val + 1 := squeeze_counter_val self hctr1
      omega
    rcases ih (ofExecTr step.2) n out1 i' (by omega) (by omega) (by omega) hctr_next with
      ⟨out', hout'_ok, hout'_map⟩
    have hrun : transcript.Transcript.challenge_fp2_vec_loop self n out i =
        ok (out', ofExecTr ((toExecTr (ofExecTr step.2)).challengeFp2Vec ZK60.Exec.blake3H rem).2) := by
      unfold transcript.Transcript.challenge_fp2_vec_loop; rw [loop]
      dsimp only [transcript.Transcript.challenge_fp2_vec_loop.body]
      simp only [hlt, ↓reduceIte]
      rw [Transcript.challenge_fp2_eq self hctr1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hout1_ok, bind_ok, hi'_ok, bind_ok, bind_ok]
      dsimp only
      exact hout'_ok
    refine ⟨out', ?_, ?_⟩
    · simpa [ZK60.Exec.Tr.challengeFp2Vec, step] using hrun
    · simp only [ZK60.Exec.Tr.challengeFp2Vec]
      rw [hout'_map, toExecTr_ofExecTr, hout1_val, List.map_append, List.map_singleton,
        toExecFp2_ofExecFp2, List.append_assoc, List.singleton_append]

theorem Transcript.challenge_fp2_vec_eq (self : transcript.Transcript) (n : Std.Usize)
    (hctr : self.counter.val + n.val ≤ UScalar.max .U64) :
    let r := (toExecTr self).challengeFp2Vec ZK60.Exec.blake3H n.val
    ∃ out : alloc.vec.Vec field.Fp2,
      transcript.Transcript.challenge_fp2_vec self n = ok (out, ofExecTr r.2) ∧
      out.val.map toExecFp2 = r.1 := by
  unfold transcript.Transcript.challenge_fp2_vec
  have h0 : (0#usize).val = 0 := by scalar_tac
  have hn_le : n.val ≤ UScalar.max .Usize := by
    simp only [UScalar.max]; have := n.hBounds; omega
  rcases challenge_fp2_vec_loop_eq n.val self n (alloc.vec.Vec.with_capacity field.Fp2 n) 0#usize
    (by omega) (by omega) (by simp [alloc.vec.Vec.with_capacity]; omega) hctr with
    ⟨out, hout_ok, hout_map⟩
  refine ⟨out, hout_ok, ?_⟩
  simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hout_map

/-! ### `Transcript::challenge_indices` (power-of-two equivalence, success & refusal parity) -/

private theorem nat_isPowerOfTwo_eq_isPow2 (b : ℕ) :
    decide b.isPowerOfTwo = ZK60.Exec.isPow2 b := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ZK60.Exec.isPow2, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.ne_of_gt (Nat.two_pow_pos k), ?_⟩
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  · rintro ⟨hb0, hand0⟩
    refine ⟨Nat.log2 b, ?_⟩
    have hle : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb0
    have hlt : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb0).mp (Nat.lt_succ_self _)
    by_contra hne
    have hgt : 2 ^ Nat.log2 b < b := lt_of_le_of_ne hle (Ne.symm hne)
    have htb1 : b.testBit (Nat.log2 b) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : b / 2 ^ Nat.log2 b = 1 := by
        have hpos := Nat.two_pow_pos (Nat.log2 b)
        have h1 : 1 ≤ b / 2 ^ Nat.log2 b := Nat.div_pos hle hpos
        have h2 : b / 2 ^ Nat.log2 b < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ])
        omega
      simp [hdiv]
    have htb2 : (b - 1).testBit (Nat.log2 b) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (b - 1) / 2 ^ Nat.log2 b = 1 := by
        have hpos := Nat.two_pow_pos (Nat.log2 b)
        have h1 : 1 ≤ (b - 1) / 2 ^ Nat.log2 b := Nat.div_pos (by omega) hpos
        have h2 : (b - 1) / 2 ^ Nat.log2 b < 2 := Nat.div_lt_of_lt_mul (by
          have : b - 1 < 2 ^ (Nat.log2 b + 1) := by omega
          rwa [← Nat.pow_succ])
        omega
      simp [hdiv]
    have htb_and : (b &&& (b - 1)).testBit (Nat.log2 b) = true := by
      rw [Nat.testBit_and, htb1, htb2]; rfl
    rw [hand0, Nat.zero_testBit] at htb_and
    exact Bool.false_ne_true htb_and

private theorem nat_mod_pow_and_eq (v k m : ℕ) (hkm : k ≤ m) :
    (v % 2 ^ m) &&& (2 ^ k - 1) = v &&& (2 ^ k - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 hkm)

private theorem chunk8_at_eq (d : ZK60.Exec.Dig) (c : ℕ) (hc : c < 4) :
    let b := ofExecDig d
    let off := c * 8
    toExecBytes [b.val[off]'(by rw [b.property]; scalar_tac),
      b.val[off + 1]'(by rw [b.property]; scalar_tac),
      b.val[off + 2]'(by rw [b.property]; scalar_tac),
      b.val[off + 3]'(by rw [b.property]; scalar_tac),
      b.val[off + 4]'(by rw [b.property]; scalar_tac),
      b.val[off + 5]'(by rw [b.property]; scalar_tac),
      b.val[off + 6]'(by rw [b.property]; scalar_tac),
      b.val[off + 7]'(by rw [b.property]; scalar_tac)] =
    (ZK60.Exec.chunks8 d)[c]'(by simp [ZK60.Exec.chunks8]; omega) := by
  dsimp only
  have hd32 : d.toList.length = 32 := d.2
  have hb32 : (ofExecDig d).val.length = 32 := by rw [(ofExecDig d).property]; scalar_tac
  have hget : ∀ (j : ℕ) (hj : j < 32),
      UInt8.ofBitVec ((ofExecDig d).val[j]'(by omega)).bv = d.toList[j]'(by omega) := by
    intro j hj
    have h1 : (toExecBytes (ofExecDig d).val)[j]'(by rw [toExecBytes_length]; omega) =
        d.toList[j]'(by omega) := by
      simp [ofExecDig_val]
    simpa [toExecBytes] using h1
  simp (disch := omega) only [toExecBytes, List.map_cons, List.map_nil, hget]
  interval_cases c
  · simp only [ZK60.Exec.chunks8, List.getElem_cons_zero]
    refine List.ext_getElem (by simp [hd32]) (fun j hj1 hj2 => ?_)
    have hj8 : j < 8 := by simpa using hj1
    rw [List.getElem_take]; interval_cases j <;> rfl
  · simp only [ZK60.Exec.chunks8, List.getElem_cons_succ, List.getElem_cons_zero]
    refine List.ext_getElem (by simp [hd32]) (fun j hj1 hj2 => ?_)
    have hj8 : j < 8 := by simpa using hj1
    rw [List.getElem_take, List.getElem_drop]; interval_cases j <;> rfl
  · simp only [ZK60.Exec.chunks8, List.getElem_cons_succ, List.getElem_cons_zero]
    refine List.ext_getElem (by simp [hd32]) (fun j hj1 hj2 => ?_)
    have hj8 : j < 8 := by simpa using hj1
    rw [List.getElem_take, List.getElem_drop]; interval_cases j <;> rfl
  · simp only [ZK60.Exec.chunks8, List.getElem_cons_succ, List.getElem_cons_zero]
    refine List.ext_getElem (by simp [hd32]) (fun j hj1 hj2 => ?_)
    have hj8 : j < 8 := by simpa using hj1
    rw [List.getElem_drop]; interval_cases j <;> rfl

private theorem challenge_indices_inner_step
    (n bound : Std.Usize) (out : alloc.vec.Vec Std.Usize) (d : ZK60.Exec.Dig) (c : Std.Usize)
    (hpow : ZK60.Exec.isPow2 bound.val = true)
    (hc : c.val < 4)
    (hlen_lt : out.length < n.val) :
    ∃ (out1 : alloc.vec.Vec Std.Usize) (c' : Std.Usize),
      transcript.Transcript.challenge_indices_loop0_loop0.body n bound (ofExecDig d) out c =
        ok (ControlFlow.cont (out1, c')) ∧
      c'.val = c.val + 1 ∧
      out1.val.map UScalar.val = out.val.map UScalar.val ++
        [ZK60.Exec.leNat ((ZK60.Exec.chunks8 d)[c.val]'(by simp [ZK60.Exec.chunks8]; omega)) &&& (bound.val - 1)] ∧
      out1.length = out.length + 1 := by
  have h4 : (4#usize).val = 4 := by scalar_tac
  have hlt4 : c < 4#usize := by change c.val < (4#usize).val; omega
  have hne : alloc.vec.Vec.len out ≠ n := by
    intro h
    have := congrArg UScalar.val h
    simp only [alloc.vec.Vec.len_val] at this
    omega
  have h47 := usize_max_ge_47
  have h8 : (8#usize).val = 8 := by scalar_tac
  have h1 : (1#usize).val = 1 := by scalar_tac
  have h2 : (2#usize).val = 2 := by scalar_tac
  have h3 : (3#usize).val = 3 := by scalar_tac
  have h5 : (5#usize).val = 5 := by scalar_tac
  have h6 : (6#usize).val = 6 := by scalar_tac
  have h7 : (7#usize).val = 7 := by scalar_tac
  have hmul_le : c.val * (8#usize).val ≤ UScalar.max .Usize := by rw [h8]; omega
  rcases uscalar_mul_val_ok c 8#usize hmul_le with ⟨off, hoff_ok, hoff_val⟩
  rw [h8] at hoff_val
  have hadd_off : ∀ (k : Std.Usize), k.val ≤ 7 →
      ∃ r : Std.Usize, off + k = ok r ∧ r.val = c.val * 8 + k.val := by
    intro k hk
    rcases uscalar_add_val_ok off k (by omega) with ⟨r, hr_ok, hr_val⟩
    exact ⟨r, hr_ok, by omega⟩
  rcases hadd_off 1#usize (by omega) with ⟨o1, ho1_ok, ho1_val⟩
  rcases hadd_off 2#usize (by omega) with ⟨o2, ho2_ok, ho2_val⟩
  rcases hadd_off 3#usize (by omega) with ⟨o3, ho3_ok, ho3_val⟩
  rcases hadd_off 4#usize (by omega) with ⟨o4, ho4_ok, ho4_val⟩
  rcases hadd_off 5#usize (by omega) with ⟨o5, ho5_ok, ho5_val⟩
  rcases hadd_off 6#usize (by omega) with ⟨o6, ho6_ok, ho6_val⟩
  rcases hadd_off 7#usize (by omega) with ⟨o7, ho7_ok, ho7_val⟩
  set b := ofExecDig d
  have hb32 : b.val.length = 32 := by rw [b.property]; scalar_tac
  have hpow_ex : bound.val.isPowerOfTwo := of_decide_eq_true (by
    rw [nat_isPowerOfTwo_eq_isPow2]; exact hpow)
  rcases hpow_ex with ⟨k, hk_eq⟩
  have hbound_pos : 1 ≤ bound.val := by rw [hk_eq]; exact Nat.one_le_two_pow
  rcases uscalar_sub_val_ok bound 1#usize (by omega) with ⟨bm1, hbm1_ok, hbm1_val⟩
  rw [h1] at hbm1_val
  set arr := Array.make 8#usize
    [b.val[off.val]'(by omega), b.val[o1.val]'(by omega), b.val[o2.val]'(by omega),
     b.val[o3.val]'(by omega), b.val[o4.val]'(by omega), b.val[o5.val]'(by omega),
     b.val[o6.val]'(by omega), b.val[o7.val]'(by omega)]
  set idxVal : Std.Usize := UScalar.cast .Usize (core.num.U64.from_le_bytes arr) &&& bm1
  have hidx_val : idxVal.val =
      ZK60.Exec.leNat ((ZK60.Exec.chunks8 d)[c.val]'(by simp [ZK60.Exec.chunks8]; omega)) &&& (bound.val - 1) := by
    have hk_le : k ≤ UScalarTy.Usize.numBits := by
      have hblt : 2 ^ k < 2 ^ UScalarTy.Usize.numBits := by rw [← hk_eq]; exact bound.bv.isLt
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hblt)
    have hand : idxVal.val = (UScalar.cast .Usize (core.num.U64.from_le_bytes arr)).val &&& (bound.val - 1) := by
      change ((UScalar.cast .Usize (core.num.U64.from_le_bytes arr)).bv &&& bm1.bv).toNat = _
      rw [BitVec.toNat_and]
      change (UScalar.cast .Usize (core.num.U64.from_le_bytes arr)).val &&& bm1.val = _
      rw [hbm1_val]
    rw [hand, UScalar.cast_val_eq, hk_eq, nat_mod_pow_and_eq _ k _ hk_le, u64_from_le_bytes_val]
    congr 2
    simp only [arr, Array.make_val, hoff_val, ho1_val, ho2_val, ho3_val, ho4_val, ho5_val, ho6_val, ho7_val,
      h1, h2, h3, h4, h5, h6, h7]
    exact chunk8_at_eq d c.val (by omega)
  have hn_le_max : n.val ≤ UScalar.max .Usize := by
    simp only [UScalar.max]; have := n.hBounds; omega
  rcases vec_push_ok out idxVal (by omega) with ⟨out1, hout1_ok, hout1_val⟩
  have hadd_c : c.val + (1#usize).val ≤ UScalar.max .Usize := by omega
  rcases uscalar_add_val_ok c 1#usize hadd_c with ⟨c', hc'_ok, hc'_val⟩
  rw [h1] at hc'_val
  have hout1_len : out1.length = out.length + 1 := by
    change out1.val.length = out.val.length + 1; simp [hout1_val]
  refine ⟨out1, c', ?_, hc'_val, ?_, hout1_len⟩
  · dsimp only [transcript.Transcript.challenge_indices_loop0_loop0.body]
    simp only [hlt4, ↓reduceIte, hne]
    rw [hoff_ok, bind_ok]
    have hbidx : ∀ (x : Std.Usize) (hx : x.val < 32), b.index_usize x = ok (b.val[x.val]'(by omega)) :=
      fun x hx => array_index_usize_ok b x (by change x.val < b.val.length; omega)
    rw [hbidx off (by omega), bind_ok,
        ho1_ok, bind_ok, hbidx o1 (by omega), bind_ok,
        ho2_ok, bind_ok, hbidx o2 (by omega), bind_ok,
        ho3_ok, bind_ok, hbidx o3 (by omega), bind_ok,
        ho4_ok, bind_ok, hbidx o4 (by omega), bind_ok,
        ho5_ok, bind_ok, hbidx o5 (by omega), bind_ok,
        ho6_ok, bind_ok, hbidx o6 (by omega), bind_ok,
        ho7_ok, bind_ok, hbidx o7 (by omega), bind_ok]
    simp only [lift, bind_ok]
    rw [hbm1_ok, bind_ok, hout1_ok, bind_ok, hc'_ok, bind_ok]
  · rw [hout1_val, List.map_append, List.map_singleton, hidx_val]

private theorem challenge_indices_inner_eq :
    ∀ (steps : ℕ) (n bound : Std.Usize) (out : alloc.vec.Vec Std.Usize)
      (d : ZK60.Exec.Dig) (c : Std.Usize),
      ZK60.Exec.isPow2 bound.val = true →
      c.val ≤ 4 →
      4 - c.val = steps →
      out.length ≤ n.val →
      ∃ out' : alloc.vec.Vec Std.Usize,
        transcript.Transcript.challenge_indices_loop0_loop0 n bound out (ofExecDig d) c = ok out' ∧
        out'.val.map UScalar.val =
          out.val.map UScalar.val ++
            (((ZK60.Exec.chunks8 d).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))).drop c.val).take
              (n.val - out.length) := by
  intro steps
  induction steps with
  | zero =>
    intro n bound out d c _ hc hsteps _
    have h4 : (4#usize).val = 4 := by scalar_tac
    have hnotlt : ¬ (c < 4#usize) := by change ¬ (c.val < (4#usize).val); omega
    have hrun : transcript.Transcript.challenge_indices_loop0_loop0 n bound out (ofExecDig d) c = ok out := by
      unfold transcript.Transcript.challenge_indices_loop0_loop0; rw [loop]
      dsimp only [transcript.Transcript.challenge_indices_loop0_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨out, hrun, ?_⟩
    have hlen : ((ZK60.Exec.chunks8 d).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))).length = 4 := by
      simp [ZK60.Exec.chunks8]
    have hdrop : (((ZK60.Exec.chunks8 d).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))).drop c.val) = [] :=
      List.drop_eq_nil_of_le (by omega)
    simp [hdrop]
  | succ steps ih =>
    intro n bound out d c hpow hc hsteps hlen_le
    have h4 : (4#usize).val = 4 := by scalar_tac
    have hlt4 : c < 4#usize := by change c.val < (4#usize).val; omega
    by_cases heq : alloc.vec.Vec.len out = n
    · have hrun : transcript.Transcript.challenge_indices_loop0_loop0 n bound out (ofExecDig d) c = ok out := by
        unfold transcript.Transcript.challenge_indices_loop0_loop0; rw [loop]
        dsimp only [transcript.Transcript.challenge_indices_loop0_loop0.body]
        simp only [hlt4, ↓reduceIte, heq, bind_ok]
      have hlen_eq : out.length = n.val := by
        have := congrArg UScalar.val heq; simpa using this
      refine ⟨out, hrun, ?_⟩
      simp [hlen_eq]
    · have hlen_lt : out.length < n.val := by
        have hne : out.length ≠ n.val := fun h => heq (uscalar_eq_of_bv (BitVec.eq_of_toNat_eq (by
          simpa using h)))
        omega
      rcases challenge_indices_inner_step n bound out d c hpow (by omega) hlen_lt with
        ⟨out1, c', hbody_ok, hc'_val, hout1_map, hout1_len⟩
      rcases ih n bound out1 d c' hpow (by omega) (by omega) (by omega) with
        ⟨out', hout'_ok, hout'_map⟩
      have hrun : transcript.Transcript.challenge_indices_loop0_loop0 n bound out (ofExecDig d) c = ok out' := by
        unfold transcript.Transcript.challenge_indices_loop0_loop0; rw [loop]
        dsimp only
        rw [hbody_ok, bind_ok]
        exact hout'_ok
      refine ⟨out', hrun, ?_⟩
      rw [hout'_map, hout1_map, List.append_assoc, List.singleton_append, hc'_val, hout1_len]
      congr 1
      set vals := (ZK60.Exec.chunks8 d).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))
      have hc_lt_vals : c.val < vals.length := by simp [vals, ZK60.Exec.chunks8]; omega
      have hrem_eq : n.val - out.length = (n.val - (out.length + 1)) + 1 := by omega
      rw [hrem_eq]
      have hdrop_cons : vals.drop c.val = vals[c.val]'hc_lt_vals :: vals.drop (c.val + 1) :=
        (List.getElem_cons_drop hc_lt_vals).symm
      rw [hdrop_cons, List.take_succ_cons]
      simp [vals]

private theorem challenge_indices_outer_eq :
    ∀ (rounds : ℕ) (self : transcript.Transcript) (n bound : Std.Usize)
      (out : alloc.vec.Vec Std.Usize) (fuel : ℕ),
      ZK60.Exec.isPow2 bound.val = true →
      out.length ≤ n.val →
      (n.val - out.length + 3) / 4 = rounds →
      rounds ≤ fuel →
      self.counter.val + rounds ≤ UScalar.max .U64 →
      let r := ZK60.Exec.idxLoop ZK60.Exec.blake3H bound.val fuel (toExecTr self)
        (n.val - out.length) (out.val.map UScalar.val)
      ∃ out' : alloc.vec.Vec Std.Usize,
        transcript.Transcript.challenge_indices_loop0 self n bound out = ok (out', ofExecTr r.2) ∧
        out'.val.map UScalar.val = r.1 := by
  intro rounds
  induction rounds with
  | zero =>
    intro self n bound out fuel _ hle hrounds _ _
    have hrem0 : n.val - out.length = 0 := by omega
    have hlen_eq : out.length = n.val := by omega
    have hnotlt : ¬ (alloc.vec.Vec.len out < n) := by
      change ¬ (out.length < n.val); omega
    have hrun : transcript.Transcript.challenge_indices_loop0 self n bound out = ok (out, self) := by
      unfold transcript.Transcript.challenge_indices_loop0; rw [loop]
      dsimp only [transcript.Transcript.challenge_indices_loop0.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    have hidx : ZK60.Exec.idxLoop ZK60.Exec.blake3H bound.val fuel (toExecTr self) 0 (out.val.map UScalar.val) =
        (out.val.map UScalar.val, toExecTr self) := by
      cases fuel <;> simp [ZK60.Exec.idxLoop]
    refine ⟨out, ?_, ?_⟩
    · simpa [hrem0, hidx] using hrun
    · simp [hrem0, hidx]
  | succ rounds ih =>
    intro self n bound out fuel hpow hle hrounds hfuel hctr
    have hrem_pos : 0 < n.val - out.length := by omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hlt : alloc.vec.Vec.len out < n := by change out.length < n.val; omega
      have hctr1 : self.counter.val < UScalar.max .U64 := by omega
      set sq := (toExecTr self).squeeze ZK60.Exec.blake3H
      have h0 : (0#usize).val = 0 := by scalar_tac
      rcases challenge_indices_inner_eq 4 n bound out sq.1 0#usize hpow (by omega) (by omega) hle with
        ⟨out1, hout1_ok, hout1_map⟩
      simp only [h0, List.drop_zero] at hout1_map
      set vals := (ZK60.Exec.chunks8 sq.1).map (fun ch => ZK60.Exec.leNat ch &&& (bound.val - 1))
      have hvals_len : vals.length = 4 := by simp [vals, ZK60.Exec.chunks8]
      have hout1_len : out1.length = out.length + min (n.val - out.length) 4 := by
        have h1 : (out1.val.map UScalar.val).length = out1.length := List.length_map _
        rw [← h1, hout1_map, List.length_append, List.length_map, List.length_take, hvals_len]
      have hctr_next : (ofExecTr sq.2).counter.val + rounds ≤ UScalar.max .U64 := by
        have hv : (ofExecTr sq.2).counter.val = self.counter.val + 1 := squeeze_counter_val self hctr1
        omega
      have hstep : transcript.Transcript.challenge_indices_loop0 self n bound out =
          transcript.Transcript.challenge_indices_loop0 (ofExecTr sq.2) n bound out1 := by
        conv_lhs =>
          unfold transcript.Transcript.challenge_indices_loop0; rw [loop]
          dsimp only [transcript.Transcript.challenge_indices_loop0.body]
        simp only [hlt, ↓reduceIte]
        rw [Transcript.squeeze_bytes_eq self hctr1, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hout1_ok, bind_ok, bind_ok]
        rfl
      by_cases hle4 : n.val - out.length ≤ 4
      · have hout1_eq_n : out1.length = n.val := by omega
        have hnotlt1 : ¬ (alloc.vec.Vec.len out1 < n) := by
          change ¬ (out1.length < n.val); omega
        have hrun1 : transcript.Transcript.challenge_indices_loop0 (ofExecTr sq.2) n bound out1 =
            ok (out1, ofExecTr sq.2) := by
          unfold transcript.Transcript.challenge_indices_loop0; rw [loop]
          dsimp only [transcript.Transcript.challenge_indices_loop0.body]
          simp only [hnotlt1, ↓reduceIte, bind_ok]
        have hidx_eq : ZK60.Exec.idxLoop ZK60.Exec.blake3H bound.val (fuel + 1) (toExecTr self)
            (n.val - out.length) (out.val.map UScalar.val) =
            (out.val.map UScalar.val ++ vals.take (n.val - out.length), sq.2) := by
          conv_lhs => unfold ZK60.Exec.idxLoop
          simp only [show n.val - out.length ≠ 0 by omega, ↓reduceIte, hle4]
          rfl
        refine ⟨out1, ?_, ?_⟩
        · rw [hstep, hrun1]; simp [hidx_eq]
        · simp [hidx_eq, hout1_map]
      · have hrem_next : n.val - out1.length = n.val - out.length - 4 := by omega
        have htake4 : vals.take (n.val - out.length) = vals :=
          List.take_of_length_le (by omega)
        rw [htake4] at hout1_map
        rcases ih (ofExecTr sq.2) n bound out1 fuel hpow (by omega) (by omega) (by omega) hctr_next with
          ⟨out', hout'_ok, hout'_map⟩
        have hidx_eq : ZK60.Exec.idxLoop ZK60.Exec.blake3H bound.val (fuel + 1) (toExecTr self)
            (n.val - out.length) (out.val.map UScalar.val) =
            ZK60.Exec.idxLoop ZK60.Exec.blake3H bound.val fuel (toExecTr (ofExecTr sq.2))
              (n.val - out1.length) (out1.val.map UScalar.val) := by
          conv_lhs => unfold ZK60.Exec.idxLoop
          simp only [show n.val - out.length ≠ 0 by omega, ↓reduceIte, hle4,
            toExecTr_ofExecTr, hrem_next, hout1_map]
          rfl
        refine ⟨out', ?_, ?_⟩
        · rw [hstep]; simpa [hidx_eq] using hout'_ok
        · simpa [hidx_eq] using hout'_map

theorem Transcript.challenge_indices_eq
    (self : transcript.Transcript) (n bound : Std.Usize)
    (hpow : ZK60.Exec.isPow2 bound.val = true)
    (hctr : self.counter.val + (n.val + 3) / 4 ≤ UScalar.max .U64) :
    ∃ (out : alloc.vec.Vec Std.Usize) (idxs : List ℕ) (tr' : ZK60.Exec.Tr),
      (toExecTr self).challengeIndices ZK60.Exec.blake3H n.val bound.val = some (idxs, tr') ∧
      transcript.Transcript.challenge_indices self n bound = ok (out, ofExecTr tr') ∧
      out.val.map UScalar.val = idxs := by
  unfold transcript.Transcript.challenge_indices core.num.Usize.is_power_of_two UScalar.is_power_of_two
  have hdec : decide bound.val.isPowerOfTwo = true := by
    rw [nat_isPowerOfTwo_eq_isPow2]; exact hpow
  simp only [hdec, massert, ↓reduceIte, bind_ok]
  rcases challenge_indices_outer_eq ((n.val + 3) / 4) self n bound
    (alloc.vec.Vec.with_capacity Std.Usize n) n.val hpow
    (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
    (by omega) hctr with ⟨out, hout_ok, hout_map⟩
  refine ⟨out, _, _, ?_, hout_ok, hout_map⟩
  simp [ZK60.Exec.Tr.challengeIndices, hpow, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

theorem Transcript.challenge_indices_not_pow2
    (self : transcript.Transcript) (n bound : Std.Usize)
    (hnpow : ZK60.Exec.isPow2 bound.val = false) :
    transcript.Transcript.challenge_indices self n bound = fail .assertionFailure ∧
    (toExecTr self).challengeIndices ZK60.Exec.blake3H n.val bound.val = none := by
  unfold transcript.Transcript.challenge_indices core.num.Usize.is_power_of_two UScalar.is_power_of_two
  have hdec : decide bound.val.isPowerOfTwo = false := by
    rw [nat_isPowerOfTwo_eq_isPow2]; exact hnpow
  simp [hdec, massert, ZK60.Exec.Tr.challengeIndices, hnpow]

/-! ### Getters and direct composition with `FSChallenge.lean` (`fp2Chal`, `toGF`) -/

theorem Transcript.state_eq (self : transcript.Transcript) :
    transcript.Transcript.impl.state self = ok (ofExecDig (toExecTr self).state) := by
  simp [transcript.Transcript.impl.state, toExecTr]

theorem Transcript.counter_eq (self : transcript.Transcript) :
    transcript.Transcript.impl.counter self = ok ⟨(toExecTr self).counter.toBitVec⟩ := by
  unfold transcript.Transcript.impl.counter
  simp only [toExecTr, UInt64.toBitVec_ofBitVec]

theorem Transcript.fs_key_eq (self : transcript.Transcript) :
    transcript.Transcript.fs_key self = ok ((toExecTr self).key.map ofExecDig) := by
  unfold transcript.Transcript.fs_key
  simp only [toExecTr, Option.map_map]
  cases self.key <;> simp

theorem Transcript.try_clone_state_eq (tr : transcript.Transcript) :
    transcript.Transcript.try_clone_state tr = ok (some tr) := rfl

/-- End-to-end link to `FSChallenge.lean`: extracted Rust `Transcript::challenge_fp2`
    yields the exact Mathlib `GF × GF` pair `ZK60.Sound.fp2Chal gP (2 ^ 128)` on the
    squeezed digest's two 128-bit halves. -/
theorem Transcript.challenge_fp2_eq_fp2Chal (self : transcript.Transcript)
    (hctr : self.counter.val < UScalar.max .U64) :
    let sq := (toExecTr self).squeeze ZK60.Exec.blake3H
    ∃ (ch : field.Fp2) (tr' : transcript.Transcript),
      transcript.Transcript.challenge_fp2 self = ok (ch, tr') ∧
      tr' = ofExecTr sq.2 ∧
      ((toExecFp ch.c0).toGF, (toExecFp ch.c1).toGF) =
        ZK60.Sound.fp2Chal gP (2 ^ 128)
          (⟨ZK60.Exec.leNat (sq.1.toList.take 16), ZK60.Exec.leNat_take16_lt sq.1⟩,
           ⟨ZK60.Exec.leNat (sq.1.toList.drop 16), ZK60.Exec.leNat_drop16_lt sq.1⟩) := by
  refine ⟨ofExecFp2 ((toExecTr self).challengeFp2 ZK60.Exec.blake3H).1,
    ofExecTr ((toExecTr self).squeeze ZK60.Exec.blake3H).2,
    Transcript.challenge_fp2_eq self hctr, rfl, ?_⟩
  simp only [ofExecFp2, toExecFp_ofExecFp, ZK60.Exec.Tr.challengeFp2]
  exact ZK60.Exec.challengeFp2Of_toGF _

/-! ### Concrete non-vacuity witness exercising `new` -> `absorb_u64` -> `challenge_fp2` -/

/-- Non-vacuity witness: calls the actual Aeneas-extracted Rust functions
    `Transcript.new`, `Transcript.absorb_u64`, and `Transcript.challenge_fp2`
    on concrete byte slices (`"d102"`, `"x"`, `42#u64`) and proves exact
    equality with `ZK60.Exec.Tr` under concrete `ZK60.Exec.blake3H` (zero opaque axioms). -/
theorem transcript_concrete_witness :
    let dom : Slice Std.U8 := Slice.from [100#u8, 49#u8, 48#u8, 50#u8] (by scalar_tac)
    let lbl : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)
    let execT0 := ZK60.Exec.Tr.new ZK60.Exec.blake3H (toExecBytes dom.val)
    let execT1 := execT0.absorbU64 ZK60.Exec.blake3H (toExecBytes lbl.val) 42
    let execR  := execT1.challengeFp2 ZK60.Exec.blake3H
    (do
      let t0 ← transcript.Transcript.new dom
      let t1 ← transcript.Transcript.absorb_u64 t0 lbl 42#u64
      transcript.Transcript.challenge_fp2 t1) =
    ok (ofExecFp2 execR.1, ofExecTr execR.2) := by
  intro dom lbl execT0 execT1 execR
  have h47 := usize_max_ge_47
  have hdom : dom.length = 4 := by simp [dom]
  have hlbl : lbl.length = 1 := by simp [lbl]
  have hmax : 32 + 8 + lbl.length + 8 + 8 ≤ UScalar.max .Usize := by
    have h32 := usize_numBits_ge_32
    simp only [UScalar.max]
    have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h32
    omega
  rw [Transcript.new_eq dom (by omega), bind_ok]
  rw [Transcript.absorb_u64_eq _ lbl 42#u64 hmax, bind_ok]
  have hv42 : UInt64.ofBitVec (42#u64).bv = 42 := by decide
  rw [toExecTr_ofExecTr, hv42]
  have hctr0 : (ofExecTr execT1).counter.val < UScalar.max .U64 := by
    have hc : execT1.counter = 0 := rfl
    have hv : (ofExecTr execT1).counter.val = 0 := by simp [ofExecTr, hc]; decide
    rw [hv, u64_max_eq]; norm_num
  rw [Transcript.challenge_fp2_eq (ofExecTr execT1) hctr0, toExecTr_ofExecTr]

end D102.TranscriptBridge
