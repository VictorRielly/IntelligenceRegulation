/-
D102(c) T5 Core Bridge (`BatBridgeT5Core.lean`):
Core `Fp`/`Fp2` arithmetic bridges, canonical `elemK` injectivity, `eqWeight_append`,
`add_eq_slice_eq_eqWeight`, `add_const_slice_eq`, and slice/array helpers on
`BatT5SpikeSplit.Funs` (extracted via Charon+Aeneas from Sol's T5 candidate `a6fb204c4`).
-/
import Aeneas
import BatT5SpikeSplit.Funs
import ZK60Formal.ExecField
import ZK60Formal.BatKernel

namespace D102.BatBridgeT5

open Aeneas Aeneas.Std Result
open bat_t5_spike
open ZK60.Circuit (GF)
open ZK60.Exec (P64 EPS)
open ZK60.Kernel.Bat (eqSliceContrib eqSliceContrib_eq_map eqWeight)

def toExecFp (a : field.Fp) : ZK60.Exec.Fp := ⟨UInt64.ofBitVec a.bv⟩
def ofExecFp (a : ZK60.Exec.Fp) : field.Fp := ⟨a.v.toBitVec⟩
def toExecFp2 (a : field.Fp2) : ZK60.Exec.Fp2 := ⟨toExecFp a.c0, toExecFp a.c1⟩
def ofExecFp2 (a : ZK60.Exec.Fp2) : field.Fp2 := ⟨ofExecFp a.c0, ofExecFp a.c1⟩

@[simp] theorem toExecFp_ofExecFp (a : ZK60.Exec.Fp) : toExecFp (ofExecFp a) = a := by
  cases a; rfl
@[simp] theorem toExecFp2_ofExecFp2 (a : ZK60.Exec.Fp2) : toExecFp2 (ofExecFp2 a) = a := by
  cases a; simp [toExecFp2, ofExecFp2]

theorem P_bv : field.P.bv = P64.toBitVec := by unfold field.P; decide
theorem P_val : field.P.val = P64.toNat := by unfold field.P; decide
theorem EPS_bv : field.EPSILON.bv = EPS.toBitVec := by unfold field.EPSILON; decide
theorem EPS_val : field.EPSILON.val = 2 ^ 32 - 1 := by unfold field.EPSILON; decide
theorem NONRESIDUE_eq : toExecFp field.NONRESIDUE = ZK60.Exec.seven := by
  unfold field.NONRESIDUE; decide
theorem FP2_ONE_eq : toExecFp2 field.Fp2.ONE = ZK60.Exec.Fp2.one := by
  unfold field.Fp2.ONE field.Fp.ONE field.Fp.ZERO; decide
theorem FP2_ZERO_eq : toExecFp2 field.Fp2.ZERO = ZK60.Exec.Fp2.zero := by
  unfold field.Fp2.ZERO field.Fp.ZERO; decide
theorem uscalar_eq_of_bv {ty} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simpa using h
theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; norm_num
theorem u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]; norm_num
theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  simp only [UScalar.max, Usize.max, Usize.numBits]

theorem usize_numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_max_ge_4096 : 4096 ≤ UScalar.max .Usize := by
  simp only [UScalar.max]
  have h := usize_numBits_ge_32
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h
  omega

theorem uscalar_inBounds_of_le_max {ty} {n : Nat} (h : n ≤ UScalar.max ty) :
    UScalar.inBounds ty n := by
  simp only [UScalar.max] at h
  have hpos : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  change n < 2 ^ ty.numBits
  omega

theorem uscalar_add_ok {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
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

theorem uscalar_add_val_ok {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val := by
  refine ⟨⟨x.bv + y.bv⟩, uscalar_add_ok x y h, ?_⟩
  change (x.bv + y.bv).toNat = x.val + y.val
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max h)

theorem uscalar_sub_ok {ty} (x y : UScalar ty) (hle : y.val ≤ x.val) :
    x - y = ok ⟨x.bv - y.bv⟩ := by
  show UScalar.sub x y = _
  unfold UScalar.sub
  have hnotlt : ¬ x.val < y.val := Nat.not_lt.mpr hle
  simp only [hnotlt, ↓reduceIte]
  congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub_of_le hle]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt)

theorem uscalar_sub_val_ok {ty} (x y : UScalar ty) (hle : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  refine ⟨⟨x.bv - y.bv⟩, uscalar_sub_ok x y hle, ?_⟩
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le hle]; rfl

theorem uscalar_mul_ok {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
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

theorem uscalar_mul_val_ok {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x * y = ok z ∧ z.val = x.val * y.val := by
  refine ⟨⟨x.bv * y.bv⟩, uscalar_mul_ok x y h, ?_⟩
  change (x.bv * y.bv).toNat = x.val * y.val
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt (uscalar_inBounds_of_le_max h)

theorem uscalar_div_ok {ty} (x y : UScalar ty) (h : y.val ≠ 0) :
    x / y = ok ⟨BitVec.udiv x.bv y.bv⟩ := by
  show UScalar.div x y = _
  unfold UScalar.div
  have hne : (y.bv != 0) = true := by
    rw [bne_iff_ne]; intro hc; apply h; change y.bv.toNat = 0; rw [hc]; rfl
  simp only [hne, ↓reduceIte]

theorem uscalar_div_val_ok {ty} (x y : UScalar ty) (h : y.val ≠ 0) :
    ∃ z : UScalar ty, x / y = ok z ∧ z.val = x.val / y.val := by
  refine ⟨⟨BitVec.udiv x.bv y.bv⟩, uscalar_div_ok x y h, ?_⟩
  exact BitVec.toNat_udiv

theorem uscalar_shr_ok {ty tys} (x : UScalar ty) (s : IScalar tys)
    (hge : s.val ≥ 0) (hlt : s.val.toNat < ty.numBits) :
    x >>> s = ok ⟨x.bv.ushiftRight s.val.toNat⟩ := by
  show UScalar.shiftRight_IScalar x s = _
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight
  simp only [hge, ↓reduceIte, hlt]

theorem uscalar_shl_usize_val_ok (x s : Std.Usize) (hlt : s.val < UScalarTy.Usize.numBits) :
    ∃ z : Std.Usize, x <<< s = ok z ∧ z.val = (x.val * 2 ^ s.val) % 2 ^ UScalarTy.Usize.numBits := by
  show ∃ z, UScalar.shiftLeft x s = ok z ∧ _
  unfold UScalar.shiftLeft
  simp only [hlt, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

theorem TILE_WORDS_ok : ∃ z : Std.Usize, TILE_WORDS = ok z ∧ z.val = 4096 := by
  unfold TILE_WORDS
  show ∃ z, UScalar.shiftLeft_IScalar 1#usize 12#i32 = ok z ∧ _
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
  have hge : (12#i32).val ≥ 0 := by decide
  have h12 : (12#i32).val.toNat = 12 := by decide
  have hlt : (12#i32).val.toNat < UScalarTy.Usize.numBits := by have := usize_numBits_ge_32; omega
  simp only [hge, ↓reduceIte, hlt]
  refine ⟨_, rfl, ?_⟩
  change ((1#usize).bv <<< (12#i32).val.toNat).toNat = 4096
  rw [h12, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hpow : 4096 < 2 ^ UScalarTy.Usize.numBits := by
    have := usize_numBits_ge_32
    have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) this
    omega
  change (1 * 2 ^ 12) % 2 ^ UScalarTy.Usize.numBits = 4096
  exact Nat.mod_eq_of_lt (by omega)

theorem SUFFIX_LOG_val : SUFFIX_LOG.val = 8 := by unfold SUFFIX_LOG; scalar_tac
theorem MAX_GROUPS_val : MAX_GROUPS.val = 32 := by unfold MAX_GROUPS; scalar_tac
theorem UNGROUPED_val : UNGROUPED.val = 255 := by unfold UNGROUPED core.num.U8.MAX; decide

theorem MICROTILE_WORDS_ok : ∃ z : Std.Usize, MICROTILE_WORDS = ok z ∧ z.val = 256 := by
  unfold MICROTILE_WORDS
  have hlt : SUFFIX_LOG.val < UScalarTy.Usize.numBits := by
    rw [SUFFIX_LOG_val]; have := usize_numBits_ge_32; omega
  rcases uscalar_shl_usize_val_ok 1#usize SUFFIX_LOG hlt with ⟨z, hz_ok, hz_val⟩
  refine ⟨z, hz_ok, ?_⟩
  rw [hz_val, SUFFIX_LOG_val]
  have h1 : (1#usize).val = 1 := by scalar_tac
  rw [h1]
  have hpow : 256 < 2 ^ UScalarTy.Usize.numBits := by
    have := usize_numBits_ge_32
    have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) this
    omega
  exact Nat.mod_eq_of_lt (by omega)

theorem MICROTILES_PER_TILE_ok : ∃ z : Std.Usize, MICROTILES_PER_TILE = ok z ∧ z.val = 16 := by
  unfold MICROTILES_PER_TILE
  rcases TILE_WORDS_ok with ⟨tw, htw_ok, htw_val⟩
  rcases MICROTILE_WORDS_ok with ⟨mw, hmw_ok, hmw_val⟩
  rw [htw_ok, bind_ok, hmw_ok, bind_ok]
  rcases uscalar_div_val_ok tw mw (by omega) with ⟨z, hz_ok, hz_val⟩
  rw [htw_val, hmw_val] at hz_val
  exact ⟨z, hz_ok, by omega⟩

theorem usize_saturating_sub_val (x y : Std.Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  show (BitVec.ofNat _ (Max.max 0 (x.val - y.val))).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt)

theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b) = f x y := by rw [bind_ok]; rfl

theorem split_at_mut_ok {T : Type _} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    ∃ (left right : Slice T) (back : (Slice T × Slice T) → Slice T),
      core.slice.Slice.split_at_mut s n = ok ((left, right), back) ∧
      left.length = n.val ∧ right.length = s.length - n.val ∧
      left.val = s.val.take n.val ∧ right.val = s.val.drop n.val ∧
      (∀ s0' s1', s0'.length = n.val → s1'.length = s.length - n.val →
        (back (s0', s1')).val = s0'.val ++ s1'.val ∧ (back (s0', s1')).length = s.length) := by
  unfold core.slice.Slice.split_at_mut
  simp only [h, ↓reduceDIte]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Slice.length, List.splitAt_eq, List.length_take]; omega
  · simp [Slice.length, List.splitAt_eq, List.length_drop]
  · simp [List.splitAt_eq]
  · simp [List.splitAt_eq]
  · intro s0' s1' hs0' hs1'
    have h1 : s0'.length = (s.val.splitAt n.val).1.length := by
      have hn : n.val ≤ s.val.length := h
      simp [Slice.length, List.splitAt_eq, List.length_take] at hs0' ⊢; omega
    have h2 : s1'.length = (s.val.splitAt n.val).2.length := by
      simp [Slice.length, List.splitAt_eq, List.length_drop] at hs1' ⊢; omega
    have hcond : s0'.length = (s.val.splitAt n.val).1.length ∧ s1'.length = (s.val.splitAt n.val).2.length := ⟨h1, h2⟩
    dsimp only
    rw [dite_eq_left hcond]
    refine ⟨by simp, ?_⟩
    simp only [Slice.length] at h hs0' hs1' ⊢; simp [List.length_append]; omega

theorem slice_index_usize_ok {T : Type _} (s : Slice T) (i : Std.Usize) (h : i.val < s.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  unfold Slice.index_usize
  simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem array_index_usize_ok {T : Type _} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < a.val.length) :
    Array.index_usize a i = ok (a.val[i.val]'h) := by
  unfold Array.index_usize
  simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem array_index_mut_usize_ok {T : Type _} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (h : i.val < a.val.length) :
    ∃ back : T → Array T N,
      Array.index_mut_usize a i = ok (a.val[i.val]'h, back) ∧
      ∀ x : T, (back x).val = a.val.set i.val x := by
  unfold Array.index_mut_usize
  rw [array_index_usize_ok a i h, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  intro x; exact Array.set_val_eq a i x

theorem slice_index_range_ok {T : Type _} (s : Slice T) (a b : Std.Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ sub : Slice T,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s
        { start := a, «end» := b } = ok sub ∧
      sub.val = s.val.slice a.val b.val ∧
      sub.length = b.val - a.val := by
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hcond : a ≤ b ∧ b.val ≤ s.length := ⟨hab, hb⟩
  simp only [hcond, and_self, ↓reduceIte]
  refine ⟨_, rfl, Slice.from_val _ _, ?_⟩
  simp only [Slice.length] at hb ⊢
  simp [List.slice, List.length_take, List.length_drop]; omega

theorem slice_index_mut_range_ok {T : Type _} (s : Slice T) (a b : Std.Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ (sub : Slice T) (back : Slice T → Slice T),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s
        { start := a, «end» := b } = ok (sub, back) ∧
      sub.val = s.val.slice a.val b.val ∧
      sub.length = b.val - a.val ∧
      ∀ s' : Slice T, (back s').val = s.val.setSlice! a.val s'.val := by
  simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  have hcond : a ≤ b ∧ b.val ≤ s.length := ⟨hab, hb⟩
  simp only [hcond, and_self, ↓reduceIte]
  refine ⟨_, _, rfl, Slice.from_val _ _, ?_, fun _ => Slice.from_val _ _⟩
  simp only [Slice.length] at hb ⊢
  simp [List.slice, List.length_take, List.length_drop]; omega

theorem array_index_mut_range_ok {T : Type _} {N : Std.Usize} (arr : Array T N) (a b : Std.Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ N.val) :
    ∃ (sub : Slice T) (back : Slice T → Array T N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice T)) arr { start := a, «end» := b } = ok (sub, back) ∧
      sub.val = arr.val.slice a.val b.val ∧
      sub.length = b.val - a.val ∧
      ∀ s' : Slice T, s'.length = b.val - a.val → (back s').val = arr.val.setSlice! a.val s'.val := by
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
  dsimp only
  have hlen : arr.to_slice.length = N.val := by simp
  rcases slice_index_mut_range_ok arr.to_slice a b hab (by omega) with
    ⟨sub, back, hmut, hsub_val, hsub_len, hback⟩
  rw [hmut, bind_tc_ok]
  refine ⟨sub, fun o => Array.from_slice arr (back o), rfl, by simpa using hsub_val, hsub_len, ?_⟩
  intro s' _
  have hbl : (back s').val.length = N.val := by rw [hback]; simp [arr.property]
  rw [Array.from_slice_val arr (back s') hbl, hback, Array.val_to_slice]

/-! ### `Fp` / `Fp2` Arithmetic Bridges -/

theorem fp_new_eq (v : Std.U64) :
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

theorem fp_add_eq (a b : field.Fp) :
    field.Fp.add a b = ok (ofExecFp ((toExecFp a).add (toExecFp b))) := by
  unfold field.Fp.add ZK60.Exec.Fp.add; simp only [lift, bind_ok]
  rcases hp : core.num.U64.overflowing_add a b with ⟨r, c⟩
  simp only [uncurry_apply_pair]
  have hadd : r.bv = (toExecFp a).v.toBitVec + (toExecFp b).v.toBitVec := by
    have h1 : r = (core.num.U64.overflowing_add a b).1 := (congrArg Prod.fst hp).symm
    rw [h1]; rfl
  have hcarry : c = true ↔ (toExecFp a).v + (toExecFp b).v < (toExecFp a).v := by
    have ho := core.num.U64.overflowing_add_eq a b; rw [hp, u64_max_eq] at ho; dsimp only at ho
    have h1 : ((toExecFp a).v + (toExecFp b).v).toNat = (a.val + b.val) % 2 ^ 64 := UInt64.toNat_add _ _
    have ha : a.val < 2 ^ 64 := a.bv.isLt; have hb : b.val < 2 ^ 64 := b.bv.isLt
    have hta : (toExecFp a).v.toNat = a.val := rfl
    rw [UInt64.lt_iff_toNat_lt, h1, hta]
    split_ifs at ho with hgt
    · simp only [ho.2, true_iff]; omega
    · simp only [ho.2, Bool.false_eq_true, false_iff]; omega
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte, hcarry.mp hc, bind_ok]; rw [fp_new_eq]
    refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, core.num.U64.wrapping_add_bv_eq, hadd, EPS_bv]
  · have hcf := Bool.eq_false_iff.mpr hc
    have hnc : ¬ ((toExecFp a).v + (toExecFp b).v < (toExecFp a).v) := fun h => hc (hcarry.mpr h)
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, hnc, bind_ok]; rw [fp_new_eq]
    refine congrArg (fun u => ok (ofExecFp (ZK60.Exec.Fp.new u))) ?_
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_add, hadd]

theorem fp_sub_eq (a b : field.Fp) :
    field.Fp.sub a b = ok (ofExecFp ((toExecFp a).sub (toExecFp b))) := by
  unfold field.Fp.sub ZK60.Exec.Fp.sub; simp only [lift, bind_ok]
  rcases hp : core.num.U64.overflowing_sub a b with ⟨r, bor⟩
  simp only [uncurry_apply_pair]
  have hsub : r.bv = (toExecFp a).v.toBitVec - (toExecFp b).v.toBitVec := by
    have h1 : r = (core.num.U64.overflowing_sub a b).1 := (congrArg Prod.fst hp).symm
    rw [h1]; rfl
  have hbor : bor = true ↔ (toExecFp a).v < (toExecFp b).v := by
    have ho := core.num.U64.overflowing_sub_eq a b; rw [hp] at ho; dsimp only at ho
    rw [UInt64.lt_iff_toNat_lt]
    split_ifs at ho with hlt
    · simp only [ho.2, true_iff]; exact hlt
    · simp only [ho.2, Bool.false_eq_true, false_iff]; exact hlt
  by_cases hb : bor = true
  · simp only [hb, ↓reduceIte, hbor.mp hb]; congr 1
    apply uscalar_eq_of_bv
    change (core.num.U64.wrapping_sub r field.EPSILON).bv = ((toExecFp a).v - (toExecFp b).v - EPS).toBitVec
    simp only [core.num.U64.wrapping_sub_bv_eq, UInt64.toBitVec_sub, hsub, EPS_bv]
  · have hbf := Bool.eq_false_iff.mpr hb
    have hnb : ¬ ((toExecFp a).v < (toExecFp b).v) := fun h => hb (hbor.mpr h)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, hnb]; congr 1
    apply uscalar_eq_of_bv
    change r.bv = ((toExecFp a).v - (toExecFp b).v).toBitVec
    simp only [UInt64.toBitVec_sub, hsub]

theorem fp_mul_eq (a b : field.Fp) :
    field.Fp.mul a b = ok (ofExecFp ((toExecFp a).mul (toExecFp b))) := by
  unfold field.Fp.mul ZK60.Exec.Fp.mul field.reduce128 ZK60.Exec.Fp.reduce128
  simp only [lift, bind_ok]
  set i : Std.U128 := UScalar.cast .U128 a
  set i1 : Std.U128 := UScalar.cast .U128 b
  have hi : i.val = a.val := by
    change (a.bv.setWidth 128).toNat = a.bv.toNat; rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans a.bv.isLt (by norm_num))
  have hi1 : i1.val = b.val := by
    change (b.bv.setWidth 128).toNat = b.bv.toNat; rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by norm_num))
  have hnoovf : i.val * i1.val ≤ UScalar.max .U128 := by
    rw [hi, hi1, u128_max_eq]
    have ha := Nat.le_sub_one_of_lt a.bv.isLt; have hb := Nat.le_sub_one_of_lt b.bv.isLt
    calc a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul ha hb
      _ ≤ 2 ^ 128 - 1 := by norm_num
  rw [uscalar_mul_ok i i1 hnoovf, bind_ok]
  set x : Std.U128 := ⟨i.bv * i1.bv⟩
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
  have hprod : x.val = (toExecFp a).v.toNat * (toExecFp b).v.toNat := by
    change (i.bv * i1.bv).toNat = a.bv.toNat * b.bv.toNat
    rw [BitVec.toNat_mul]; change (i.val * i1.val) % 2 ^ 128 = a.val * b.val; rw [hi, hi1]
    exact Nat.mod_eq_of_lt (by
      calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.bv.isLt b.bv.isLt
        _ = 2 ^ 128 := by norm_num)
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
  rw [hres1_bind, bind_ok, fp_new_eq, ← hprod]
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

theorem fp2_add_eq (a b : field.Fp2) :
    field.Fp2.add a b = ok (ofExecFp2 ((toExecFp2 a).add (toExecFp2 b))) := by
  unfold field.Fp2.add ZK60.Exec.Fp2.add; simp [fp_add_eq, ofExecFp2, toExecFp2]

theorem fp2_sub_eq (a b : field.Fp2) :
    field.Fp2.sub a b = ok (ofExecFp2 ((toExecFp2 a).sub (toExecFp2 b))) := by
  unfold field.Fp2.sub ZK60.Exec.Fp2.sub; simp [fp_sub_eq, ofExecFp2, toExecFp2]

theorem fp2_mul_eq (a b : field.Fp2) :
    field.Fp2.mul a b = ok (ofExecFp2 ((toExecFp2 a).mul (toExecFp2 b))) := by
  unfold field.Fp2.mul ZK60.Exec.Fp2.mul
  simp [fp_mul_eq, fp_add_eq, NONRESIDUE_eq, ofExecFp2, toExecFp2]

theorem fp2_is_zero_eq (a : field.Fp2) :
    field.Fp2.is_zero a = ok (decide (a.c0 = 0#u64 ∧ a.c1 = 0#u64)) := by
  unfold field.Fp2.is_zero field.Fp.is_zero
  simp only [bind_ok]
  by_cases h0 : a.c0 = 0#u64
  · by_cases h1 : a.c1 = 0#u64 <;> simp [h0, h1]
  · simp [h0]

/-! ### Proved specs for the concrete stdlib definitions in `BatT5SpikeSplit.FunsExternal` -/

theorem splitFirst_spec (s : Slice field.Fp2) :
    match s.val with
    | [] => core.slice.Slice.split_first s = ok none
    | x :: xs => ∃ rest : Slice field.Fp2,
        rest.val = xs ∧ core.slice.Slice.split_first s = ok (some (x, rest)) := by
  unfold core.slice.Slice.split_first
  rcases s with ⟨n, l, hl⟩
  cases l with
  | nil => rfl
  | cons x xs => refine ⟨_, by simp, rfl⟩

theorem tupleEq_spec (a b c d e f : Std.Usize) :
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
      core.cmp.PartialEqUsize core.cmp.PartialEqUsize core.cmp.PartialEqUsize (a, b, c) (d, e, f)
      = ok (decide (a = d ∧ b = e ∧ c = f)) := by
  unfold TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  simp only [liftFun2, core.cmp.impls.PartialEqUsize.eq, bind_ok]
  by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f <;> simp [ha, hb, hc]

/-! ### Canonical `Fp2` injectivity & algebraic `eqWeight_append` -/

section CoreEquiv

variable {K : Type} [Field K] [Algebra GF K] (U : K)

def elemK (a : field.Fp2) : K := (toExecFp2 a).toK U
def canonList (xs : List field.Fp2) : Prop := ∀ x ∈ xs, (toExecFp2 x).Canon

theorem canon_zero : (toExecFp2 field.Fp2.ZERO).Canon := by
  rw [FP2_ZERO_eq]; exact ⟨by decide, by decide⟩

theorem canon_one : (toExecFp2 field.Fp2.ONE).Canon := by
  rw [FP2_ONE_eq]; exact ⟨by decide, by decide⟩

theorem canon_add {a b : field.Fp2} :
    (toExecFp2 (ofExecFp2 ((toExecFp2 a).add (toExecFp2 b)))).Canon := by
  rw [toExecFp2_ofExecFp2]
  exact ⟨ZK60.Exec.Fp.add_canon _ _, ZK60.Exec.Fp.add_canon _ _⟩

theorem canon_sub {a b : field.Fp2} (ha : (toExecFp2 a).Canon) (hb : (toExecFp2 b).Canon) :
    (toExecFp2 (ofExecFp2 ((toExecFp2 a).sub (toExecFp2 b)))).Canon := by
  rw [toExecFp2_ofExecFp2]
  exact ⟨ZK60.Exec.Fp.sub_canon _ _ ha.1 hb.1, ZK60.Exec.Fp.sub_canon _ _ ha.2 hb.2⟩

theorem canon_mul (a b : field.Fp2) :
    (toExecFp2 (ofExecFp2 ((toExecFp2 a).mul (toExecFp2 b)))).Canon := by
  rw [toExecFp2_ofExecFp2]; exact ZK60.Exec.Fp2.canon_mul _ _

theorem elemK_zero : elemK U field.Fp2.ZERO = 0 := by
  simp [elemK, FP2_ZERO_eq, ZK60.Exec.Fp2.toK, ZK60.Exec.Fp2.zero,
    ZK60.Exec.Fp.toGF, ZK60.Exec.Fp.zero, ZK60.Hiding.fp2]

theorem elemK_one : elemK U field.Fp2.ONE = 1 := by
  simp [elemK, FP2_ONE_eq, ZK60.Exec.Fp2.toK_one]

private theorem fp_toGF_inj {a b : field.Fp}
    (ha : (toExecFp a).Canon) (hb : (toExecFp b).Canon)
    (heq : (toExecFp a).toGF = (toExecFp b).toGF) : a = b := by
  have ha_lt : a.val < ZK60.Circuit.gP := by
    have : (toExecFp a).v.toNat < P64.toNat := ha
    change a.val < 0xFFFFFFFF00000001
    simpa [toExecFp, P64] using this
  have hb_lt : b.val < ZK60.Circuit.gP := by
    have : (toExecFp b).v.toNat < P64.toNat := hb
    change b.val < 0xFFFFFFFF00000001
    simpa [toExecFp, P64] using this
  have hval : (toExecFp a).toGF.val = (toExecFp b).toGF.val := congrArg ZMod.val heq
  simp only [ZK60.Exec.Fp.toGF, ZMod.val_natCast] at hval
  have hva : (toExecFp a).v.toNat % ZK60.Circuit.gP = a.val := Nat.mod_eq_of_lt ha_lt
  have hvb : (toExecFp b).v.toNat % ZK60.Circuit.gP = b.val := Nat.mod_eq_of_lt hb_lt
  rw [hva, hvb] at hval
  exact uscalar_eq_of_bv (BitVec.eq_of_toNat_eq hval)

/-- **Canonical `Fp2` injectivity:** For any extension field `K` with `U² = 7`,
`elemK U` is injective on canonical `field.Fp2` elements — lifting algebraic field
equality in `K` directly to bit-for-bit Rust `Fp2` equality! -/
theorem elemK_inj (hU : U ^ 2 = algebraMap GF K 7) {a b : field.Fp2}
    (ha : (toExecFp2 a).Canon) (hb : (toExecFp2 b).Canon)
    (heq : elemK U a = elemK U b) : a = b := by
  simp only [elemK, ZK60.Exec.Fp2.toK, ZK60.Hiding.fp2, toExecFp2] at heq
  set a0 : GF := (toExecFp a.c0).toGF
  set a1 : GF := (toExecFp a.c1).toGF
  set b0 : GF := (toExecFp b.c0).toGF
  set b1 : GF := (toExecFp b.c1).toGF
  have h1 : a1 = b1 := by
    by_contra hne
    have hdiff : a1 - b1 ≠ 0 := sub_ne_zero.mpr hne
    have hlin : algebraMap GF K (a1 - b1) * U = algebraMap GF K (b0 - a0) := by
      rw [map_sub, map_sub]
      linear_combination heq
    have hneK : algebraMap GF K (a1 - b1) ≠ 0 := by
      intro hz; exact hdiff ((RingHom.injective (algebraMap GF K)) (by simpa using hz))
    set c : GF := (b0 - a0) * (a1 - b1)⁻¹
    have hUc : U = algebraMap GF K c := by
      apply mul_left_cancel₀ hneK
      rw [hlin, ← map_mul]
      congr 1
      simp only [c]; field_simp [hdiff]
    have h7 : algebraMap GF K (7 : GF) = algebraMap GF K (c * c) := by
      rw [← hU, hUc, sq, ← map_mul]
    have h7gf : (7 : GF) = c * c := (RingHom.injective (algebraMap GF K)) h7
    exact ZK60.Exec.seven_not_square c h7gf.symm
  have h0 : a0 = b0 := by
    rw [h1] at heq
    have h0K : algebraMap GF K a0 = algebraMap GF K b0 := by linear_combination heq
    exact (RingHom.injective (algebraMap GF K)) h0K
  rcases a with ⟨ac0, ac1⟩
  rcases b with ⟨bc0, bc1⟩
  congr 1
  · exact fp_toGF_inj ha.1 hb.1 h0
  · exact fp_toGF_inj ha.2 hb.2 h1

theorem elemK_eq_zero_iff (hU : U ^ 2 = algebraMap GF K 7) {a : field.Fp2}
    (ha : (toExecFp2 a).Canon) :
    elemK U a = 0 ↔ a.c0 = 0#u64 ∧ a.c1 = 0#u64 := by
  constructor
  · intro hz
    have h := elemK_inj U hU ha canon_zero (hz.trans (elemK_zero U).symm)
    cases a; simp [field.Fp2.ZERO, field.Fp.ZERO] at h; exact h
  · rintro ⟨h0, h1⟩
    have ha0 : a = field.Fp2.ZERO := by
      cases a; simp only [field.Fp2.ZERO, field.Fp.ZERO]; congr 1
    rw [ha0]; exact elemK_zero U

/-- **Layer 1 algebraic key:** MSB-first `eqWeight` factors cleanly across
`prefix ++ suffix` for every `q < 2 ^ hi.length` and `r < 2 ^ lo.length`. -/
theorem eqWeight_append {R : Type*} [Ring R] :
    ∀ (hi lo : List R) (q r : ℕ),
      q < 2 ^ hi.length → r < 2 ^ lo.length →
      eqWeight (hi ++ lo) (q * 2 ^ lo.length + r) = eqWeight hi q * eqWeight lo r := by
  intro hi
  induction hi with
  | nil =>
    intro lo q r hq hr
    simp only [List.length_nil, pow_zero] at hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp [eqWeight]
  | cons x rest ih =>
    intro lo q r hq hr
    simp only [List.cons_append, eqWeight, List.length_append, pow_add]
    set N := 2 ^ rest.length
    set M := 2 ^ lo.length
    have hN : 0 < N := Nat.two_pow_pos _
    have hM : 0 < M := Nat.two_pow_pos _
    have hdiv : (q * M + r) / (N * M) = q / N := by
      rw [Nat.mul_comm N M, ← Nat.div_div_eq_div_mul, Nat.mul_comm q M, Nat.mul_add_div hM,
        Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : (q * M + r) % (N * M) = (q % N) * M + r := by
      have hdm := Nat.div_add_mod (q * M + r) (N * M)
      have hdmq := Nat.div_add_mod q N
      rw [hdiv] at hdm
      have hmul : N * M * (q / N) = (N * (q / N)) * M := by ring
      have hqM : q * M = (N * (q / N)) * M + (q % N) * M := by
        calc q * M = (N * (q / N) + q % N) * M := by rw [hdmq]
          _ = (N * (q / N)) * M + (q % N) * M := Nat.add_mul _ _ _
      omega
    rw [hdiv, hmod, ih lo (q % N) r (Nat.mod_lt q hN) hr, mul_assoc]

private theorem zipWith_append {α β γ : Type*} (f : α → β → γ)
    {l₁ l₂ : List α} {r₁ r₂ : List β} (h : l₁.length = r₁.length) :
    List.zipWith f (l₁ ++ l₂) (r₁ ++ r₂) = List.zipWith f l₁ r₁ ++ List.zipWith f l₂ r₂ := by
  induction l₁ generalizing r₁ with
  | nil => cases r₁ with | nil => simp | cons _ _ => simp at h
  | cons a xs ih =>
    cases r₁ with
    | nil => simp at h
    | cons b bs => simp [ih (Nat.succ.inj h)]

private theorem usize_div_two_ok (span : Std.Usize) (k : ℕ) (hspan : span.val = 2 ^ (k + 1)) :
    span / 2#usize = ok (Usize.ofNatCore (2 ^ k) (by
      have : 2 ^ k ≤ span.val := by rw [hspan, pow_succ]; omega
      have := span.hBounds; omega)) := by
  have h2 : (2#usize).val = 2 := by scalar_tac
  rw [uscalar_div_ok span 2#usize (by omega)]
  congr 1; apply uscalar_eq_of_bv; apply BitVec.eq_of_toNat_eq
  have hdiv : (BitVec.udiv span.bv (2#usize).bv).toNat = span.val / (2#usize).val :=
    BitVec.toNat_udiv
  change (BitVec.udiv span.bv (2#usize).bv).toNat = 2 ^ k
  rw [hdiv, h2, hspan, pow_succ]; omega

/-- Unconditional equivalence of `bat_t5_spike.add_eq_slice` (verbatim Sol `a6fb204c4`)
to `BatKernel.lean::eqSliceContrib`. -/
theorem add_eq_slice_eq_spec
    (hU : U ^ 2 = algebraMap GF K 7) :
    ∀ (k : ℕ) (point dst : Slice field.Fp2) (skip span : Std.Usize) (scale : field.Fp2),
      point.length = k →
      span.val = 2 ^ k →
      1 ≤ dst.length →
      skip.val + dst.length ≤ span.val →
      canonList point.val →
      canonList dst.val →
      (toExecFp2 scale).Canon →
      ∃ out : Slice field.Fp2,
        add_eq_slice dst skip span point scale = ok out ∧
        out.length = dst.length ∧
        canonList out.val ∧
        out.val.map (elemK U) =
          List.zipWith (· + ·) (dst.val.map (elemK U))
            (eqSliceContrib (point.val.map (elemK U)) skip.val dst.length (elemK U scale)) := by
  intro k
  induction k with
  | zero =>
    intro point dst skip span scale hplen hspan hdst hbound _ hcdst hcscale
    rw [add_eq_slice]
    have hp_nil : point.val = [] := List.eq_nil_of_length_eq_zero hplen
    have hsf0 := splitFirst_spec point; rw [hp_nil] at hsf0; rw [hsf0, bind_ok]
    dsimp only
    have hsp1 : span.val = 1 := by simpa using hspan
    have hdl1 : dst.length = 1 := by omega
    have hsk0 : skip.val = 0 := by omega
    have hspan_eq : span = 1#usize := uscalar_eq_of_bv (BitVec.eq_of_toNat_eq (by
      have h1 : (1#usize).val = 1 := by scalar_tac
      exact hsp1.trans h1.symm))
    have hskip_eq : skip = 0#usize := uscalar_eq_of_bv (BitVec.eq_of_toNat_eq (by
      have h0 : (0#usize).val = 0 := by scalar_tac
      exact hsk0.trans h0.symm))
    have hlen_eq : Slice.len dst = 1#usize := uscalar_eq_of_bv (BitVec.eq_of_toNat_eq (by
      have h1 : (1#usize).val = 1 := by scalar_tac
      have hd : (Slice.len dst).val = dst.length := by simp
      exact hd.trans (hdl1.trans h1.symm)))
    rw [tupleEq_spec, bind_ok]
    simp only [hspan_eq, hskip_eq, hlen_eq, and_self, decide_true, massert, ↓reduceIte, bind_ok]
    rcases List.length_eq_one_iff.mp hdl1 with ⟨d0, hd0⟩
    have hidx : Slice.index_usize dst 0#usize = ok d0 := by
      unfold Slice.index_usize; simp [Slice.getElem?_Usize_eq, hd0]
    rw [hidx, bind_ok, fp2_add_eq, bind_ok]
    set v' := ofExecFp2 ((toExecFp2 d0).add (toExecFp2 scale))
    have hupd : ∃ out : Slice field.Fp2, Slice.update dst 0#usize v' = ok out ∧ out.val = [v'] := by
      unfold Slice.update; simp [hd0]
    rcases hupd with ⟨out, hout, hout_val⟩
    refine ⟨out, hout, by simp [Slice.length, hout_val, hdl1], ?_, ?_⟩
    · intro y hy; rw [hout_val, List.mem_singleton] at hy; subst hy; exact canon_add
    · have hcd0 : (toExecFp2 d0).Canon := hcdst d0 (by simp [hd0])
      simp [hout_val, hd0, hp_nil, eqSliceContrib, elemK, v', ZK60.Exec.Fp2.toK_add U _ _ hcd0 hcscale]
  | succ k ih =>
    intro point dst skip span scale hplen hspan hdst hbound hcpt hcdst hcscale
    rw [add_eq_slice]
    cases hp_eq : point.val with
    | nil => simp [Slice.length, hp_eq] at hplen
    | cons x xs =>
      have hsf1 := splitFirst_spec point; rw [hp_eq] at hsf1
      rcases hsf1 with ⟨rest, hrest_val, hsf_ok⟩
      rw [hsf_ok, bind_ok]
      dsimp only
      simp only [uncurry_apply_pair]
      have hrest_len : rest.length = k := by
        have : (x :: xs).length = k + 1 := by simpa [Slice.length, hp_eq] using hplen
        simp [Slice.length, hrest_val] at *; omega
      set mid : Std.Usize := Usize.ofNatCore (2 ^ k) (by
        have : 2 ^ k ≤ span.val := by rw [hspan, pow_succ]; omega
        have := span.hBounds; omega)
      have hmid_val : mid.val = 2 ^ k := by simp [mid]
      rw [usize_div_two_ok span k hspan, bind_ok]
      simp only [lift, bind_ok]
      set splitNat : ℕ := min (2 ^ k - skip.val) dst.length
      set split : Std.Usize := core.cmp.impls.OrdUsize.min
        (core.num.Usize.saturating_sub mid skip) (Slice.len dst)
      have hsplit_val : split.val = splitNat := by
        simp [split, splitNat, usize_saturating_sub_val, hmid_val]
      have hsplit_le : split.val ≤ dst.length := by rw [hsplit_val]; exact Nat.min_le_right _ _
      rcases split_at_mut_ok dst split hsplit_le with
        ⟨left, right, back, hsam_ok, hllen, hrlen, hlval, hrval, hback⟩
      rw [hsam_ok, bind_ok]
      simp only [uncurry_apply_pair]
      have hcx : (toExecFp2 x).Canon := hcpt x (by simp [hp_eq])
      have hcrest : canonList rest.val := fun y hy => hcpt y (by simp [hp_eq, ← hrest_val, hy])
      have hcleft : canonList left.val := fun y hy => hcdst y (List.mem_of_mem_take (hlval ▸ hy))
      have hcright : canonList right.val := fun y hy => hcdst y (List.mem_of_mem_drop (hrval ▸ hy))
      have hdst_split : dst.val = left.val ++ right.val := by rw [hlval, hrval, List.take_append_drop]
      simp only [core.slice.Slice.is_empty, bind_ok]
      by_cases hre0 : right.length = 0
      · have hsl : splitNat = dst.length := by omega
        have hle_pos : left.length ≠ 0 := by omega
        simp only [hre0, decide_true, ↓reduceIte, hle_pos, decide_false, Bool.false_eq_true]
        rw [fp2_sub_eq, bind_ok, fp2_mul_eq, bind_ok]
        set f1 := ofExecFp2 ((toExecFp2 scale).mul (toExecFp2 (ofExecFp2 ((toExecFp2 field.Fp2.ONE).sub (toExecFp2 x)))))
        have hcf1 : (toExecFp2 f1).Canon := canon_mul _ _
        have hf1K : elemK U f1 = elemK U scale * (1 - elemK U x) := by
          simp only [elemK, f1, toExecFp2_ofExecFp2]
          rw [ZK60.Exec.Fp2.toK_mul U hU, ZK60.Exec.Fp2.toK_sub U _ _ canon_one hcx,
            FP2_ONE_eq, ZK60.Exec.Fp2.toK_one]
        have hlb : skip.val + left.length ≤ mid.val := by rw [hmid_val, hllen, hsplit_val]; simp only [splitNat]; omega
        rcases ih rest left skip mid f1 hrest_len hmid_val (by omega) hlb hcrest hcleft hcf1 with
          ⟨left1, hl1_ok, hl1_len, hl1_c, hl1_map⟩
        rw [hl1_ok, bind_ok]
        have ⟨hbv, hbl⟩ := hback left1 right (by omega) (by omega)
        refine ⟨back (left1, right), rfl, hbl, ?_, ?_⟩
        · intro y hy; rw [hbv, List.mem_append] at hy
          rcases hy with hy | hy; exact hl1_c y hy; exact hcright y hy
        · have hrnil : right.val = [] := List.eq_nil_of_length_eq_zero hre0
          have hdlne : dst.length ≠ 0 := by omega
          rw [hbv, hrnil, List.append_nil, hl1_map, hllen, hsplit_val, hf1K, List.map_cons]
          dsimp only [eqSliceContrib]
          have hxs_len : (List.map (elemK U) xs).length = k := by
            rw [List.length_map, ← hrest_val]; exact hrest_len
          rw [hxs_len, ← hrest_val]
          simp only [splitNat, hsl, hdlne, ↓reduceIte, List.append_nil]
          rw [hdst_split, hrnil, List.append_nil]
      · have hsl : splitNat ≠ dst.length := by omega
        simp only [hre0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [fp2_mul_eq, bind_ok]
        set fr := ofExecFp2 ((toExecFp2 scale).mul (toExecFp2 x))
        have hcfr : (toExecFp2 fr).Canon := canon_mul _ _
        have hfrK : elemK U fr = elemK U scale * elemK U x := by
          simp only [elemK, fr, toExecFp2_ofExecFp2]; exact ZK60.Exec.Fp2.toK_mul U hU _ _
        have hleft_step :
            ∃ left1 : Slice field.Fp2,
              (if decide (left.length = 0) = true then ok left else do
                let f ← field.Fp2.sub scale fr
                add_eq_slice left skip mid rest f) = ok left1 ∧
              left1.length = splitNat ∧
              canonList left1.val ∧
              left1.val.map (elemK U) =
                List.zipWith (· + ·) (left.val.map (elemK U))
                  (if splitNat = 0 then [] else
                    eqSliceContrib (rest.val.map (elemK U)) skip.val splitNat (elemK U scale * (1 - elemK U x))) := by
          by_cases hle0 : left.length = 0
          · have hs0 : splitNat = 0 := by omega
            simp only [hle0, decide_true, ↓reduceIte, hs0]
            refine ⟨left, rfl, by omega, hcleft, ?_⟩
            have : left.val = [] := List.eq_nil_of_length_eq_zero hle0; simp [this]
          · have hs0 : splitNat ≠ 0 := by omega
            simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte, hs0]
            rw [fp2_sub_eq, bind_ok]
            set fl := ofExecFp2 ((toExecFp2 scale).sub (toExecFp2 fr))
            have hcfl : (toExecFp2 fl).Canon := canon_sub hcscale hcfr
            have hflK : elemK U fl = elemK U scale * (1 - elemK U x) := by
              have hsubK : elemK U fl = elemK U scale - elemK U fr := by
                simp only [elemK, fl, toExecFp2_ofExecFp2]
                exact ZK60.Exec.Fp2.toK_sub U _ _ hcscale hcfr
              rw [hsubK, hfrK]; ring
            have hlb : skip.val + left.length ≤ mid.val := by rw [hmid_val, hllen, hsplit_val]; simp only [splitNat]; omega
            rcases ih rest left skip mid fl hrest_len hmid_val (by omega) hlb hcrest hcleft hcfl with
              ⟨left1, hl1_ok, hl1_len, hl1_c, hl1_map⟩
            refine ⟨left1, hl1_ok, by omega, hl1_c, ?_⟩
            rw [hl1_map, hllen, hsplit_val, hflK]
        rcases hleft_step with ⟨left1, hl1_ok, hl1_len, hl1_c, hl1_map⟩
        rw [hl1_ok, bind_ok]
        have hadd_le : skip.val + split.val ≤ UScalar.max .Usize := by
          have hsp : span.val < 2 ^ UScalarTy.Usize.numBits := span.hBounds
          have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
          omega
        rcases uscalar_add_val_ok skip split hadd_le with ⟨i2, hi2_ok, hi2_val⟩
        rw [hsplit_val] at hi2_val
        have hsub_ge : mid.val ≤ i2.val := by rw [hi2_val, hmid_val]; simp only [splitNat] at *; omega
        rcases uscalar_sub_val_ok i2 mid hsub_ge with ⟨i3, hi3_ok, hi3_val⟩
        rw [hi2_val, hmid_val] at hi3_val
        rw [hi2_ok, bind_ok, hi3_ok, bind_ok]
        have hrb : i3.val + right.length ≤ mid.val := by
          rw [hi3_val, hrlen, hsplit_val, hmid_val]
          have hsp2 : span.val = 2 * 2 ^ k := by rw [hspan, pow_succ, Nat.mul_comm]
          simp only [splitNat] at *; omega
        rcases ih rest right i3 mid fr hrest_len hmid_val (by omega) hrb hcrest hcright hcfr with
          ⟨right1, hr1_ok, hr1_len, hr1_c, hr1_map⟩
        rw [hr1_ok, bind_ok]
        have ⟨hbv, hbl⟩ := hback left1 right1 (by omega) (by omega)
        refine ⟨back (left1, right1), rfl, hbl, ?_, ?_⟩
        · intro y hy; rw [hbv, List.mem_append] at hy
          rcases hy with hy | hy; exact hl1_c y hy; exact hr1_c y hy
        · rw [hbv, List.map_append, hl1_map, hr1_map, hi3_val, hrlen, hsplit_val, hfrK, List.map_cons]
          dsimp only [eqSliceContrib]
          have hxs_len : (List.map (elemK U) xs).length = k := by
            rw [List.length_map, ← hrest_val]; exact hrest_len
          rw [hxs_len, ← hrest_val]
          have hle_eq : (List.map (elemK U) left.val).length =
              (if splitNat = 0 then [] else eqSliceContrib (List.map (elemK U) rest.val) skip.val splitNat (elemK U scale * (1 - elemK U x))).length := by
            rw [List.length_map]
            by_cases hs0 : splitNat = 0
            · simp [hs0, hllen, hsplit_val]
            · simp only [hs0, ↓reduceIte]
              rw [ZK60.Kernel.Bat.eqSliceContrib_length _ _ _ _ (by rw [List.length_map]; change skip.val + splitNat ≤ 2 ^ rest.length; rw [hrest_len]; simp only [splitNat]; omega)]
              change left.length = splitNat; rw [hllen, hsplit_val]
          simp only [splitNat, hsl, ↓reduceIte]
          rw [hdst_split, List.map_append, zipWith_append _ hle_eq]

theorem add_eq_slice_eq_eqWeight
    (hU : U ^ 2 = algebraMap GF K 7)
    (point dst : Slice field.Fp2) (skip span : Std.Usize) (scale : field.Fp2)
    (hspan : span.val = 2 ^ point.length) (hdst : 1 ≤ dst.length)
    (hbound : skip.val + dst.length ≤ span.val)
    (hcpt : canonList point.val) (hcdst : canonList dst.val) (hcscale : (toExecFp2 scale).Canon) :
    ∃ out : Slice field.Fp2,
      add_eq_slice dst skip span point scale = ok out ∧
      ∃ (hlen : out.length = dst.length),
      canonList out.val ∧
      ∀ (j : ℕ) (hj : j < dst.length),
        elemK U (out.val[j]'(by change j < out.length; omega)) =
          elemK U (dst.val[j]'hj) + elemK U scale * eqWeight (point.val.map (elemK U)) (skip.val + j) := by
  rcases add_eq_slice_eq_spec U hU point.length point dst skip span scale rfl
      hspan hdst hbound hcpt hcdst hcscale with ⟨out, hok, hlen, hc, hmap⟩
  refine ⟨out, hok, hlen, hc, ?_⟩
  rw [eqSliceContrib_eq_map _ skip.val dst.length (elemK U scale) (by simp [← hspan, hbound])] at hmap
  intro j hj
  have hget := congrArg (fun l => l[j]?) hmap
  have hj1 : j < (out.val.map (elemK U)).length := by simp [hlen, hj]
  have hj2 : j < (List.zipWith (· + ·) (dst.val.map (elemK U))
      ((List.range dst.length).map (fun k => elemK U scale * eqWeight (point.val.map (elemK U)) (skip.val + k)))).length := by
    simp [hj]
  rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.some.injEq] at hget
  simpa using hget

/-! ### Constant-term loop `add_const_slice` -/

private theorem add_const_slice_loop_eq :
    ∀ (rem : ℕ) (dst : Slice field.Fp2) (amount : field.Fp2) (j : Std.Usize),
      j.val ≤ dst.length →
      dst.length - j.val = rem →
      canonList dst.val →
      (toExecFp2 amount).Canon →
      ∃ out : Slice field.Fp2,
        add_const_slice_loop dst amount j = ok out ∧
        ∃ (hlen : out.length = dst.length),
        canonList out.val ∧
        ∀ (k : ℕ) (hk : k < dst.length),
          elemK U (out.val[k]'(by change k < out.length; omega)) =
            elemK U (dst.val[k]'hk) + (if j.val ≤ k then elemK U amount else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro dst amount j hj hrem hcdst hcamt
    have hnotlt : ¬ (j < Slice.len dst) := by change ¬ (j.val < dst.length); omega
    have hrun : add_const_slice_loop dst amount j = ok dst := by
      unfold add_const_slice_loop; rw [loop]; dsimp only [add_const_slice_loop.body]
      simp only [hnotlt, ↓reduceIte, bind_ok]
    refine ⟨dst, hrun, rfl, hcdst, fun k hk => ?_⟩
    have hnk : ¬ (j.val ≤ k) := by omega
    simp [hnk]
  | succ rem ih =>
    intro dst amount j hj hrem hcdst hcamt
    have hlt : j < Slice.len dst := by change j.val < dst.length; omega
    have hjlt : j.val < dst.length := by omega
    set f0 := dst.val[j.val]'hjlt
    set f1 := ofExecFp2 ((toExecFp2 f0).add (toExecFp2 amount))
    have hupd : ∃ s : Slice field.Fp2, Slice.update dst j f1 = ok s ∧ s.val = dst.val.set j.val f1 := by
      unfold Slice.update
      simp [hjlt]
    rcases hupd with ⟨s, hs_ok, hs_val⟩
    have hslen : s.length = dst.length := by simp [Slice.length, hs_val]
    have hcs : canonList s.val := by
      intro y hy
      rw [hs_val] at hy
      rcases List.mem_iff_getElem.mp hy with ⟨m, hm, rfl⟩
      by_cases hmj : m = j.val
      · subst hmj; simp only [List.getElem_set_self]; exact canon_add
      · simp only [List.getElem_set_ne (Ne.symm hmj)]; exact hcdst _ (List.getElem_mem _)
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hadd_le : j.val + (1#usize).val ≤ UScalar.max .Usize := by
      have hd : dst.length ≤ UScalar.max .Usize := by rw [usize_max_eq]; exact dst.property
      omega
    rcases uscalar_add_val_ok j 1#usize hadd_le with ⟨j1, hj1_ok, hj1_val⟩
    rw [h1] at hj1_val
    rcases ih s amount j1 (by omega) (by omega) hcs hcamt with ⟨out, hout_ok, hout_len, hcout, hkeq⟩
    have hrun : add_const_slice_loop dst amount j = ok out := by
      unfold add_const_slice_loop; rw [loop]; dsimp only [add_const_slice_loop.body]
      simp only [hlt, ↓reduceIte]
      rw [slice_index_usize_ok dst j hjlt, bind_ok, fp2_add_eq, bind_ok, hs_ok, bind_ok,
        hj1_ok, bind_ok, bind_ok]
      dsimp only
      exact hout_ok
    refine ⟨out, hrun, by omega, hcout, fun k hk => ?_⟩
    have hks := hkeq k (by omega)
    rw [hks, hj1_val]
    have hcf0 : (toExecFp2 f0).Canon := hcdst f0 (List.getElem_mem hjlt)
    by_cases hkj : k = j.val
    · subst hkj
      have hsj : s.val[j.val]'(by change j.val < s.length; omega) = f1 := by simp [hs_val]
      rw [hsj]
      have hnk : ¬ (j.val + 1 ≤ j.val) := by omega
      simp only [hnk, ↓reduceIte, le_refl, add_zero]
      simp only [elemK, f1, toExecFp2_ofExecFp2]
      exact ZK60.Exec.Fp2.toK_add U _ _ hcf0 hcamt
    · have hsne : s.val[k]'(by change k < s.length; omega) = dst.val[k]'hk := by
        simp [hs_val, List.getElem_set_ne (Ne.symm hkj)]
      rw [hsne]
      by_cases hle : j.val ≤ k
      · have hle1 : j.val + 1 ≤ k := by omega
        simp [hle, hle1]
      · have hle1 : ¬ (j.val + 1 ≤ k) := by omega
        simp [hle, hle1]

theorem add_const_slice_eq (dst : Slice field.Fp2) (amount : field.Fp2)
    (hcdst : canonList dst.val) (hcamt : (toExecFp2 amount).Canon) :
    ∃ out : Slice field.Fp2,
      add_const_slice dst amount = ok out ∧
      ∃ (hlen : out.length = dst.length),
      canonList out.val ∧
      ∀ (k : ℕ) (hk : k < dst.length),
        elemK U (out.val[k]'(by change k < out.length; omega)) = elemK U (dst.val[k]'hk) + elemK U amount := by
  have h0 : (0#usize).val = 0 := by scalar_tac
  rcases add_const_slice_loop_eq U dst.length dst amount 0#usize (by omega) (by omega) hcdst hcamt with
    ⟨out, hok, hlen, hc, hkeq⟩
  refine ⟨out, hok, hlen, hc, fun k hk => ?_⟩
  have := hkeq k hk
  simp [h0] at this
  exact this

end CoreEquiv

end D102.BatBridgeT5
