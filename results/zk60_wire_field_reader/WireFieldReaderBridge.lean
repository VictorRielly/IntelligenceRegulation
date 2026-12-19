import WireFieldReader.Funs
import ZK60Formal.ExecField

namespace WireFieldReader

open Aeneas Aeneas.Std Result wire_field_reader

private theorem convert_truncated :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "private block wire: truncated frame") =
        ok "private block wire: truncated frame" := by
  have decoded : String.fromUTF8? (wireStrBytes (toStr "private block wire: truncated frame")) =
      some "private block wire: truncated frame" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, decoded]

private theorem convert_noncanonical :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "private block wire: noncanonical field word") =
        ok "private block wire: noncanonical field word" := by
  have decoded : String.fromUTF8? (wireStrBytes (toStr "private block wire: noncanonical field word")) =
      some "private block wire: noncanonical field word" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, decoded]

private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem take8_success (bytes : Slice Std.U8) (pos : Std.Usize)
    (present : pos.val + 8 ≤ bytes.length) :
    ∃ (a : Array Std.U8 8#usize) (next : Std.Usize),
      Reader.take 8#usize ⟨bytes, pos⟩ = ok (.Ok a, ⟨bytes, next⟩) ∧
      a.val = (bytes.val.drop pos.val).take 8 ∧ next.val = pos.val + 8 := by
  have addSpec := Usize.checked_add_bv_spec pos 8#usize
  cases hAdd : Usize.checked_add pos 8#usize with
  | none =>
    rw [hAdd] at addSpec
    have bound : bytes.length ≤ Usize.max := bytes.length_ineq
    change Usize.max < pos.val + 8 at addSpec
    omega
  | some next =>
    rw [hAdd] at addSpec
    have hNext : next.val = pos.val + 8 := addSpec.2.1
    have hPos : pos ≤ next := by rw [UScalar.le_equiv, hNext]; omega
    have hEnd : next.val ≤ bytes.length := by omega
    obtain ⟨chunk, hChunk, hContents, hLength⟩ := spec_success
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨pos, next⟩ bytes hPos hEnd)
    have len8 : chunk.length = 8 := by
      change chunk.length = next.val - pos.val at hLength
      omega
    obtain ⟨arr, hArr, hArrVal, _⟩ :
        ∃ arr : Array Std.U8 8#usize, core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 chunk =
          ok (.Ok arr) ∧ arr.val = chunk.val ∧ arr.length = 8 := by
      obtain ⟨r, hR, hSpec⟩ := spec_success
        (core.array.TryFromArrayCopySlice.try_from.step 8#usize core.marker.CopyU8 chunk)
      cases r with
      | Ok a => exact ⟨a, hR, hSpec⟩
      | Err e =>
        cases e
        exact (hSpec len8).elim
    refine ⟨arr, next, ?_, ?_, hNext⟩
    · simp [Reader.take, hAdd, lift, core.option.Option.filter,
        Reader.take.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,
        hEnd, core.result.Result.Insts.CoreOpsTry.branch, hChunk, hArr]
    · rw [hArrVal, hContents]
      simp [List.slice, hNext]

private theorem take8_truncated (bytes : Slice Std.U8) (pos : Std.Usize)
    (absent : bytes.length < pos.val + 8) :
    Reader.take 8#usize ⟨bytes, pos⟩ =
      ok (.Err "private block wire: truncated frame", ⟨bytes, pos⟩) := by
  have addSpec := Usize.checked_add_bv_spec pos 8#usize
  cases hAdd : Usize.checked_add pos 8#usize with
  | none =>
    simp [Reader.take, hAdd, lift, core.option.Option.filter,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      convert_truncated]
  | some next =>
    rw [hAdd] at addSpec
    have hNext : next.val = pos.val + 8 := addSpec.2.1
    have hFilter : ¬ next.val ≤ bytes.length := by omega
    simp [Reader.take, hAdd, lift, core.option.Option.filter,
      Reader.take.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,
      hFilter, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      convert_truncated]

/- The byte conversion is the same 64-bit relation used in the D102 transcript spike. -/
private def toExecBytes (bytes : List Std.U8) : List UInt8 :=
  bytes.map fun b => UInt8.ofBitVec b.bv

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

private theorem fromLEBytes_value (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = ZK60.Exec.leNat (toExecBytes a.val) := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat, List.map_map]
  rfl

/-- Byte extent and cursor of the bounded read. -/
def take8Spec (bytes : Slice Std.U8) (pos : Nat) : Except String (List Std.U8) × Nat :=
  if pos + 8 ≤ bytes.length then
    (.ok ((bytes.val.drop pos).take 8), pos + 8)
  else
    (.error "private block wire: truncated frame", pos)

/-- Canonical little-endian field read against the existing executable model. -/
def fpSpec (bytes : Slice Std.U8) (pos : Nat) : Except String ZK60.Exec.Fp × Nat :=
  match take8Spec bytes pos with
  | (.error e, next) => (.error e, next)
  | (.ok word, next) =>
    let value := ZK60.Exec.leNat (toExecBytes word)
    if value < ZK60.Circuit.gP then
      (.ok ⟨UInt64.ofNat value⟩, next)
    else
      (.error "private block wire: noncanonical field word", next)

private def observeTake8
    (r : core.result.Result (Array Std.U8 8#usize) String) : Except String (List Std.U8) :=
  match r with
  | .Ok a => .ok a.val
  | .Err e => .error e

private def observeFp (r : core.result.Result Fp String) : Except String ZK60.Exec.Fp :=
  match r with
  | .Ok x => .ok ⟨UInt64.ofNat x.val⟩
  | .Err e => .error e

/-- Covers cursor overflow and insufficient data as ordinary Rust errors at the original cursor. -/
theorem reader_take8_refines (bytes : Slice Std.U8) (pos : Std.Usize) :
    (do
      let (r, next) ← reader_take8 bytes pos
      ok (observeTake8 r, next.val)) =
      ok (take8Spec bytes pos.val) := by
  by_cases h : pos.val + 8 ≤ bytes.length
  · obtain ⟨a, next, hRead, hBytes, hNext⟩ := take8_success bytes pos h
    simp [reader_take8, hRead, observeTake8, take8Spec, h, hBytes, hNext]
  · have absent : bytes.length < pos.val + 8 := Nat.lt_of_not_ge h
    simp [reader_take8, take8_truncated bytes pos absent, observeTake8, take8Spec, h]

/-- This form keeps the exact Rust result and updated reader for composing reads. -/
private theorem fp_result (bytes : Slice Std.U8) (pos : Std.Usize) :
    ∃ (result : core.result.Result Fp String) (next : Std.Usize),
      Reader.fp ⟨bytes, pos⟩ = ok (result, ⟨bytes, next⟩) ∧
      (observeFp result, next.val) = fpSpec bytes pos.val := by
  by_cases h : pos.val + 8 ≤ bytes.length
  · obtain ⟨a, next, hRead, hBytes, hNext⟩ := take8_success bytes pos h
    have word := fromLEBytes_value a
    rw [hBytes] at word
    have modulus : P.val = ZK60.Circuit.gP := by
      rw [P]
      rfl
    by_cases canonical : ZK60.Exec.leNat (toExecBytes ((bytes.val.drop pos.val).take 8)) <
        ZK60.Circuit.gP
    · have hCmp : ¬ P.val ≤ ZK60.Exec.leNat (toExecBytes ((bytes.val.drop pos.val).take 8)) := by
        rw [modulus]
        omega
      refine ⟨.Ok (core.num.U64.from_le_bytes a), next, ?_, ?_⟩
      · simp [Reader.fp, lift, hRead, core.result.Result.Insts.CoreOpsTry.branch, word, hCmp]
      · simp [observeFp, fpSpec, take8Spec, h, canonical, word, hNext]
    · have hCmp : P.val ≤ (core.num.U64.from_le_bytes a).val := by
        rw [modulus, word]
        omega
      refine ⟨.Err "private block wire: noncanonical field word", next, ?_, ?_⟩
      · simp [Reader.fp, lift, hRead, core.result.Result.Insts.CoreOpsTry.branch,
          hCmp, core.convert.IntoFrom.into, convert_noncanonical]
      · simp [observeFp, fpSpec, take8Spec, h, canonical, hNext]
  · have absent : bytes.length < pos.val + 8 := Nat.lt_of_not_ge h
    refine ⟨.Err "private block wire: truncated frame", pos, ?_, ?_⟩
    · simp [Reader.fp, take8_truncated bytes pos absent, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [observeFp, fpSpec, take8Spec, h]

/-- Covers the value, refusal reason and resulting cursor for every modeled slice and cursor.
    Noncanonical data consumes eight bytes before the check refuses it. -/
theorem reader_fp_refines (bytes : Slice Std.U8) (pos : Std.Usize) :
    (do
      let (r, next) ← reader_fp bytes pos
      ok (observeFp r, next.val)) =
      ok (fpSpec bytes pos.val) := by
  obtain ⟨r, next, read, result⟩ := fp_result bytes pos
  simpa [reader_fp, read] using congrArg ok result

/-- Two sequential field reads, short-circuiting with the cursor of the first failure. -/
def fp2Spec (bytes : Slice Std.U8) (pos : Nat) : Except String ZK60.Exec.Fp2 × Nat :=
  match fpSpec bytes pos with
  | (.error err, next) => (.error err, next)
  | (.ok first, next) =>
    match fpSpec bytes next with
    | (.error err, last) => (.error err, last)
    | (.ok second, last) => (.ok ⟨first, second⟩, last)

private def observeFp2 (r : core.result.Result Fp2 String) : Except String ZK60.Exec.Fp2 :=
  match r with
  | .Ok x => .ok ⟨⟨UInt64.ofNat x.c0.val⟩, ⟨UInt64.ofNat x.c1.val⟩⟩
  | .Err e => .error e

/-- Establishes component order and the exact result and cursor for both error paths. -/
theorem reader_fp2_refines (bytes : Slice Std.U8) (pos : Std.Usize) :
    (do
      let (r, next) ← reader_fp2 bytes pos
      ok (observeFp2 r, next.val)) =
      ok (fp2Spec bytes pos.val) := by
  obtain ⟨result, next, firstRead, firstSpec⟩ := fp_result bytes pos
  unfold fp2Spec
  rw [← firstSpec]
  cases result with
  | Err err =>
    simp [reader_fp2, Reader.fp2, firstRead, observeFp, observeFp2,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok first =>
    obtain ⟨secondResult, last, secondRead, secondSpec⟩ := fp_result bytes next
    simp only [observeFp]
    rw [← secondSpec]
    cases secondResult with
    | Err err =>
      simp [reader_fp2, Reader.fp2, firstRead, secondRead, observeFp, observeFp2,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok second =>
      simp [reader_fp2, Reader.fp2, firstRead, secondRead, observeFp, observeFp2, Fp2.new,
        core.result.Result.Insts.CoreOpsTry.branch]

#print axioms reader_take8_refines
#print axioms reader_fp_refines
#print axioms reader_fp2_refines

end WireFieldReader
