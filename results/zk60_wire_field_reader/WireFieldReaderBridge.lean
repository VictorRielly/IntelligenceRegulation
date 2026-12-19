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

private theorem take_success (count : Std.Usize) (bytes : Slice Std.U8) (pos : Std.Usize)
    (present : pos.val + count.val ≤ bytes.length) :
    ∃ (a : Array Std.U8 count) (next : Std.Usize),
      Reader.take count ⟨bytes, pos⟩ = ok (.Ok a, ⟨bytes, next⟩) ∧
      a.val = (bytes.val.drop pos.val).take count.val ∧ next.val = pos.val + count.val := by
  have addSpec := Usize.checked_add_bv_spec pos count
  cases hAdd : Usize.checked_add pos count with
  | none =>
    rw [hAdd] at addSpec
    have bound : bytes.length ≤ Usize.max := bytes.length_ineq
    change Usize.max < pos.val + count.val at addSpec
    omega
  | some next =>
    rw [hAdd] at addSpec
    have hNext : next.val = pos.val + count.val := addSpec.2.1
    have hPos : pos ≤ next := by rw [UScalar.le_equiv, hNext]; omega
    have hEnd : next.val ≤ bytes.length := by omega
    obtain ⟨chunk, hChunk, hContents, hLength⟩ := spec_success
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨pos, next⟩ bytes hPos hEnd)
    have lenCount : chunk.length = count.val := by
      change chunk.length = next.val - pos.val at hLength
      omega
    obtain ⟨arr, hArr, hArrVal, _⟩ :
        ∃ arr : Array Std.U8 count, core.array.TryFromArrayCopySlice.try_from count core.marker.CopyU8 chunk =
          ok (.Ok arr) ∧ arr.val = chunk.val ∧ arr.length = count.val := by
      obtain ⟨r, hR, hSpec⟩ := spec_success
        (core.array.TryFromArrayCopySlice.try_from.step count core.marker.CopyU8 chunk)
      cases r with
      | Ok a => exact ⟨a, hR, hSpec⟩
      | Err e =>
        cases e
        exact (hSpec lenCount).elim
    refine ⟨arr, next, ?_, ?_, hNext⟩
    · simp [Reader.take, hAdd, lift, core.option.Option.filter,
        Reader.take.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,
        hEnd, core.result.Result.Insts.CoreOpsTry.branch, hChunk, hArr]
    · rw [hArrVal, hContents]
      simp [List.slice, hNext]

private theorem take_truncated (count : Std.Usize) (bytes : Slice Std.U8) (pos : Std.Usize)
    (absent : bytes.length < pos.val + count.val) :
    Reader.take count ⟨bytes, pos⟩ =
      ok (.Err "private block wire: truncated frame", ⟨bytes, pos⟩) := by
  have addSpec := Usize.checked_add_bv_spec pos count
  cases hAdd : Usize.checked_add pos count with
  | none =>
    simp [Reader.take, hAdd, lift, core.option.Option.filter,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      convert_truncated]
  | some next =>
    rw [hAdd] at addSpec
    have hNext : next.val = pos.val + count.val := addSpec.2.1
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
def takeSpec (bytes : Slice Std.U8) (pos count : Nat) : Except String (List Std.U8) × Nat :=
  if pos + count ≤ bytes.length then
    (.ok ((bytes.val.drop pos).take count), pos + count)
  else
    (.error "private block wire: truncated frame", pos)

def take8Spec (bytes : Slice Std.U8) (pos : Nat) := takeSpec bytes pos 8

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
  · obtain ⟨a, next, hRead, hBytes, hNext⟩ := take_success 8#usize bytes pos h
    simp [reader_take8, hRead, observeTake8, take8Spec, takeSpec, h, hBytes, hNext]
  · have absent : bytes.length < pos.val + 8 := Nat.lt_of_not_ge h
    simp [reader_take8, take_truncated 8#usize bytes pos absent, observeTake8, take8Spec, takeSpec, h]

/-- This form keeps the exact Rust result and updated reader for composing reads. -/
private theorem fp_result (bytes : Slice Std.U8) (pos : Std.Usize) :
    ∃ (result : core.result.Result Fp String) (next : Std.Usize),
      Reader.fp ⟨bytes, pos⟩ = ok (result, ⟨bytes, next⟩) ∧
      (observeFp result, next.val) = fpSpec bytes pos.val := by
  by_cases h : pos.val + 8 ≤ bytes.length
  · obtain ⟨a, next, hRead, hBytes, hNext⟩ := take_success 8#usize bytes pos h
    change a.val = (bytes.val.drop pos.val).take 8 at hBytes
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
      · simp [observeFp, fpSpec, take8Spec, takeSpec, h, canonical, word, hNext]
    · have hCmp : P.val ≤ (core.num.U64.from_le_bytes a).val := by
        rw [modulus, word]
        omega
      refine ⟨.Err "private block wire: noncanonical field word", next, ?_, ?_⟩
      · simp [Reader.fp, lift, hRead, core.result.Result.Insts.CoreOpsTry.branch,
          hCmp, core.convert.IntoFrom.into, convert_noncanonical]
      · simp [observeFp, fpSpec, take8Spec, takeSpec, h, canonical, hNext]
  · have absent : bytes.length < pos.val + 8 := Nat.lt_of_not_ge h
    refine ⟨.Err "private block wire: truncated frame", pos, ?_, ?_⟩
    · simp [Reader.fp, take_truncated 8#usize bytes pos absent, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [observeFp, fpSpec, take8Spec, takeSpec, h]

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

private theorem fp2_result (bytes : Slice Std.U8) (pos : Std.Usize) :
    ∃ (result : core.result.Result Fp2 String) (next : Std.Usize),
      Reader.fp2 ⟨bytes, pos⟩ = ok (result, ⟨bytes, next⟩) ∧
      (observeFp2 result, next.val) = fp2Spec bytes pos.val := by
  obtain ⟨result, next, firstRead, firstSpec⟩ := fp_result bytes pos
  cases result with
  | Err err =>
    refine ⟨.Err err, next, ?_, ?_⟩
    · simp [Reader.fp2, firstRead, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [fp2Spec, ← firstSpec]
      rfl
  | Ok first =>
    obtain ⟨secondResult, last, secondRead, secondSpec⟩ := fp_result bytes next
    cases secondResult with
    | Err err =>
      refine ⟨.Err err, last, ?_, ?_⟩
      · simp [Reader.fp2, firstRead, secondRead, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [fp2Spec, ← firstSpec]
        simp only [observeFp]
        rw [← secondSpec]
        rfl
    | Ok second =>
      refine ⟨.Ok ⟨first, second⟩, last, ?_, ?_⟩
      · simp [Reader.fp2, firstRead, secondRead, core.result.Result.Insts.CoreOpsTry.branch, Fp2.new]
      · rw [fp2Spec, ← firstSpec]
        simp only [observeFp]
        rw [← secondSpec]
        rfl

/-- Establishes component order and the exact result and cursor for both error paths. -/
theorem reader_fp2_refines (bytes : Slice Std.U8) (pos : Std.Usize) :
    (do
      let (r, next) ← reader_fp2 bytes pos
      ok (observeFp2 r, next.val)) =
      ok (fp2Spec bytes pos.val) := by
  obtain ⟨r, next, read, result⟩ := fp2_result bytes pos
  simpa [reader_fp2, read] using congrArg ok result

/-! ## Proposed serial loops. The following theorems concern the results harness. -/

open ControlFlow

private abbrev RustRead (α : Type) := Reader → Result (core.result.Result α String × Reader)
private abbrev ReadSpec (α : Type) := Slice Std.U8 → Nat → Except String α × Nat

private def observeResult {α β : Type} (observe : α → β)
    (r : core.result.Result α String) : Except String β :=
  match r with
  | .Ok a => .ok (observe a)
  | .Err e => .error e

/-- Read the next `count` items in order with the current prefix and cursor. -/
def readManySpec {α : Type} (read : ReadSpec α) (bytes : Slice Std.U8) :
    Nat → List α → Nat → Except String (List α) × Nat
  | 0, values, pos => (.ok values, pos)
  | count + 1, values, pos =>
    match read bytes pos with
    | (.error err, next) => (.error err, next)
    | (.ok value, next) => readManySpec read bytes count (values ++ [value]) next

private def readManyBody {α : Type} (read : RustRead α) (n : Std.Usize) :
    Reader × alloc.vec.Vec α × Std.Usize →
    Result (ControlFlow (Reader × alloc.vec.Vec α × Std.Usize)
      (core.result.Result (alloc.vec.Vec α) String × Reader)) := fun (self, values, i) => do
  if i < n then
    let (r, self1) ← read self
    let branch ← core.result.Result.Insts.CoreOpsTry.branch r
    match branch with
    | .Continue val =>
      let values1 ← alloc.vec.Vec.push values val
      let i1 ← i + 1#usize
      ok (cont (self1, values1, i1))
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec α) (core.convert.FromSame String) residual
      ok (done (error, self1))
  else ok (done (.Ok values, self))

private def readManyLoop {α : Type} (read : RustRead α) (n : Std.Usize)
    (self : Reader) (values : alloc.vec.Vec α) (i : Std.Usize) :
    Result (core.result.Result (alloc.vec.Vec α) String × Reader) :=
  loop (readManyBody read n) (self, values, i)

private theorem readManyLoop_result {α β : Type} (read : RustRead α) (spec : ReadSpec β)
    (observe : α → β)
    (readResult : ∀ bytes pos, ∃ r next,
      read ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧
      (observeResult observe r, next.val) = spec bytes pos.val)
    (bytes : Slice Std.U8) (n : Std.Usize) (remaining : Nat) :
    ∀ (pos i : Std.Usize) (values : alloc.vec.Vec α),
    i.val + remaining = n.val → values.val.length = i.val →
    ∃ r next, readManyLoop read n ⟨bytes, pos⟩ values i = ok (r, ⟨bytes, next⟩) ∧
      (observeResult (fun out => out.val.map observe) r, next.val) =
      readManySpec spec bytes remaining (values.val.map observe) pos.val := by
  induction remaining with
  | zero =>
    intro pos i values hCount _
    have atEnd : ¬ i < n := by change ¬ i.val < n.val; omega
    refine ⟨.Ok values, pos, ?_, rfl⟩
    unfold readManyLoop
    rw [loop]
    simp [readManyBody, atEnd]
  | succ remaining ih =>
    intro pos i values hCount hLength
    have hasNext : i < n := by change i.val < n.val; omega
    have bound : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨item, next, runRead, specRead⟩ := readResult bytes pos
    cases item with
    | Err err =>
      refine ⟨.Err err, next, ?_, ?_⟩
      · unfold readManyLoop
        rw [loop]
        simp [readManyBody, hasNext, runRead, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [readManySpec, ← specRead]
        rfl
    | Ok item =>
      obtain ⟨pushed, runPush, pushedValues⟩ := spec_success
        (alloc.vec.Vec.push_spec values item (by omega))
      have stepBound : i.val + (1#usize).val ≤ Usize.max := by
        change i.val + 1 ≤ Usize.max
        omega
      obtain ⟨nextI, runAdd, nextIVal⟩ := spec_success (Usize.add_spec stepBound)
      change nextI.val = i.val + 1 at nextIVal
      have pushedLength : pushed.val.length = nextI.val := by
        simp [pushedValues, nextIVal, hLength]
      obtain ⟨result, last, runRest, specRest⟩ :=
        ih next nextI pushed (by omega) pushedLength
      refine ⟨result, last, ?_, ?_⟩
      · unfold readManyLoop
        rw [loop]
        simp [readManyBody, hasNext, runRead, core.result.Result.Insts.CoreOpsTry.branch,
          runPush, runAdd]
        exact runRest
      · rw [readManySpec, ← specRead]
        simpa [observeResult, pushedValues] using specRest

private def modelFp (x : Fp) : ZK60.Exec.Fp := ⟨UInt64.ofNat x.val⟩
private def modelFp2 (x : Fp2) : ZK60.Exec.Fp2 := ⟨modelFp x.c0, modelFp x.c1⟩

private theorem observe_modelFp (r : core.result.Result Fp String) :
    observeResult modelFp r = observeFp r := by cases r <;> rfl

private theorem observe_modelFp2 (r : core.result.Result Fp2 String) :
    observeResult modelFp2 r = observeFp2 r := by cases r <;> rfl

private theorem proposed_fp2_vec_result (bytes : Slice Std.U8) (pos n : Std.Usize) :
    ∃ r next, Reader.proposed_fp2_vec ⟨bytes, pos⟩ n = ok (r, ⟨bytes, next⟩) ∧
      (observeResult (fun out => out.val.map modelFp2) r, next.val) =
      readManySpec fp2Spec bytes n.val [] pos.val := by
  have same (values : alloc.vec.Vec Fp2) (i : Std.Usize) :
      Reader.proposed_fp2_vec_loop ⟨bytes, pos⟩ n values i =
      readManyLoop Reader.fp2 n ⟨bytes, pos⟩ values i := by
    unfold Reader.proposed_fp2_vec_loop readManyLoop
    congr 1
    funext state
    rcases state with ⟨reader, collected, index⟩
    unfold Reader.proposed_fp2_vec_loop.body readManyBody
    by_cases more : index < n
    · simp only [more, ↓reduceIte]
      congr 1
      funext step
      rcases step with ⟨result, readerAfter⟩
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    · simp [more]
  obtain ⟨r, next, read, result⟩ := readManyLoop_result Reader.fp2 fp2Spec modelFp2
    (fun b p => by simpa only [observe_modelFp2] using fp2_result b p)
    bytes n n.val pos 0#usize (alloc.vec.Vec.new Fp2) (by simp) (by rfl)
  exact ⟨r, next, by simpa only [Reader.proposed_fp2_vec, same] using read, by simpa using result⟩

/-- The proposed vector returns every ordered pair, or the first refusal with its cursor. -/
theorem read_proposed_fp2_vec_refines (bytes : Slice Std.U8) (pos n : Std.Usize) :
    (do
      let (r, next) ← read_proposed_fp2_vec bytes pos n
      ok (observeResult (fun out => out.val.map modelFp2) r, next.val)) =
      ok (readManySpec fp2Spec bytes n.val [] pos.val) := by
  obtain ⟨r, next, read, result⟩ := proposed_fp2_vec_result bytes pos n
  simpa [read_proposed_fp2_vec, read] using congrArg ok result

private theorem proposed_fp_vec_result (bytes : Slice Std.U8) (pos n : Std.Usize) :
    ∃ r next, Reader.proposed_fp_vec ⟨bytes, pos⟩ n = ok (r, ⟨bytes, next⟩) ∧
      (observeResult (fun out => out.val.map modelFp) r, next.val) =
      readManySpec fpSpec bytes n.val [] pos.val := by
  have same (values : alloc.vec.Vec Fp) (i : Std.Usize) :
      Reader.proposed_fp_vec_loop ⟨bytes, pos⟩ n values i =
      readManyLoop Reader.fp n ⟨bytes, pos⟩ values i := by
    unfold Reader.proposed_fp_vec_loop readManyLoop
    congr 1
    funext state
    rcases state with ⟨reader, collected, index⟩
    unfold Reader.proposed_fp_vec_loop.body readManyBody
    by_cases more : index < n
    · simp only [more, ↓reduceIte]
      congr 1
      funext step
      rcases step with ⟨result, readerAfter⟩
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    · simp [more]
  obtain ⟨r, next, read, result⟩ := readManyLoop_result Reader.fp fpSpec modelFp
    (fun b p => by simpa only [observe_modelFp] using fp_result b p)
    bytes n n.val pos 0#usize (alloc.vec.Vec.new Fp) (by simp) (by rfl)
  exact ⟨r, next, by simpa only [Reader.proposed_fp_vec, same] using read, by simpa using result⟩

private theorem take_result (count : Std.Usize) (bytes : Slice Std.U8) (pos : Std.Usize) :
    ∃ (r : core.result.Result (Array Std.U8 count) String) (next : Std.Usize),
      Reader.take count ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧
      (observeResult Array.val r, next.val) = takeSpec bytes pos.val count.val := by
  by_cases present : pos.val + count.val ≤ bytes.length
  · obtain ⟨a, next, read, bytesEq, nextEq⟩ := take_success count bytes pos present
    exact ⟨.Ok a, next, read, by simp [observeResult, takeSpec, present, bytesEq, nextEq]⟩
  · have absent : bytes.length < pos.val + count.val := Nat.lt_of_not_ge present
    exact ⟨.Err "private block wire: truncated frame", pos, take_truncated count bytes pos absent,
      by simp [observeResult, takeSpec, present]⟩

private def digestSpec (bytes : Slice Std.U8) (pos : Nat) :=
  takeSpec bytes pos 32

private theorem proposed_digest_vec_result (bytes : Slice Std.U8) (pos n : Std.Usize) :
    ∃ r next, Reader.proposed_digest_vec ⟨bytes, pos⟩ n = ok (r, ⟨bytes, next⟩) ∧
      (observeResult (fun out => out.val.map Array.val) r, next.val) =
      readManySpec digestSpec bytes n.val [] pos.val := by
  have same (values : alloc.vec.Vec (Array Std.U8 32#usize)) (i : Std.Usize) :
      Reader.proposed_digest_vec_loop ⟨bytes, pos⟩ n values i =
      readManyLoop (Reader.take 32#usize) n ⟨bytes, pos⟩ values i := by
    unfold Reader.proposed_digest_vec_loop readManyLoop
    congr 1
    funext state
    rcases state with ⟨reader, collected, index⟩
    unfold Reader.proposed_digest_vec_loop.body readManyBody
    by_cases more : index < n
    · simp only [more, ↓reduceIte]
      congr 1
      funext step
      rcases step with ⟨result, readerAfter⟩
      cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    · simp [more]
  obtain ⟨r, next, read, result⟩ := readManyLoop_result (Reader.take 32#usize) digestSpec Array.val
    (fun b p => take_result 32#usize b p) bytes n n.val pos 0#usize
    (alloc.vec.Vec.new (Array Std.U8 32#usize)) (by simp) (by rfl)
  exact ⟨r, next, by simpa only [Reader.proposed_digest_vec, same] using read, by simpa using result⟩

private theorem u64_cast_usize (j : Std.U64) (bound : Std.Usize) (fits : j.val < bound.val) :
    (UScalar.cast .Usize j).val = j.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_trans fits bound.bv.isLt)

abbrev DecodedColumn := Nat × List ZK60.Exec.Fp × List Std.U8 × List (List Std.U8)

private abbrev RustColumn := Std.Usize × alloc.vec.Vec Fp × (Array Std.U8 32#usize) ×
  alloc.vec.Vec (Array Std.U8 32#usize)

private def modelColumn : RustColumn → DecodedColumn :=
  fun (index, words, salt, path) => (index.val, words.val.map modelFp, salt.val, path.val.map Array.val)

/-- Read the index, field words, salt and authentication path, preserving the first refusal. -/
def columnSpec (bytes : Slice Std.U8) (pos rows bound path : Nat) :
    Except String DecodedColumn × Nat :=
  match take8Spec bytes pos with
  | (.error err, next) => (.error err, next)
  | (.ok indexBytes, next) =>
    let index := ZK60.Exec.leNat (toExecBytes indexBytes)
    if index ≥ bound then (.error "private block wire: column index", next)
    else
      match readManySpec fpSpec bytes rows [] next with
      | (.error err, afterRows) => (.error err, afterRows)
      | (.ok words, afterRows) =>
        match digestSpec bytes afterRows with
        | (.error err, afterSalt) => (.error err, afterSalt)
        | (.ok salt, afterSalt) =>
          match readManySpec digestSpec bytes path [] afterSalt with
          | (.error err, afterPath) => (.error err, afterPath)
          | (.ok siblings, afterPath) => (.ok (index, words, salt, siblings), afterPath)

private theorem convert_column_index :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "private block wire: column index") = ok "private block wire: column index" := by
  have decoded : String.fromUTF8? (wireStrBytes (toStr "private block wire: column index")) =
      some "private block wire: column index" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, decoded]

/-- The proposed column loop agrees with the modeled serialization and cursor on every result. -/
theorem read_proposed_column_refines (bytes : Slice Std.U8) (pos rows bound path : Std.Usize) :
    (do
      let (r, next) ← read_proposed_column bytes pos rows bound path
      ok (observeResult modelColumn r, next.val)) =
      ok (columnSpec bytes pos.val rows.val bound.val path.val) := by
  obtain ⟨indexResult, next, indexRead, indexSpec⟩ := take_result 8#usize bytes pos
  change (observeResult Array.val indexResult, next.val) = take8Spec bytes pos.val at indexSpec
  rw [columnSpec, ← indexSpec]
  cases indexResult with
  | Err err =>
    simp [read_proposed_column, Reader.proposed_column, indexRead, observeResult,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok indexBytes =>
    simp only [observeResult]
    rw [← fromLEBytes_value indexBytes]
    let index := core.num.U64.from_le_bytes indexBytes
    by_cases outside : bound.val ≤ index.val
    · simp [read_proposed_column, Reader.proposed_column, lift, indexRead, index,
        outside, convert_column_index, core.convert.IntoFrom.into,
        core.result.Result.Insts.CoreOpsTry.branch]
    · obtain ⟨wordResult, afterRows, wordRead, wordSpec⟩ := proposed_fp_vec_result bytes next rows
      have inside : ¬ bound.val ≤ (core.num.U64.from_le_bytes indexBytes).val := outside
      simp only [ge_iff_le, inside, ↓reduceIte]
      rw [← wordSpec]
      cases wordResult with
      | Err err =>
        simp [read_proposed_column, Reader.proposed_column, lift, indexRead, index,
          outside, wordRead, observeResult,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok words =>
        obtain ⟨saltResult, afterSalt, saltRead, saltSpec⟩ := take_result 32#usize bytes afterRows
        change (observeResult Array.val saltResult, afterSalt.val) =
          digestSpec bytes afterRows.val at saltSpec
        simp only [observeResult]
        rw [← saltSpec]
        cases saltResult with
        | Err err =>
          simp [read_proposed_column, Reader.proposed_column, lift, indexRead, index,
            outside, wordRead, saltRead, observeResult,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok salt =>
          obtain ⟨pathResult, afterPath, pathRead, pathSpec⟩ :=
            proposed_digest_vec_result bytes afterSalt path
          simp only [observeResult]
          rw [← pathSpec]
          cases pathResult with
          | Err err =>
            simp [read_proposed_column, Reader.proposed_column, lift, indexRead, index,
              outside, wordRead, saltRead, pathRead, observeResult,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | Ok siblings =>
            have castIndex := u64_cast_usize index bound (Nat.lt_of_not_ge outside)
            simp [read_proposed_column, Reader.proposed_column, lift, indexRead, index,
              outside, wordRead, saltRead, pathRead, observeResult, modelColumn,
              core.result.Result.Insts.CoreOpsTry.branch, castIndex]

#print axioms reader_take8_refines
#print axioms reader_fp_refines
#print axioms reader_fp2_refines
#print axioms read_proposed_fp2_vec_refines
#print axioms read_proposed_column_refines

end WireFieldReader
