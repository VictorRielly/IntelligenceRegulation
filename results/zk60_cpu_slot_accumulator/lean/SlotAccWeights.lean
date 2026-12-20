import SlotAccModel

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec
open SlotIrEval (fromWord toWord toWord_fromWord values next_index mul_run)

theorem shift_one {ty : UScalarTy} (one : UScalar ty) (hOne : one.val = 1) (n : Std.Usize)
    (fits : n.val < ty.numBits) :
    ∃ word, one <<< n = ok word ∧ word.val = 2 ^ n.val := by
  let word : UScalar ty := ⟨one.bv.shiftLeft n.val⟩
  refine ⟨word, ?_, ?_⟩
  · change UScalar.shiftLeft one n.val = _
    simp only [UScalar.shiftLeft, fits, ↓reduceIte, word]
  · have hPow : 2 ^ n.val < 2 ^ ty.numBits := Nat.pow_lt_pow_right (by decide) fits
    change (one.bv <<< n.val).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (one.val <<< n.val) % 2 ^ ty.numBits = _
    rw [hOne, Nat.one_shiftLeft, Nat.mod_eq_of_lt hPow]

private theorem from_u64_refines (x : Std.U64) :
    field.Fp2.from_u64 x = ok (fromWord (Fp2.fromU64 (UInt64.ofBitVec x.bv))) := by
  simp only [field.Fp2.from_u64, fp_new, bind_ok, field.Fp2.from_base, field.Fp.ZERO]
  rfl

private theorem append_constant_loop (count : Std.Usize) (v : field.Fp2) :
    ∀ (left : Nat) (out : Vec field.Fp2) (i : Std.Usize), i.val + left = count.val →
      out.length + left ≤ Usize.max →
      ∃ result, accumulator.scaled_sum_weights_loop count out v i = ok result ∧
        result.val = out.val ++ List.replicate left v := by
  intro left
  induction left with
  | zero =>
    intro out i atEnd _
    have stop : ¬i < count := by change ¬i.val < count.val; omega
    refine ⟨out, ?_, by simp⟩
    unfold accumulator.scaled_sum_weights_loop
    rw [loop]
    simp only [accumulator.scaled_sum_weights_loop.body, stop, ↓reduceIte, bind_ok]
  | succ left ih =>
    intro out i size fits
    have more : i.val < count.val := by omega
    have countFits : count.val ≤ Usize.max := by scalar_tac
    obtain ⟨j, increment, jval⟩ := next_index i count.val more countFits
    obtain ⟨next, pushed, nextVal⟩ := push out v (by omega)
    have after : next.length = out.length + 1 := by
      simp only [alloc.vec.Vec.length, nextVal, List.length_append, List.length_singleton]
    obtain ⟨result, rest, contents⟩ := ih next j (by omega) (by omega)
    have advanced : accumulator.scaled_sum_weights_loop.body count v out i = ok (cont (next, j)) := by
      have active : i < count := more
      simp only [accumulator.scaled_sum_weights_loop.body, active, ↓reduceIte, pushed, increment, bind_ok]
    refine ⟨result, ?_, ?_⟩
    · unfold accumulator.scaled_sum_weights_loop
      rw [loop]
      simp only [advanced, bind_ok]
      exact rest
    · simp only [contents, nextVal, List.append_assoc, List.singleton_append, List.replicate_succ]

structure WeightBounds (shape : accumulator.SlotShape) : Prop where
  positive : 1 ≤ shape.main.val + shape.extension.val
  shift : shape.main.val + shape.extension.val < 64
  size : (shape.main.val + shape.extension.val) * shape.degree.val + 2 ≤ Usize.max

private theorem ofNat_sub_one (n : Nat) (h₁ : 1 ≤ n) (h₂ : n < 64) :
    UInt64.ofNat n - 1 = UInt64.ofNat (n - 1) := by
  have below : 1 ≤ UInt64.ofNat n := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact h₁
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ below, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  rfl

private theorem shift_value (n : Nat) (hn : n < 64) (x : Std.U64) (hx : x.val = 2 ^ n) :
    UInt64.ofBitVec x.bv = Cfs.shl1 (UInt64.ofNat n) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, shl1_toNat n hn]
  exact hx

theorem scaled_sum_weights_refines (shape : accumulator.SlotShape) (factor : field.Fp2)
    (bounds : WeightBounds shape) :
    ∃ out, accumulator.scaled_sum_weights shape factor = ok out ∧
      out.val.map toWord =
        (Cfs.sumWeights (shape.main.val + shape.extension.val) shape.degree.val).map (·.mul (toWord factor)) := by
  let n := shape.main.val + shape.extension.val
  have width := bounds.shift
  have positive := bounds.positive
  have room := bounds.size
  change n < 64 at width
  change 1 ≤ n at positive
  change n * shape.degree.val + 2 ≤ Usize.max at room
  have addCap : shape.main.val + shape.extension.val ≤ Usize.max := by
    have h : 64 ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨rounds, addRun, addValue⟩ := spec_success (Usize.add_spec addCap)
  obtain ⟨count, mulRun, mulValue⟩ := spec_success (Usize.mul_spec (x := rounds) (y := shape.degree) (by
    rw [addValue]
    change n * shape.degree.val ≤ Usize.max
    omega))
  obtain ⟨previous, subRun, subValue⟩ := spec_success (Usize.sub_spec (x := rounds) (y := 1#usize) (by
    change 1 ≤ rounds.val
    rw [addValue]
    exact positive))
  obtain ⟨allBits, allRun, allValue⟩ := shift_one (1#u64) rfl rounds (by
    change rounds.val < 64
    omega)
  obtain ⟨someBits, someRun, someValue⟩ := shift_one (1#u64) rfl previous (by
    change previous.val < 64
    have eq : previous.val = rounds.val - 1 := subValue.1
    omega)
  have power : UInt64.ofBitVec allBits.bv = Cfs.shl1 (UInt64.ofNat n) :=
    shift_value n width allBits (by simpa only [addValue] using allValue)
  have powerPrev : UInt64.ofBitVec someBits.bv = Cfs.shl1 (UInt64.ofNat n - 1) := by
    rw [ofNat_sub_one n positive width]
    apply shift_value _ (by omega) _ _
    rw [someValue, subValue.1, addValue]
    rfl
  let a := fromWord ((Fp2.fromU64 (Cfs.shl1 (UInt64.ofNat n))).mul (toWord factor))
  let b := fromWord (Fp2.one.mul (toWord factor))
  let repeatWord := fromWord ((Fp2.fromU64 (Cfs.shl1 (UInt64.ofNat n - 1))).mul (toWord factor))
  let empty := alloc.vec.Vec.new field.Fp2
  obtain ⟨aOut, aPush, aContent⟩ := push empty a (by change 0 < Usize.max; scalar_tac)
  have aLength : aOut.length = 1 := by simp [alloc.vec.Vec.length, aContent, empty]
  obtain ⟨bOut, bPush, bContent⟩ := push aOut b (by rw [aLength]; scalar_tac)
  have bLength : bOut.length = 2 := by simp [alloc.vec.Vec.length, bContent, aContent, empty]
  obtain ⟨out, run, content⟩ := append_constant_loop count repeatWord count.val bOut 0#usize (by simp) (by
    rw [bLength, mulValue, addValue]
    change 2 + n * shape.degree.val ≤ Usize.max
    omega)
  refine ⟨out, ?_, ?_⟩
  · simp only [accumulator.scaled_sum_weights, addRun, mulRun, allRun, bind_ok, from_u64_refines,
      power, mul_run, toWord_fromWord, word_one, subRun, someRun, powerPrev]
    change (do let x ← alloc.vec.Vec.push empty a; let y ← alloc.vec.Vec.push x b
               accumulator.scaled_sum_weights_loop count y repeatWord 0#usize) = _
    simp only [aPush, bPush, bind_tc_ok, run]
  · have emptyContent : empty.val = [] := rfl
    simp only [content, bContent, aContent, emptyContent, List.nil_append, List.map_append,
      List.map_nil, List.map_replicate, List.singleton_append, a, b, repeatWord, toWord_fromWord,
      mulValue, addValue, Cfs.sumWeights, Cfs.len, List.replicate_succ, List.set_cons_zero, List.set_cons_succ,
      List.map_cons]
    rfl

end SlotVerify.Accumulate
