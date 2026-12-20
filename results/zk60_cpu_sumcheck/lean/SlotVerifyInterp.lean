import SlotVerifyInt

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Circuit (GF gP)
open ZK60.Exec (Fp Fp2 ieStep ieTerm interpolateEval)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read indexed_loop add_run mul_run)

private theorem modelDenominator_nonzero (x : Fp2) (i : Nat) (hi : i < gP)
    (indices : List Nat) (within : ∀ j ∈ indices, j < gP) (num : Fp2) (den : Fp) (nz : den.toGF ≠ 0) :
    (indices.foldl (ieStep x i) (num, den)).2.toGF ≠ 0 := by
  induction indices generalizing num den with
  | nil => exact nz
  | cons j rest ih =>
    have hj := within j List.mem_cons_self
    have hrest : ∀ k ∈ rest, k < gP := fun k hk => within k (List.mem_cons_of_mem j hk)
    simp only [List.foldl_cons]
    apply ih hrest
    change (ieStep x i (num, den) j).2.toGF ≠ 0
    by_cases hjEq : i = j
    · rw [ieStep, ite_eq_left hjEq]
      exact nz
    · rw [ieStep, ite_eq_right hjEq]
      simp only [Fp.toGF_mul]
      apply mul_ne_zero nz
      rw [Fp.toGF_fromI64 _ (by rw [Fp.gP_val] at hi hj; omega) (by rw [Fp.gP_val] at hi hj; omega),
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      intro hz
      have same := congrArg ZMod.val (sub_eq_zero.mp hz : (i : GF) = (j : GF))
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
      exact hjEq same

private theorem nativeDenominator_nonzero (x : Fp2) (width i : Nat) (hi : i < width) (widthCap : width ≤ gP) :
    ((List.range width).foldl (ieStep x i) (Fp2.one, Fp.one)).2 ≠ Fp.zero := by
  intro h
  have nz : Fp.one.toGF ≠ 0 := by rw [Fp.one_toGF]; exact one_ne_zero
  have out := modelDenominator_nonzero x i (lt_of_lt_of_le hi widthCap) (List.range width)
    (fun j hj => lt_of_lt_of_le (List.mem_range.mp hj) widthCap) Fp2.one Fp.one nz
  apply out
  simp [h, Fp.toGF, Fp.zero]

private theorem term_loop (row : Slice field.Fp2) (x : field.Fp2) (i : Std.Usize) (hi : i.val < row.length)
    (cap : (row.length : Int) ≤ IScalar.max .I64) (remaining : Nat) :
    ∀ (num : field.Fp2) (den : field.Fp) (j : Std.Usize), j.val + remaining = row.length →
      let model := ((List.range row.length).drop j.val).foldl (ieStep (toWord x) i.val) (toWord num, toExecFp den)
      interpolate_term_loop row x i num den j = ok (fromWord model.1, ofExecFp model.2) := by
  induction remaining with
  | zero =>
    intro num den j size model
    have stop : ¬ j < row.len := by change ¬ j.val < row.length; omega
    have endList : (List.range row.length).drop j.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    unfold interpolate_term_loop
    rw [loop]
    simp [interpolate_term_loop.body, stop, model, endList]
  | succ remaining ih =>
    intro num den j size model
    have more : j < row.len := by change j.val < row.length; omega
    have jInBounds : j.val < row.length := more
    have jRange : j.val < (List.range row.length).length := by simpa using jInBounds
    have peel : (List.range row.length).drop j.val = j.val :: (List.range row.length).drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons jRange, List.getElem_range]
    obtain ⟨next, inc, nextVal⟩ := next_index j row.length jInBounds row.length_ineq
    by_cases sameIndex : i.val = j.val
    · have same : j = i := by
        apply D102.FieldBridge.uscalar_eq_of_bv
        exact BitVec.eq_of_toNat_eq sameIndex.symm
      have noMul : (j != i) = false := by simp [same]
      have run : interpolate_term_loop.body row x i num den j = ok (cont (num, den, next)) := by
        simp only [interpolate_term_loop.body, more, ↓reduceIte, noMul, Bool.false_eq_true, inc, bind_ok]; rfl
      unfold interpolate_term_loop
      rw [loop]
      simp only [run, bind_ok]
      change interpolate_term_loop row x i num den next = _
      simpa only [model, nextVal, peel, List.foldl_cons, ieStep, sameIndex, ↓reduceIte] using
        ih num den next (by omega)
    · have different : j ≠ i := by intro eq; exact sameIndex (congrArg UScalar.val eq).symm
      let modelNext := ieStep (toWord x) i.val (toWord num, toExecFp den) j.val
      let nextNum := fromWord modelNext.1
      let nextDen := ofExecFp modelNext.2
      have hiSigned : (i.val : Int) ≤ IScalar.max .I64 := by omega
      have hjSigned : (j.val : Int) ≤ IScalar.max .I64 := by omega
      obtain ⟨difference, sub, delta⟩ := signed_index_difference i j hiSigned hjSigned
      have run : interpolate_term_loop.body row x i num den j = ok (cont (nextNum, nextDen, next)) := by
        simp only [interpolate_term_loop.body, more, ↓reduceIte, bne_iff_ne.mpr different, lift, sub, inc,
          fp_new, index_word, sub_base_run, mul_run, fp_from_i64, fp_mul, toWord_fromWord, toExecFp_ofExecFp,
          bind_ok, nextNum, nextDen, modelNext, ieStep, sameIndex, delta]
        rfl
      unfold interpolate_term_loop
      rw [loop]
      simp only [run, bind_ok]
      change interpolate_term_loop row x i nextNum nextDen next = _
      simpa only [model, nextVal, peel, List.foldl_cons, modelNext, nextNum, nextDen, toWord_fromWord,
        toExecFp_ofExecFp, Prod.eta] using ih nextNum nextDen next (by omega)

theorem interpolate_term_refines (row : Slice field.Fp2) (x : field.Fp2) (i : Std.Usize)
    (hi : i.val < row.length) (cap : (row.length : Int) ≤ IScalar.max .I64) (hfield : row.length ≤ gP) :
    interpolate_term row x i = ok (fromWord (ieTerm (values row) (toWord x) i.val)) := by
  let model := (List.range row.length).foldl (ieStep (toWord x) i.val) (Fp2.one, Fp.one)
  have modelNZ : model.2 ≠ Fp.zero := nativeDenominator_nonzero (toWord x) row.length i.val hi hfield
  have nativeNZ : toExecFp (ofExecFp model.2) ≠ Fp.zero := by simpa only [toExecFp_ofExecFp]
  have fpOne : toExecFp field.Fp.ONE = Fp.one := by rw [field.Fp.ONE]; rfl
  have run := term_loop row x i hi cap row.length field.Fp2.ONE field.Fp.ONE 0#usize (by simp)
  have runModel : interpolate_term_loop row x i field.Fp2.ONE field.Fp.ONE 0#usize =
      ok (fromWord model.1, ofExecFp model.2) := by
    simpa only [model, word_one, fpOne, show (0#usize).val = 0 from rfl, List.drop_zero] using run
  let value := row.val[i.val]
  have read : Slice.index_usize row i = ok value := slice_read row i hi
  have size : (values row).length = row.length := by simp [values]
  have valueModel : (values row).getD i.val Fp2.zero = toWord value := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map]
  unfold interpolate_term
  rw [runModel, bind_ok]
  change (do
    let f ← Slice.index_usize row i
    let product ← field.Fp2.mul f (fromWord model.1)
    let inverse ← field.Fp.inv (ofExecFp model.2)
    field.Fp2.mul_base product inverse) = _
  simp only [read, mul_run, fp_inv _ nativeNZ, mul_base_run, bind_tc_ok, toWord_fromWord,
    toExecFp_ofExecFp, ieTerm, size, valueModel, model]

theorem interpolate_refines (row : Slice field.Fp2) (x : field.Fp2)
    (cap : (row.length : Int) ≤ IScalar.max .I64) (hfield : row.length ≤ gP) :
    slot_ir_eval.interpolate row x = ok (fromWord (interpolateEval (values row) (toWord x))) := by
  let indices := List.range row.length
  let step := fun (acc : Fp2) (i : Nat) => acc.add (ieTerm (values row) (toWord x) i)
  let inv := fun (_ : Nat) (raw : field.Fp2) (word : Fp2) => raw = fromWord word
  have length : indices.length = row.length := by simp [indices]
  have doneAt (acc i) (h : i.val = indices.length) : interpolate_loop.body row x acc i = ok (done acc) := by
    have stop : ¬ i < row.len := by change ¬ i.val < row.length; omega
    simp [interpolate_loop.body, stop]
  have advance (acc i word) (h : i.val < indices.length) (related : inv i.val acc word) :
      ∃ result j, interpolate_loop.body row x acc i = ok (cont (result, j)) ∧ j.val = i.val + 1 ∧
        inv j.val result (step word indices[i.val]) := by
    have more : i < row.len := by change i.val < row.length; omega
    have elem : indices[i.val] = i.val := List.getElem_range h
    obtain ⟨next, inc, nextIndex⟩ := next_index i row.length more row.length_ineq
    refine ⟨fromWord (step word i.val), next, ?_, nextIndex, by rw [elem]⟩
    change acc = fromWord word at related
    simp only [interpolate_loop.body, more, ↓reduceIte, interpolate_term_refines row x i more cap hfield,
      add_run, related, toWord_fromWord, inc, bind_ok, step]
  have initial : inv 0 field.Fp2.ZERO Fp2.zero := by
    unfold inv
    rw [← SlotIrEval.toWord_zero, from_to]
  obtain ⟨out, run, value⟩ := indexed_loop indices step (fun (acc, i) => interpolate_loop.body row x acc i)
    inv doneAt advance indices.length field.Fp2.ZERO 0#usize Fp2.zero (by simp) initial
  unfold slot_ir_eval.interpolate interpolate_loop interpolateEval
  rw [run]
  congr 1
  simpa [inv, step, indices, values] using value

end SlotVerify

#print axioms SlotVerify.interpolate_refines
