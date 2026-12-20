import SlotVerifyField

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 eqTableMsb eqTable eqTableAux eqStep_spec mleSumExt)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read indexed_loop add_run mul_run)

abbrev WordVec := alloc.vec.Vec field.Fp2

private def expand (weights : List Fp2) (coord : Fp2) : List Fp2 :=
  (weights.map fun w => w.mul (Fp2.one.sub coord)) ++ weights.map (·.mul coord)

private theorem expand_length (weights : List Fp2) (coord : Fp2) :
    (expand weights coord).length = 2 * weights.length := by simp [expand]; omega

private theorem expand_eq_aux (point : List Fp2) :
    ∀ (k : Nat) (weights padding : List Fp2), weights.length = 2 ^ k →
      eqTableAux point (2 ^ k) (weights ++ padding) =
        point.foldl expand weights ++ padding.drop (2 ^ (k + point.length) - 2 ^ k) := by
  induction point with
  | nil => intro; simp [eqTableAux]
  | cons coord rest ih =>
    intro k weights padding hlen
    have nextWidth : (expand weights coord).length = 2 ^ (k + 1) := by
      rw [expand_length, hlen, pow_succ, Nat.mul_comm]
    simp only [eqTableAux, eqStep_spec k coord weights padding hlen, List.foldl_cons, List.length_cons]
    rw [← pow_succ]
    change eqTableAux rest (2 ^ (k + 1)) (expand weights coord ++ padding.drop (2 ^ k)) = _
    rw [ih (k + 1) (expand weights coord) (padding.drop (2 ^ k)) nextWidth, List.drop_drop]
    have bound : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + rest.length) := Nat.pow_le_pow_right (by decide) (by omega)
    have index : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [← index]
    rw [pow_succ (2 : Nat) k] at bound ⊢
    congr 2
    omega

theorem eq_table_expand (point : List Fp2) : point.reverse.foldl expand [Fp2.one] = eqTableMsb point := by
  have initial : 2 ^ point.length = 1 + (2 ^ point.length - 1) := by
    have positive : 0 < 2 ^ point.length := Nat.two_pow_pos _
    omega
  unfold eqTableMsb eqTable
  rw [List.length_reverse, initial, List.replicate_add]
  change _ = eqTableAux point.reverse (2 ^ 0) ([Fp2.one] ++ List.replicate (2 ^ point.length - 1) Fp2.one)
  rw [expand_eq_aux _ 0 _ _ (by simp)]
  simp

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) (j : Std.Usize) (h : j.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v j = ok v.val[j.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, run, result⟩ := spec_success (alloc.vec.Vec.index_usize_spec v j h)
  simpa only [result] using run

private theorem scale_loop (weights : Slice field.Fp2) (factor : field.Fp2) (remaining : Nat) :
    ∀ (out : WordVec) (i : Std.Usize), i.val + remaining = weights.length →
      out.length + remaining ≤ Usize.max →
      ∃ result, append_scaled_loop out weights factor i = ok result ∧
        result.length = out.length + remaining ∧
        result.val.map toWord = out.val.map toWord ++ ((values weights).drop i.val).map (·.mul (toWord factor)) := by
  induction remaining with
  | zero =>
    intro out i size _
    have last : ¬ i < weights.len := by change ¬ i.val < weights.length; omega
    have empty : weights.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨out, ?_, by simp, by simp [values, ← List.map_drop, empty]⟩
    unfold append_scaled_loop
    rw [loop]
    simp [append_scaled_loop.body, last]
  | succ remaining ih =>
    intro out i size fits
    have more : i < weights.len := by change i.val < weights.length; omega
    let raw := weights.val[i.val]
    let word := fromWord ((toWord raw).mul (toWord factor))
    have room : out.val.length < Usize.max := by change out.length < Usize.max; omega
    obtain ⟨higher, pushed, pushedVal⟩ := spec_success (alloc.vec.Vec.push_spec out word room)
    obtain ⟨next, inc, nextVal⟩ := next_index i weights.length more weights.length_ineq
    have advance : append_scaled_loop.body weights factor out i = ok (cont (higher, next)) := by
      simp only [append_scaled_loop.body, more, ↓reduceIte, slice_read weights i more, mul_run, bind_ok,
        inc]
      rw [pushed, bind_ok]
    have nextLen : higher.length = out.length + 1 := by
      change higher.val.length = out.val.length + 1
      simp [pushedVal]
    obtain ⟨result, runRest, resultSize, content⟩ := ih higher next (by omega) (by omega)
    refine ⟨result, ?_, by omega, ?_⟩
    · unfold append_scaled_loop
      rw [loop]
      simp only [advance, bind_ok]
      exact runRest
    · have peel : weights.val.drop i.val = raw :: weights.val.drop (i.val + 1) := List.drop_eq_getElem_cons more
      simp [content, pushedVal, word, values, nextVal, ← List.map_drop, peel, List.append_assoc]

private theorem scale_refines (out : WordVec) (weights : Slice field.Fp2) (factor : field.Fp2)
    (fits : out.length + weights.length ≤ Usize.max) :
    ∃ result, append_scaled out weights factor = ok result ∧ result.length = out.length + weights.length ∧
      result.val.map toWord = out.val.map toWord ++ (values weights).map (·.mul (toWord factor)) := by
  simpa [append_scaled] using scale_loop weights factor weights.length out 0#usize (by simp) fits

theorem double_weights_refines (weights : Slice field.Fp2) (coord : field.Fp2)
    (fits : 2 * weights.length ≤ Usize.max) :
    ∃ result, double_weights weights coord = ok result ∧ result.length = 2 * weights.length ∧
      result.val.map toWord = expand (values weights) (toWord coord) := by
  have factor : (2#usize).val = 2 := rfl
  obtain ⟨capacity, mul, capVal⟩ := spec_success (Usize.mul_spec (x := 2#usize) (y := weights.len) (by simpa using fits))
  let empty := alloc.vec.Vec.with_capacity field.Fp2 capacity
  have hEmpty : empty.length = 0 := rfl
  let complement := fromWord (Fp2.one.sub (toWord coord))
  obtain ⟨low, runLow, sizeLow, modelLow⟩ := scale_refines empty weights complement (by omega)
  obtain ⟨result, runHigh, sizeHigh, modelHigh⟩ := scale_refines low weights coord (by omega)
  refine ⟨result, ?_, by omega, ?_⟩
  · unfold double_weights
    change (do
      let n ← 2#usize * weights.len
      let f ← field.Fp2.sub field.Fp2.ONE coord
      let low ← append_scaled (alloc.vec.Vec.with_capacity field.Fp2 n) weights f
      append_scaled low weights coord) = _
    simp only [mul, bind_tc_ok, sub_run, word_one]
    change (do let out ← append_scaled empty weights complement; append_scaled out weights coord) = _
    simp only [runLow, bind_tc_ok, runHigh]
  · have emptyVal : empty.val = [] := rfl
    rw [modelHigh, modelLow]
    simp [emptyVal, expand, complement]

private theorem reverse_weights (challenges : Slice field.Fp2) (remaining : Nat) :
    ∀ (weights : WordVec) (i : Std.Usize), i.val = remaining → i.val ≤ challenges.length →
      weights.length * 2 ^ remaining ≤ Usize.max →
      ∃ out, eval_public_loop0 challenges weights i = ok out ∧
        out.length = weights.length * 2 ^ remaining ∧
        out.val.map toWord = (((values challenges).take remaining).reverse.foldl expand (weights.val.map toWord)) := by
  induction remaining with
  | zero =>
    intro weights i h _ _
    have stop : ¬ i > 0#usize := by change ¬ i.val > 0; omega
    refine ⟨weights, ?_, by simp, by simp⟩
    unfold eval_public_loop0
    rw [loop]
    simp [eval_public_loop0.body, stop]
  | succ remaining ih =>
    intro weights i count bound capacity
    have more : i > 0#usize := by change i.val > 0; omega
    have stepBound : (1#usize).val ≤ i.val := by change 1 ≤ i.val; omega
    obtain ⟨next, dec, nextVal, _⟩ := spec_success (Usize.sub_spec stepBound)
    have one : (1#usize).val = 1 := rfl
    have idx : next.val = remaining := by omega
    have hRead : next.val < challenges.length := by omega
    let coord := challenges.val[next.val]
    have read : Slice.index_usize challenges next = ok coord := slice_read challenges next hRead
    have hcap : 2 * weights.length * 2 ^ remaining ≤ Usize.max := by
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using capacity
    have grow : 2 * weights.length ≤ Usize.max := by
      have hp : 1 ≤ 2 ^ remaining := Nat.succ_le_of_lt (Nat.two_pow_pos _)
      exact (Nat.le_mul_of_pos_right _ hp).trans hcap
    have derefSize : weights.deref.length = weights.length := by
      simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
    obtain ⟨doubled, double, doubleLen, doubleModel⟩ := double_weights_refines weights.deref coord (by simpa [derefSize])
    have lenEq : doubled.length = 2 * weights.length := doubleLen.trans (by rw [derefSize])
    obtain ⟨out, nextRun, outLen, outModel⟩ := ih doubled next idx (by omega) (by rwa [lenEq])
    have run : eval_public_loop0.body challenges weights i = ok (cont (doubled, next)) := by
      simp only [eval_public_loop0.body, more, ↓reduceIte, dec, bind_ok, read, double]
    refine ⟨out, ?_, ?_, ?_⟩
    · unfold eval_public_loop0
      rw [loop]
      simp only [run, bind_ok]
      exact nextRun
    · rw [outLen, lenEq, pow_succ]
      ac_rfl
    · have takeBound : remaining < (values challenges).length := by
        rw [show (values challenges).length = challenges.length by simp [values]]
        omega
      have coordEq : (values challenges)[remaining] = toWord coord := by
        simp only [values, List.getElem_map, coord, idx]
      rw [List.take_succ_eq_append_getElem takeBound, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.foldl_cons, coordEq, outModel, doubleModel]
      simp [values, alloc.vec.Vec.deref]

private theorem dot_refines (xs : Slice field.Fp2) (weights : WordVec) (fits : xs.length = weights.length) :
    eval_public_loop1 xs weights field.Fp2.ZERO 0#usize =
      ok (fromWord (mleSumExt (values xs) (weights.val.map toWord))) := by
  let inputs := (values xs).zip (weights.val.map toWord)
  let step := fun (acc : Fp2) (p : Fp2 × Fp2) => acc.add (p.2.mul p.1)
  let inv := fun (_ : Nat) (raw : field.Fp2) (w : Fp2) => raw = fromWord w
  have len : inputs.length = xs.length := by simp [inputs, values, fits]
  have atEnd (raw i) (h : i.val = inputs.length) : eval_public_loop1.body xs weights raw i = ok (done raw) := by
    have stop : ¬ i < xs.len := by change ¬ i.val < xs.length; omega
    simp [eval_public_loop1.body, stop]
  have advance (raw j w) (hj : j.val < inputs.length) (related : inv j.val raw w) :
      ∃ next k, eval_public_loop1.body xs weights raw j = ok (cont (next, k)) ∧ k.val = j.val + 1 ∧
        inv k.val next (step w inputs[j.val]) := by
    have more : j < xs.len := by change j.val < xs.length; omega
    have wb : j.val < weights.length := by omega
    let weight := weights.val[j.val]
    let x := xs.val[j.val]
    have modelPair : inputs[j.val] = (toWord x, toWord weight) := by
      simp only [inputs, List.getElem_zip, values, List.getElem_map, x, weight]; rfl
    obtain ⟨k, inc, kVal⟩ := next_index j xs.length more xs.length_ineq
    refine ⟨fromWord (step w (toWord x, toWord weight)), k, ?_, kVal, by rw [modelPair]⟩
    change raw = fromWord w at related
    simp only [eval_public_loop1.body, more, ↓reduceIte, vec_read weights j wb, slice_read xs j more,
      mul_run, add_run, bind_ok, related, toWord_fromWord, inc, step, weight, x]
  have initial : inv 0 field.Fp2.ZERO Fp2.zero := by
    unfold inv
    rw [← SlotIrEval.toWord_zero, from_to]
  obtain ⟨out, run, eq⟩ := indexed_loop inputs step (fun (x, i) => eval_public_loop1.body xs weights x i)
    inv atEnd advance inputs.length field.Fp2.ZERO 0#usize Fp2.zero (by simp) initial
  unfold eval_public_loop1
  rw [run]
  all_goals exact congrArg ok (by simpa [inv, step, inputs, mleSumExt] using eq)

theorem eval_public_refines (xs challenges : Slice field.Fp2) (main : Std.Usize)
    (fits : xs.length = 2 ^ main.val) (boundedPoint : main.val ≤ challenges.length) :
    slot_ir_eval.eval_public xs challenges main =
      ok (fromWord (mleSumExt (values xs) (eqTableMsb ((values challenges).take main.val)))) := by
  let empty := alloc.vec.Vec.new field.Fp2
  have room : empty.val.length < Usize.max := by simp [empty]; scalar_tac
  obtain ⟨initial, push, initialVal⟩ := spec_success (alloc.vec.Vec.push_spec empty field.Fp2.ONE room)
  have initialLen : initial.length = 1 := by simp [alloc.vec.Vec.length, initialVal, empty]
  have cap : initial.length * 2 ^ main.val ≤ Usize.max := by rw [initialLen, one_mul, ← fits]; exact xs.length_ineq
  obtain ⟨out, weights, outLen, outModel⟩ := reverse_weights challenges main.val initial main rfl boundedPoint cap
  have geometry : xs.length = out.length := by rw [fits, outLen, initialLen, one_mul]
  have outEq : out.val.map toWord = eqTableMsb ((values challenges).take main.val) := by
    rw [outModel]
    simpa [initialVal, empty, word_one] using eq_table_expand ((values challenges).take main.val)
  unfold slot_ir_eval.eval_public
  rw [push, bind_ok, weights, bind_ok, dot_refines xs out geometry, outEq]

end SlotVerify

#print axioms SlotVerify.eq_table_expand
#print axioms SlotVerify.double_weights_refines
#print axioms SlotVerify.eval_public_refines
