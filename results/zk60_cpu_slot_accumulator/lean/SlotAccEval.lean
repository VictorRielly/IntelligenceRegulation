import SlotAccWeights

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec
open SlotIrEval (fromWord toWord toWord_fromWord values next_index slice_read indexed_loop mul_run)

private theorem product_refines (xs : Slice field.Fp2) :
    ∃ product, accumulator.eval_weights_loop0 xs field.Fp2.ONE 0#usize = ok product ∧
      toWord product = (values xs).foldl Fp2.mul Fp2.one := by
  let body := fun s : field.Fp2 × Std.Usize => accumulator.eval_weights_loop0.body xs s.1 s.2
  let calcStep := fun product f => Fp2.mul product (toWord f)
  let inv := fun (_ : Nat) w a => toWord w = a
  have finish : ∀ w i, i.val = xs.val.length → body (w, i) = ok (done w) := by
    intro w i hi
    have doneNow : ¬i < xs.len := Nat.not_lt_of_ge hi.ge
    simp only [body, accumulator.eval_weights_loop0.body, doneNow, ↓reduceIte]
  have step : ∀ w i a (hi : i.val < xs.val.length), inv i.val w a →
      ∃ w' k, body (w, i) = ok (cont (w', k)) ∧ k.val = i.val + 1 ∧ inv k.val w' (calcStep a xs.val[i.val]) := by
    intro w i a hi h
    obtain ⟨k, inc, kval⟩ := next_index i xs.length hi xs.length_ineq
    have active : i < xs.len := hi
    refine ⟨fromWord ((toWord w).mul (toWord xs.val[i.val])), k, ?_, kval, ?_⟩
    · simp only [body, accumulator.eval_weights_loop0.body, active, ↓reduceIte, slice_read xs i hi, mul_run, inc, bind_ok]
      rfl
    · simp only [inv, calcStep, toWord_fromWord, h]
      rfl
  obtain ⟨product, run, eq⟩ := indexed_loop xs.val calcStep body inv finish step
    xs.length field.Fp2.ONE 0#usize Fp2.one (by simp) word_one
  refine ⟨product, run, ?_⟩
  simpa only [inv, values, UScalar.ofNatCore_val_eq, List.drop_zero, List.foldl_map, calcStep] using eq

private theorem powers_length (word : Fp2) (n : Nat) (start : Fp2) :
    (Cfs.powers word n start).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [Cfs.powers, List.length_cons, ih]

private theorem powers_refines (xs : Slice field.Fp2) (degree j : Std.Usize) (hj : j.val < xs.length) :
    ∀ (remaining : Nat) (e : Std.Usize) (powers : Vec field.Fp2) (power : field.Fp2),
      e.val + remaining = degree.val → powers.length + remaining ≤ Usize.max →
      ∃ out, accumulator.eval_weights_loop1_loop0 xs degree powers j power e = ok out ∧
        out.val.map toWord = powers.val.map toWord ++ Cfs.powers (toWord xs.val[j.val]) remaining (toWord power) := by
  intro remaining
  induction remaining with
  | zero =>
    intro e powers power size _
    have stop : ¬e < degree := by change ¬e.val < degree.val; omega
    refine ⟨powers, ?_, by simp [Cfs.powers]⟩
    unfold accumulator.eval_weights_loop1_loop0
    rw [loop]
    simp only [accumulator.eval_weights_loop1_loop0.body, stop, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro e powers power size fits
    have more : e.val < degree.val := by omega
    have limit : degree.val ≤ Usize.max := by scalar_tac
    let nextPower := fromWord ((toWord power).mul (toWord xs.val[j.val]))
    obtain ⟨next, indexRun, nextValue⟩ := next_index e degree.val more limit
    obtain ⟨out, pushRun, outValue⟩ := push powers nextPower (by omega)
    have outLength : out.length = powers.length + 1 := by
      simp only [alloc.vec.Vec.length, outValue, List.length_append, List.length_singleton]
    obtain ⟨result, run, contents⟩ := ih next out nextPower (by omega) (by omega)
    have advance : accumulator.eval_weights_loop1_loop0.body xs degree j powers power e =
        ok (cont (out, nextPower, next)) := by
      have active : e < degree := more
      simp only [accumulator.eval_weights_loop1_loop0.body, active, ↓reduceIte, slice_read xs j hj, mul_run, bind_ok]
      change (do let added ← alloc.vec.Vec.push powers nextPower; let idx ← e + 1#usize
                 ok (cont (added, nextPower, idx))) = _
      simp only [pushRun, indexRun, bind_tc_ok]
    refine ⟨result, ?_, ?_⟩
    · unfold accumulator.eval_weights_loop1_loop0
      rw [loop]
      simp only [advance, bind_ok]
      exact run
    · simp only [contents, outValue, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, Cfs.powers, nextPower, toWord_fromWord]

private theorem allPowers_refines (xs : Slice field.Fp2) (degree : Std.Usize) :
    ∀ (remaining : Nat) (j : Std.Usize) (out : Vec field.Fp2), j.val + remaining = xs.length →
      out.length + remaining * degree.val ≤ Usize.max →
      ∃ result, accumulator.eval_weights_loop1 xs degree out j = ok result ∧
        result.val.map toWord = out.val.map toWord ++
          ((values xs).drop j.val).flatMap (fun r => Cfs.powers r degree.val Fp2.one) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j out size _
    have stop : ¬j < xs.len := by change ¬j.val < xs.length; omega
    have empty : (values xs).drop j.val = [] := List.drop_eq_nil_of_le (by simpa [values] using size.ge)
    refine ⟨out, ?_, by simp [empty]⟩
    unfold accumulator.eval_weights_loop1
    rw [loop]
    simp only [accumulator.eval_weights_loop1.body, stop, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro j out size fits
    have hj : j.val < xs.length := by omega
    have bound : out.length + degree.val ≤ Usize.max := by rw [Nat.succ_mul] at fits; omega
    obtain ⟨more, moreRun, moreValues⟩ := powers_refines xs degree j hj degree.val 0#usize out field.Fp2.ONE (by simp) bound
    have moreSize : more.length = out.length + degree.val := by
      have h := congrArg List.length moreValues
      simpa only [alloc.vec.Vec.length, List.length_map, List.length_append, powers_length] using h
    obtain ⟨next, indexRun, indexValue⟩ := next_index j xs.length hj xs.length_ineq
    obtain ⟨result, run, contents⟩ := ih next more (by omega) (by rw [moreSize, Nat.succ_mul] at *; omega)
    have advance : accumulator.eval_weights_loop1.body xs degree out j = ok (cont (more, next)) := by
      have active : j < xs.len := hj
      simp only [accumulator.eval_weights_loop1.body, active, ↓reduceIte, moreRun, indexRun, bind_ok]
    refine ⟨result, ?_, ?_⟩
    · unfold accumulator.eval_weights_loop1
      rw [loop]
      simp only [advance, bind_ok]
      exact run
    · have peel : xs.val.drop j.val = xs.val[j.val] :: xs.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hj
      simp only [contents, moreValues, indexValue, word_one, values, ← List.map_drop, peel, List.map_cons,
        List.flatMap_cons, List.append_assoc]

theorem eval_weights_refines (xs : Slice field.Fp2) (degree : Std.Usize)
    (fits : xs.length * degree.val + 2 ≤ Usize.max) :
    ∃ out, accumulator.eval_weights xs degree = ok out ∧ out.val.map toWord = Cfs.evalWeights (values xs) degree.val := by
  obtain ⟨product, productRun, productWord⟩ := product_refines xs
  let empty := alloc.vec.Vec.new field.Fp2
  obtain ⟨first, firstRun, firstValue⟩ := push empty field.Fp2.ONE (by change 0 < Usize.max; scalar_tac)
  have firstLength : first.length = 1 := by simp [alloc.vec.Vec.length, firstValue, empty]
  obtain ⟨both, bothRun, bothValue⟩ := push first product (by rw [firstLength]; scalar_tac)
  have bothLength : both.length = 2 := by simp [alloc.vec.Vec.length, bothValue, firstValue, empty]
  obtain ⟨out, outRun, outValue⟩ := allPowers_refines xs degree xs.length 0#usize both (by simp) (by
    rw [bothLength]
    omega)
  refine ⟨out, ?_, ?_⟩
  · have initial : empty = alloc.vec.Vec.new field.Fp2 := rfl
    simp only [accumulator.eval_weights, productRun, ← initial, firstRun, bothRun, bind_ok, outRun]
  · have initial : empty.val = [] := rfl
    simp only [outValue, bothValue, firstValue, initial, List.nil_append, List.map_cons,
      List.map_nil, word_one, productWord, Cfs.evalWeights, UScalar.ofNatCore_val_eq, List.drop_zero, List.singleton_append]
    rfl

end SlotVerify.Accumulate
