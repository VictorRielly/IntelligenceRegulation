import SlotVerifyField
import ZK60Formal.SlotW16Ir

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 eqFactor eqPointBody)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read indexed_loop add_run mul_run)
open ZK60.Exec.Slot (selW)

theorem selector_refines (challenges : Slice field.Fp2) (main : Std.Usize) (bounds : main.val ≤ challenges.length) :
    slot_ir_eval.selector challenges main = ok (fromWord (selW ((values challenges).drop main.val))) := by
  let step := fun (acc : Fp2) challenge => acc.mul (Fp2.one.sub (toWord challenge))
  let inv := fun (_ : Nat) (native : field.Fp2) (model : Fp2) => native = fromWord model
  have atEnd (acc i) (h : i.val = challenges.length) :
      selector_loop.body challenges acc i = ok (done acc) := by
    have stop : ¬ i < challenges.len := by change ¬ i.val < challenges.length; omega
    simp [selector_loop.body, stop]
  have advance (acc i model) (h : i.val < challenges.length) (related : inv i.val acc model) :
      ∃ next j, selector_loop.body challenges acc i = ok (cont (next, j)) ∧ j.val = i.val + 1 ∧
        inv j.val next (step model challenges.val[i.val]) := by
    have more : i < challenges.len := h
    obtain ⟨j, inc, jVal⟩ := next_index i challenges.length h challenges.length_ineq
    refine ⟨fromWord (step model challenges.val[i.val]), j, ?_, jVal, rfl⟩
    change acc = fromWord model at related
    simp only [selector_loop.body, more, ↓reduceIte, slice_read challenges i h, sub_run, mul_run,
      bind_ok, word_one, toWord_fromWord, related, inc, step]; rfl
  have initial : inv main.val field.Fp2.ONE Fp2.one := by
    unfold inv
    rw [← word_one, from_to]
  obtain ⟨out, run, eq⟩ := indexed_loop challenges.val step (fun (acc, i) => selector_loop.body challenges acc i)
    inv atEnd advance (challenges.length - main.val) field.Fp2.ONE main Fp2.one (by change main.val + (challenges.length - main.val) = challenges.length; omega) initial
  unfold slot_ir_eval.selector selector_loop
  rw [run]
  congr 1
  simpa only [inv, step, selW, values, ← List.map_drop, List.foldl_map] using eq

theorem eq_point_refines (point challenges : Slice field.Fp2) (start : Std.Usize)
    (bounds : start.val + point.length ≤ challenges.length) :
    slot_ir_eval.eq_point point challenges start =
      ok (fromWord (eqPointBody (values point) (((values challenges).drop start.val).take point.length))) := by
  let pairs := (values point).zip (((values challenges).drop start.val).take point.length)
  let step := fun (a : Fp2) (p : Fp2 × Fp2) => a.mul (eqFactor p.1 p.2)
  let inv := fun (_ : Nat) (native : field.Fp2) (model : Fp2) => native = fromWord model
  have pLen : (values point).length = point.length := by simp [values]
  have cLen : (values challenges).length = challenges.length := by simp [values]
  have length : pairs.length = point.length := by
    simp only [pairs, List.length_zip, List.length_take, List.length_drop, pLen, cLen]
    omega
  have atEnd (acc i) (h : i.val = pairs.length) :
      eq_point_loop.body point challenges start acc i = ok (done acc) := by
    have stop : ¬ i < point.len := by change ¬ i.val < point.length; omega
    simp [eq_point_loop.body, stop]
  have advance (acc i model) (h : i.val < pairs.length) (related : inv i.val acc model) :
      ∃ next j, eq_point_loop.body point challenges start acc i = ok (cont (next, j)) ∧
        j.val = i.val + 1 ∧ inv j.val next (step model pairs[i.val]) := by
    have more : i < point.len := by change i.val < point.length; omega
    have bounds' : start.val + i.val < challenges.length := by omega
    have cap : challenges.length ≤ Usize.max := challenges.length_ineq
    obtain ⟨position, add, posVal⟩ := spec_success (Usize.add_spec (x := start) (y := i) (by omega))
    have positionBound : position.val < challenges.length := by omega
    let a := point.val[i.val]
    let b := challenges.val[position.val]
    have foundPair : pairs[i.val] = (toWord a, toWord b) := by
      simp only [pairs, List.getElem_zip, List.getElem_take, List.getElem_drop, values, List.getElem_map,
        a, b, posVal]; rfl
    obtain ⟨j, inc, jVal⟩ := next_index i point.length more point.length_ineq
    refine ⟨fromWord (step model (toWord a, toWord b)), j, ?_, jVal, by rw [foundPair]⟩
    change acc = fromWord model at related
    simp only [eq_point_loop.body, more, ↓reduceIte, slice_read point i more, slice_read challenges position positionBound,
      add, add_run, sub_run, mul_run, bind_ok, related, toWord_fromWord, word_one, inc, step, eqFactor, a, b]
  have initial : inv 0 field.Fp2.ONE Fp2.one := by
    unfold inv
    rw [← word_one, from_to]
  obtain ⟨out, run, eq⟩ := indexed_loop pairs step
    (fun (acc, i) => eq_point_loop.body point challenges start acc i) inv atEnd advance pairs.length
    field.Fp2.ONE 0#usize Fp2.one (by simp) initial
  unfold slot_ir_eval.eq_point eq_point_loop
  rw [run]
  all_goals exact congrArg ok (by simpa [inv, step, pairs, eqPointBody] using eq)

end SlotVerify

#print axioms SlotVerify.selector_refines
#print axioms SlotVerify.eq_point_refines
