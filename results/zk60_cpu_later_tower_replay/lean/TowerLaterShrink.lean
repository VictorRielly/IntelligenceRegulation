import TowerFoldRound

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 690000

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (shrink)
open SlotIrEval (toWord fromWord toWord_fromWord slice_read next_index spec_success)
open alloc.vec (Vec)

/-- The native coefficient update reads the two aligned halves and keeps the lower half. -/
theorem shrink_refines (values : Slice field.Fp2) (x : field.Fp2) :
    ∃ out, later_rung.shrink values x = ok out ∧ out.length = values.length / 2 ∧
      out.val.map toWord = shrink (values.val.map toWord) (toWord x) := by
  let modeled := shrink (values.val.map toWord) (toWord x)
  obtain ⟨half, halfRun, halfValue⟩ := spec_success (Usize.div_spec values.len (y := 2#usize) (by decide))
  have halfSize : half.val = values.length / 2 := halfValue
  have whole : values.length ≤ Usize.max := values.length_ineq
  have modelSize : modeled.length = half.val := by
    unfold modeled shrink
    simp only [List.length_zipWith, List.length_take, List.length_drop, List.length_map]
    change min (min (values.length / 2) values.length) (values.length - values.length / 2) = half.val
    rw [halfSize, Nat.min_eq_left (by omega : values.length / 2 ≤ values.length),
      Nat.min_eq_left (by omega : values.length / 2 ≤ values.length - values.length / 2)]
  have project (remaining : Nat) : ∀ (projected : Vec field.Fp2) (i : Usize), i.val + remaining = half.val →
      projected.val.map toWord = modeled.take i.val →
      ∃ out, later_rung.shrink_loop values x half projected i = ok out ∧ out.val.map toWord = modeled := by
    induction remaining with
    | zero =>
      intro projected i finished view
      have stop : ¬ i < half := by change ¬ i.val < half.val; omega
      have done : modeled.length ≤ i.val := by omega
      refine ⟨projected, ?_, by simpa only [List.take_of_length_le done] using view⟩
      unfold later_rung.shrink_loop
      rw [loop]
      simp [later_rung.shrink_loop.body, stop]
    | succ remaining ih =>
      intro projected i room view
      have active : i.val < half.val := by omega
      have live : i < half := active
      have lower : i.val < values.length := by omega
      let low := values.val[i.val]
      have readLow : Slice.index_usize values i = ok low := slice_read values i lower
      have addFits : half.val + i.val ≤ Usize.max := by omega
      obtain ⟨atHigh, sum, sumValue⟩ := spec_success (Usize.add_spec (x := half) (y := i) addFits)
      have upper : atHigh.val < values.length := by omega
      let high := values.val[atHigh.val]
      have readHigh : Slice.index_usize values atHigh = ok high := slice_read values atHigh upper
      let result := fromWord ((toWord low).add ((toWord x).mul ((toWord high).sub (toWord low))))
      have taken : i.val < modeled.length := by omega
      have correct : modeled[i.val] = toWord result := by
        have shaped : modeled =
            List.zipWith (fun l r => l.add ((toWord x).mul (r.sub l)))
              ((values.val.map toWord).take half.val) ((values.val.map toWord).drop half.val) := by
          unfold modeled shrink
          rw [List.length_map, ← halfSize]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem taken, shaped, List.getElem?_zipWith,
          List.getElem?_take_of_lt active, List.getElem?_drop, ← sumValue,
          List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem lower, List.getElem?_eq_getElem upper]
        simp [result, low, high, toWord_fromWord]
      have outLength : projected.length = i.val := by
        have eq := congrArg List.length view
        simpa only [List.length_map, Vec.length, List.length_take, modelSize, Nat.min_eq_left active.le] using eq
      have more : projected.length < Usize.max := by omega
      obtain ⟨extended, pushed, contents⟩ := spec_success (Vec.push_spec projected result more)
      obtain ⟨j, inc, jVal⟩ := next_index i half.val active (by omega)
      have nextView : extended.val.map toWord = modeled.take j.val := by
        rw [contents, List.map_append, view, List.map_singleton, jVal,
          List.take_succ_eq_append_getElem taken, correct]
      obtain ⟨out, ran, looking⟩ := ih extended j (by omega) nextView
      refine ⟨out, ?_, looking⟩
      have step : later_rung.shrink_loop.body values x half projected i = ok (cont (extended, j)) := by
        simp only [later_rung.shrink_loop.body, live, ↓reduceIte, readLow, sum, readHigh,
          SlotVerify.sub_run, SlotIrEval.mul_run, SlotIrEval.add_run, toWord_fromWord, bind_ok,
          inc]
        change (do let next ← Vec.push projected result; ok (cont (next, j))) = _
        simp only [pushed, bind_tc_ok]
      unfold later_rung.shrink_loop
      rw [loop]
      simp only [step, bind_ok]
      exact ran
  let empty := Vec.with_capacity field.Fp2 half
  obtain ⟨out, ran, view⟩ := project half.val empty 0#usize (by simp) rfl
  refine ⟨out, ?_, ?_, view⟩
  · simp only [later_rung.shrink, halfRun, bind_ok]
    exact ran
  · simpa only [List.length_map, Vec.length, modelSize, halfSize] using congrArg List.length view

#print axioms shrink_refines

end TowerLater
