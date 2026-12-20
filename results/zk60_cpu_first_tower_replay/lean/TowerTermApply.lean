import TowerTermKey
import TowerTermExpand

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerTerm

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open alloc.vec (Vec)
open ZK60.B6b.TowerExec (vadd)
open SlotIrEval (toWord fromWord toWord_fromWord slice_read next_index spec_success)

private theorem add_constant_refines (dst : Slice field.Fp2) (amount : field.Fp2) :
    ∃ out, merged_terms.add_constant dst amount = ok out ∧ out.length = dst.length ∧
      out.val.map toWord = (dst.val.map toWord).map (fun x => x.add (toWord amount)) := by
  have add (remaining : Nat) : ∀ (state : Slice field.Fp2) (i : Usize), i.val + remaining = state.length →
      ∃ out, merged_terms.add_constant_loop state amount i = ok out ∧ out.length = state.length ∧
        out.val.map toWord = (state.val.take i.val).map toWord ++
          ((state.val.drop i.val).map toWord).map (fun x => x.add (toWord amount)) := by
    induction remaining with
    | zero =>
      intro state i finished
      have inside : ¬ i < state.len := by
        change ¬ i.val < state.length
        omega
      have size : state.val.length = i.val := by
        change i.val + 0 = state.val.length at finished
        omega
      refine ⟨state, ?_, rfl, by simp [List.take_of_length_le size.le, List.drop_eq_nil_of_le size.le]⟩
      unfold merged_terms.add_constant_loop
      rw [loop]
      simp [merged_terms.add_constant_loop.body, inside]
    | succ remaining ih =>
      intro state i count
      have active : i.val < state.length := by omega
      have live : i < state.len := active
      let x := state.val[i.val]
      have read : Slice.index_usize state i = ok x := slice_read state i active
      let value := fromWord ((toWord x).add (toWord amount))
      let updated := state.set i value
      obtain ⟨next, set, contents⟩ := SlotVerify.spec_success (Slice.update_spec state i value active)
      have applied : Slice.update state i value = ok updated := set.trans (congrArg Result.ok contents)
      have val : updated.val = state.val.set i.val value := Slice.set_val_eq _ _ _
      have size : updated.length = state.length := by
        change updated.val.length = state.val.length
        rw [val, List.length_set]
      obtain ⟨j, inc, jVal⟩ := next_index i state.length active state.length_ineq
      obtain ⟨out, tailRun, length, view⟩ := ih updated j (by omega)
      refine ⟨out, ?_, length.trans size, ?_⟩
      · have step : merged_terms.add_constant_loop.body amount state i = ok (cont (updated, j)) := by
          simp only [merged_terms.add_constant_loop.body, live, ↓reduceIte, read, SlotIrEval.add_run,
            ← show value = fromWord ((toWord x).add (toWord amount)) from rfl, applied, inc, bind_ok]
        unfold merged_terms.add_constant_loop
        rw [loop]
        simp only [step, bind_ok]
        exact tailRun
      · have taken : updated.val.take j.val = state.val.take i.val ++ [value] := by
          have inUpdated : i.val < updated.val.length := by
            change i.val < updated.length
            rwa [size]
          have kept : updated.val.take i.val = state.val.take i.val := by
            rw [val, List.take_set_of_le (Nat.le_refl _)]
          have replaced : updated.val[i.val] = value := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem inUpdated, val, List.getElem?_set_self active]
          rw [jVal, List.take_succ_eq_append_getElem inUpdated, kept, replaced]
        have dropped : updated.val.drop j.val = state.val.drop (i.val + 1) := by
          rw [jVal, val, List.drop_set_of_lt (Nat.lt_succ_self _)]
        have former : state.val.drop i.val = x :: state.val.drop (i.val + 1) := List.drop_eq_getElem_cons active
        rw [view, taken, dropped, former]
        simp only [List.map_append, List.map_cons, List.map_nil, value, toWord_fromWord,
          List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨out, run, size, modeled⟩ := add dst.length dst 0#usize (by simp)
  exact ⟨out, run, size, by simpa using modeled⟩

def preparedFits (width : Nat) (t : merged_terms.PreparedTerm) : Prop :=
  t.column.val + t.len.val ≤ width ∧
    match t.point with
    | none => True
    | some p => t.len.val = 2 ^ p.length

private def bodyUpdate (term : WordKey × Fp2) (body : List Fp2) : List Fp2 :=
  match term.1.2.2 with
  | none => body.map fun x => x.add term.2
  | some point => vadd body (expandedWords term.2 point)

def modelApply (weights : List Fp2) (term : WordKey × Fp2) : List Fp2 :=
  let region := weights.slice term.1.1 (term.1.1 + term.1.2.1)
  weights.setSlice! term.1.1 (bodyUpdate term region)

theorem add_term_refines (weights : Slice field.Fp2) (term : merged_terms.PreparedTerm)
    (valid : preparedFits weights.length term) :
    ∃ out, merged_terms.add_term weights term = ok out ∧ out.length = weights.length ∧
      out.val.map toWord = modelApply (weights.val.map toWord) (modelTerm term) := by
  have limit : weights.length ≤ Usize.max := weights.length_ineq
  obtain ⟨endAt, sumRun, endVal⟩ := spec_success
    (Usize.add_spec (x := term.column) (y := term.len) (le_trans valid.1 limit))
  have endValue : endAt.val = term.column.val + term.len.val := endVal
  let range : core.ops.range.Range Usize := ⟨term.column, endAt⟩
  have loc : range.start ≤ range.end := by
    change term.column.val ≤ endAt.val
    omega
  have last : range.end ≤ weights.length := by
    change endAt.val ≤ weights.length
    rw [endValue]
    exact valid.1
  obtain ⟨⟨region, putBack⟩, run, sectionVal, sectionLen, back⟩ := spec_success
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec range weights loc last)
  have exactLength : region.length = term.len.val := by
    change region.length = endAt.val - term.column.val at sectionLen
    omega
  cases point : term.point with
  | none =>
    obtain ⟨updated, addRun, _, changed⟩ := add_constant_refines region term.amount
    refine ⟨putBack updated, ?_, ?_, ?_⟩
    · simp only [merged_terms.add_term, point, sumRun, core.slice.index.Slice.index_mut, bind_ok]
      change (do
        let (s, close) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut range weights
        let updated ← merged_terms.add_constant s term.amount
        ok (close updated)) = _
      simp only [run, bind_tc_ok]
      simp only [addRun, bind_tc_ok]
    · rw [back]
      simp [Slice.length]
    · rw [back, Slice.setSlice!_val, List.map_setSlice!, changed, sectionVal]
      simp [modelApply, modelTerm, modelKey, point, bodyUpdate, range, endValue, List.slice, List.map_drop, List.map_take]
  | some coords =>
    have powSize : region.length = 2 ^ coords.deref.length := by
      rw [exactLength]
      have span := valid.2
      rw [point] at span
      simpa only [Vec.deref, Slice.length, Slice.from_val, Vec.length] using span
    obtain ⟨updated, addRun, _, changed⟩ := expand_point_refines coords.deref region term.amount powSize
    refine ⟨putBack updated, ?_, ?_, ?_⟩
    · simp only [merged_terms.add_term, point, sumRun, core.slice.index.Slice.index_mut, bind_ok]
      change (do
        let (s, close) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut range weights
        let updated ← merged_terms.expand_point s coords.deref term.amount
        ok (close updated)) = _
      simp only [run, bind_tc_ok]
      simp only [addRun, bind_tc_ok]
    · rw [back]
      simp [Slice.length]
    · rw [back, Slice.setSlice!_val, List.map_setSlice!, changed, sectionVal]
      simp [modelApply, modelTerm, modelKey, point, bodyUpdate, range, endValue, List.slice, List.map_drop, List.map_take, Vec.deref]

#print axioms add_term_refines

end TowerTerm
