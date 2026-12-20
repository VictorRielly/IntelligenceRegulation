import BlockFixedChecks.Funs
import FixedModel

set_option autoImplicit false
set_option Elab.async false

namespace BlockChecks.Native

open Aeneas Aeneas.Std Result ControlFlow block_fixed_checks

def reason : CheckError → Reason
  | .Revision => .revision
  | .Parameters => .parameters
  | .CompactMissing => .compactMissing
  | .LegacyOpening => .legacyOpening
  | .MaskPath i => .maskPath i.val
  | .Tower => .tower
  | .FunctionalCount => .functionalCount
  | .LeftoverClaims => .leftoverClaims
  | .Trailer => .trailer

def outcome : core.result.Result Unit CheckError → Except Reason Unit
  | .Ok _ => .ok ()
  | .Err e => .error (reason e)

private theorem spec_success {α : Type} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem next_index (i : Usize) (n : Nat) (inside : i.val < n) (bound : n ≤ Usize.max) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  exact spec_success (Usize.add_spec (by change i.val + 1 ≤ Usize.max; omega))

private theorem slice_read {α : Type} (s : Slice α) (i : Usize) (inside : i.val < s.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨value, ran, eq⟩ := spec_success (Slice.index_usize_spec s i inside)
  simpa [eq] using ran

private theorem paths_stopped (depth : Usize) (paths : Slice Usize) (i : Usize) (e : CheckError) :
    paths_depth_loop depth paths i (.Err e) = ok (.Err e) := by
  rw [paths_depth_loop, loop]
  by_cases h : i < Slice.len paths <;>
    simp [paths_depth_loop.body, h, core.result.Result.is_ok]

private theorem paths_from (depth : Usize) (paths : Slice Usize) (i : Usize) (left : Nat)
    (size : i.val + left = paths.val.length) :
    ∃ r, paths_depth_loop depth paths i (.Ok ()) = ok r ∧
      outcome r = pathCheck depth.val i.val ((paths.val.drop i.val).map UScalar.val) := by
  induction left generalizing i with
  | zero =>
    have atEnd : i.val = paths.val.length := by omega
    have stop : ¬ i < Slice.len paths := by change ¬ i.val < (Slice.len paths).val; simp [atEnd]
    refine ⟨.Ok (), ?_, ?_⟩
    · rw [paths_depth_loop, loop]; simp [paths_depth_loop.body, stop]
    · simp [outcome, atEnd, pathCheck]
  | succ left ih =>
    have inside : i.val < paths.val.length := by omega
    have more : i < Slice.len paths := by change i.val < (Slice.len paths).val; simpa using inside
    obtain ⟨next, moved, nextVal⟩ := next_index i paths.val.length inside paths.length_ineq
    have tail : paths.val.drop i.val = paths.val[i.val]'inside :: paths.val.drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons inside]
    by_cases same : paths.val[i.val]'inside = depth
    · have hb : (paths.val[i.val]'inside != depth) = false := by simp [same]
      obtain ⟨r, ran, view⟩ := ih next (by omega)
      refine ⟨r, ?_, ?_⟩
      · have step : paths_depth_loop.body depth paths i (.Ok ()) = ok (cont (next, .Ok ())) := by
          simp only [paths_depth_loop.body, more, ite_true, core.result.Result.is_ok, bind_ok,
            slice_read paths i inside, moved]
          rw [hb]
          simp only [Bool.false_eq_true, ite_false, bind_ok]
        rw [paths_depth_loop, loop]
        simp only [step, bind_ok]
        exact ran
      · simpa [tail, pathCheck, same, nextVal] using view
    · have different : (paths.val[i.val]'inside).val ≠ depth.val := by
        intro eq; exact same (UScalar.eq_of_val_eq eq)
      have hb : (paths.val[i.val]'inside != depth) = true := bne_iff_ne.mpr same
      refine ⟨.Err (.MaskPath i), ?_, ?_⟩
      · have step : paths_depth_loop.body depth paths i (.Ok ()) = ok (cont (next, .Err (.MaskPath i))) := by
          simp only [paths_depth_loop.body, more, ite_true, core.result.Result.is_ok, bind_ok,
            slice_read paths i inside, moved]
          rw [hb]
          simp only [ite_true, bind_ok]
        rw [paths_depth_loop, loop]
        simp only [step, bind_ok]
        exact paths_stopped depth paths next (.MaskPath i)
      · simp [outcome, reason, tail, pathCheck, different]

theorem paths_run (depth : Usize) (paths : Slice Usize) :
    ∃ r, paths_depth depth paths = ok r ∧ outcome r = pathCheck depth.val 0 (paths.val.map UScalar.val) := by
  simpa [paths_depth] using paths_from depth paths 0#usize paths.val.length (by simp)

theorem legacy_run (o : OpeningLengths) :
    legacy_empty o = ok (decide (o.groups.val = 0 ∧ o.proximity.val = 0 ∧ o.columns.val = 0)) := by
  have zero (x : Usize) : x = 0#usize ↔ x.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  simp only [legacy_empty, zero]
  split <;> simp_all
  split <;> simp_all

def legacyFlag (o : OpeningLengths) : Bool :=
  decide (o.groups.val = 0 ∧ o.proximity.val = 0 ∧ o.columns.val = 0)

theorem entry_run (revision parameters compact tower : Bool) (a h : OpeningLengths)
    (depth : Usize) (paths : Slice Usize) :
    ∃ r, entry revision parameters compact a h depth paths tower = ok r ∧
      outcome r = entryCheck revision parameters compact (legacyFlag a && legacyFlag h) tower
        depth.val (paths.val.map UScalar.val) := by
  obtain ⟨p, ran, view⟩ := paths_run depth paths
  have ar : legacy_empty a = ok (legacyFlag a) := legacy_run a
  have hr : legacy_empty h = ok (legacyFlag h) := legacy_run h
  cases revision <;> cases parameters <;> cases compact <;>
    simp [entry, entryCheck, outcome, reason, ar, hr, ran]
  cases ha : legacyFlag a <;> cases hh : legacyFlag h <;>
    simp
  cases p with
  | Ok u =>
    cases u
    cases tower <;> simp [← view, outcome, core.result.Result.Insts.CoreOpsTry.branch]
  | Err e =>
    simp [← view, outcome, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, reason]

private theorem array_read (a : Array U8 32#usize) (i : Usize) (inside : i.val < a.length) :
    Array.index_usize a i = ok a.val[i.val] := by
  obtain ⟨value, ran, eq⟩ := spec_success (Array.index_usize_spec a i inside)
  simpa [eq] using ran

private theorem digest_stopped (a b : Array U8 32#usize) (i : Usize) :
    digest_eq_loop a b i false = ok false := by
  rw [digest_eq_loop, loop]
  by_cases h : i < 32#usize <;> simp [digest_eq_loop.body, h]

private theorem digest_from (a b : Array U8 32#usize) (i : Usize) (left : Nat)
    (size : i.val + left = 32) :
    digest_eq_loop a b i true = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  have lenA : a.val.length = 32 := a.property
  have lenB : b.val.length = 32 := b.property
  induction left generalizing i with
  | zero =>
    have endAt : i.val = 32 := by omega
    have stop : ¬ i < 32#usize := by change ¬ i.val < 32; omega
    rw [digest_eq_loop, loop]
    simp [digest_eq_loop.body, stop, endAt, lenA, lenB]
  | succ left ih =>
    have inside : i.val < 32 := by omega
    have more : i < 32#usize := inside
    have ia : i.val < a.val.length := by omega
    have ib : i.val < b.val.length := by omega
    have bound : 32 ≤ Usize.max := by scalar_tac
    obtain ⟨next, moved, nextVal⟩ := next_index i 32 inside bound
    have tailA : a.val.drop i.val = a.val[i.val] :: a.val.drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons ia]
    have tailB : b.val.drop i.val = b.val[i.val] :: b.val.drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons ib]
    have step : digest_eq_loop.body a b i true = ok (cont (next, decide (a.val[i.val] = b.val[i.val]))) := by
      simp [digest_eq_loop.body, more, array_read a i ia, array_read b i ib, moved]
    rw [digest_eq_loop, loop]
    simp only [step, bind_ok]
    by_cases same : a.val[i.val] = b.val[i.val]
    · simpa [same, tailA, tailB, digest_eq_loop] using ih next (by omega)
    · simpa [same, tailA, tailB, digest_eq_loop] using digest_stopped a b next

theorem digest_run (a b : Array U8 32#usize) :
    digest_eq a b = ok (decide (a.val = b.val)) := by
  simpa [digest_eq] using digest_from a b 0#usize 32 (by simp)

theorem count_run (fs host expected : Usize) :
    ∃ r, functional_count fs host expected = ok r ∧
      outcome r = countCheck fs.val host.val expected.val := by
  by_cases tooMany : fs > expected
  · refine ⟨.Err .FunctionalCount, by simp [functional_count, tooMany], ?_⟩
    have bad : fs.val + host.val ≠ expected.val := by change fs.val > expected.val at tooMany; omega
    simp [outcome, reason, countCheck, bad]
  · have fits : fs.val ≤ expected.val := by change ¬ fs.val > expected.val at tooMany; omega
    obtain ⟨remaining, subRun, remainingVal⟩ := spec_success (Usize.sub_spec fits)
    by_cases same : host = remaining
    · refine ⟨.Ok (), ?_, ?_⟩
      · simp [functional_count, tooMany, subRun, same]
      · have exactCount : fs.val + host.val = expected.val := by rw [same]; omega
        simp [outcome, countCheck, exactCount]
    · refine ⟨.Err .FunctionalCount, ?_, ?_⟩
      · have different : host.val ≠ remaining.val := by intro h; exact same (UScalar.eq_of_val_eq h)
        simp [functional_count, tooMany, subRun, different]
      · have bad : fs.val + host.val ≠ expected.val := by
          intro exactCount
          apply same
          apply UScalar.eq_of_val_eq
          omega
        simp [outcome, reason, countCheck, bad]

theorem finish_run (ic oc : Usize) (a b : Array U8 32#usize) :
    ∃ r, finish ic oc a b = ok r ∧ outcome r = finishCheck ic.val oc.val a.val b.val := by
  have zero (x : Usize) : x = 0#usize ↔ x.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  by_cases hi : ic = 0#usize
  · by_cases ho : oc = 0#usize
    · by_cases he : a.val = b.val
      · refine ⟨.Ok (), ?_, ?_⟩ <;> simp [finish, digest_run, hi, ho, he, outcome, finishCheck]
      · refine ⟨.Err .Trailer, ?_, ?_⟩ <;> simp [finish, digest_run, hi, ho, he, outcome, reason, finishCheck]
    · refine ⟨.Err .LeftoverClaims, ?_, ?_⟩ <;>
        simp [finish, hi, ho, outcome, reason, finishCheck, (zero oc).not.mp ho]
  · refine ⟨.Err .LeftoverClaims, ?_, ?_⟩ <;>
      simp [finish, hi, outcome, reason, finishCheck, (zero ic).not.mp hi]

end BlockChecks.Native

#print axioms BlockChecks.Native.paths_run
#print axioms BlockChecks.Native.legacy_run
#print axioms BlockChecks.Native.entry_run
#print axioms BlockChecks.Native.digest_run
#print axioms BlockChecks.Native.count_run
#print axioms BlockChecks.Native.finish_run
