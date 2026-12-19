import OrderedCpuChecks.Funs

namespace OrderedCpuChecks

open Aeneas Aeneas.Std Result ControlFlow ordered_cpu_checks

/-- Independent outcomes in index order, retaining the first error. -/
def orderedSpec {T E : Type} (check : Nat → Except E T) :
    Nat → Nat → List T → Except E (List T)
  | 0, _, prefixValues => .ok prefixValues
  | count + 1, index, prefixValues =>
    match check index with
    | .error err => .error err
    | .ok value => orderedSpec check count (index + 1) (prefixValues ++ [value])

private def observe {T E A : Type} (f : T → A) : core.result.Result T E → Except E A
  | .Ok value => .ok (f value)
  | .Err err => .error err

private theorem spec_success {α : Type _} {r : Result α} {post : α → Prop}
    (h : WP.spec r post) : ∃ value, r = ok value ∧ post value := by
  cases r <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

private theorem ordered_loop_result {T E F : Type}
    (call : core.ops.function.Fn F Std.Usize (core.result.Result T E))
    (body : F) (count : Std.Usize) (check : Nat → Except E T)
    (bodySpec : ∀ i : Std.Usize, i.val < count.val → ∃ r,
      call.call body i = ok r ∧ observe id r = check i.val)
    (remaining : Nat) :
    ∀ (i : Std.Usize) (values : alloc.vec.Vec T),
    i.val + remaining = count.val → values.val.length = i.val →
    ∃ r, proposed_ordered_checks_loop call count body values i = ok r ∧
      observe (fun out => out.val) r = orderedSpec check remaining i.val values.val := by
  induction remaining with
  | zero =>
    intro i values hCount _
    have atEnd : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨.Ok values, ?_, rfl⟩
    unfold proposed_ordered_checks_loop
    rw [loop]
    simp [proposed_ordered_checks_loop.body, atEnd]
  | succ remaining ih =>
    intro i values hCount hLength
    have indexBound : i.val < count.val := by omega
    have hasNext : i < count := indexBound
    have bound : count.val ≤ Usize.max := by scalar_tac
    obtain ⟨item, runCheck, specCheck⟩ := bodySpec i indexBound
    cases item with
    | Err err =>
      refine ⟨.Err err, ?_, ?_⟩
      · unfold proposed_ordered_checks_loop
        rw [loop]
        simp [proposed_ordered_checks_loop.body, hasNext, runCheck,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [orderedSpec, ← specCheck]
        rfl
    | Ok item =>
      obtain ⟨pushed, runPush, pushedValues⟩ := spec_success
        (alloc.vec.Vec.push_spec values item (by omega))
      have stepBound : i.val + (1#usize).val ≤ Usize.max := by
        change i.val + 1 ≤ Usize.max
        omega
      obtain ⟨next, runAdd, nextVal⟩ := spec_success (Usize.add_spec stepBound)
      change next.val = i.val + 1 at nextVal
      have pushedLength : pushed.val.length = next.val := by
        simp [pushedValues, nextVal, hLength]
      obtain ⟨r, runRest, specRest⟩ := ih next pushed (by omega) pushedLength
      refine ⟨r, ?_, ?_⟩
      · unfold proposed_ordered_checks_loop
        rw [loop]
        simp [proposed_ordered_checks_loop.body, hasNext, runCheck,
          core.result.Result.Insts.CoreOpsTry.branch, runPush, runAdd]
        exact runRest
      · rw [orderedSpec, ← specCheck]
        simpa [observe, pushedValues, nextVal] using specRest

private theorem ordered_result {T E F : Type}
    (call : core.ops.function.Fn F Std.Usize (core.result.Result T E))
    (body : F) (count : Std.Usize) (check : Nat → Except E T)
    (bodySpec : ∀ i : Std.Usize, i.val < count.val → ∃ r,
      call.call body i = ok r ∧ observe id r = check i.val) :
    ∃ r, proposed_ordered_checks call count body = ok r ∧
      observe (fun out => out.val) r = orderedSpec check count.val 0 [] := by
  obtain ⟨r, run, agrees⟩ := ordered_loop_result call body count check bodySpec count.val
    0#usize (alloc.vec.Vec.new T) (by simp) (by rfl)
  exact ⟨r, run, agrees⟩

/-- For an independent callback with a specified result at each in-range index,
    the proposed scheduler returns the ordered values or the first error. -/
theorem proposed_ordered_checks_refines {T E F : Type}
    (call : core.ops.function.Fn F Std.Usize (core.result.Result T E))
    (body : F) (count : Std.Usize) (check : Nat → Except E T)
    (bodySpec : ∀ i : Std.Usize, i.val < count.val → ∃ r,
      call.call body i = ok r ∧ observe id r = check i.val) :
    (do
      let r ← proposed_ordered_checks call count body
      ok (observe (fun out => out.val) r)) =
      ok (orderedSpec check count.val 0 []) := by
  obtain ⟨r, run, agrees⟩ := ordered_result call body count check bodySpec
  simp [run, agrees]

private def ordinalAt (positions opened : Slice Std.Usize) (index : Nat) :
    Except OrdinalError Unit :=
  if positions.val[index]? = opened.val[index]? then .ok () else .error .Authentication

def baseOrdinalsSpec (positions opened : Slice Std.Usize) : Except OrdinalError Unit :=
  if positions.length = opened.length then
    (orderedSpec (ordinalAt positions opened) positions.length 0 []).map (fun _ => ())
  else .error .Geometry

private abbrev ordinalCheck :=
  proposed_base_ordinals.closure.Insts.CoreOpsFunctionFnTupleUsizeResultTupleOrdinalError

private theorem ordinal_at (positions opened : Slice Std.Usize) (lengthEq : positions.length = opened.length)
    (i : Std.Usize) (within : i.val < (Slice.len positions).val) :
    ∃ r, ordinalCheck.call (positions, opened) i = ok r ∧
      observe id r = ordinalAt positions opened i.val := by
  have inPositions : i.val < positions.length := by simpa using within
  have inOpened : i.val < opened.length := by rwa [← lengthEq]
  obtain ⟨atPos, readPos, valuePos⟩ := spec_success (Slice.index_usize_spec positions i inPositions)
  obtain ⟨atOpened, readOpened, valueOpened⟩ :=
    spec_success (Slice.index_usize_spec opened i inOpened)
  have step : ordinalCheck.call (positions, opened) i =
      ok (if atPos = atOpened then .Ok () else .Err .Authentication) := by
    by_cases same : atPos = atOpened
    · simp [proposed_base_ordinals.closure.Insts.CoreOpsFunctionFnTupleUsizeResultTupleOrdinalError.call,
        readPos, readOpened, same]
    · have distinct : atPos.val ≠ atOpened.val := fun h => same ((UScalar.eq_equiv _ _).mpr h)
      simp [proposed_base_ordinals.closure.Insts.CoreOpsFunctionFnTupleUsizeResultTupleOrdinalError.call,
        readPos, readOpened, same, distinct]
  refine ⟨_, step, ?_⟩
  rw [valuePos, valueOpened]
  simp only [ordinalAt, List.getElem?_eq_getElem inPositions, List.getElem?_eq_getElem inOpened,
    Option.some.injEq]
  split <;> rfl

/-- Models only the live BASE length and ordinal checks, with both refusals. -/
theorem proposed_base_ordinals_refines (positions opened : Slice Std.Usize) :
    (do
      let r ← proposed_base_ordinals positions opened
      ok (observe id r)) = ok (baseOrdinalsSpec positions opened) := by
  by_cases lengthEq : positions.length = opened.length
  · have sameLength : Slice.len positions = Slice.len opened := by
      simpa only [UScalar.eq_equiv, Slice.len_val] using lengthEq
    obtain ⟨r, run, agrees⟩ := ordered_result ordinalCheck (positions, opened)
      (Slice.len positions) (ordinalAt positions opened) (ordinal_at positions opened lengthEq)
    have specEq : orderedSpec (ordinalAt positions opened) positions.length 0 [] =
        observe (fun out => out.val) r := by simpa only [Slice.len_val] using agrees.symm
    have noMismatch : (Slice.len positions != Slice.len opened) = false := by
      rw [sameLength]
      simp
    rw [proposed_base_ordinals]
    simp only [noMismatch, Bool.false_eq_true, ↓reduceIte]
    rw [run, baseOrdinalsSpec, ite_eq_left lengthEq, specEq]
    cases r <;>
      simp [observe, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Except.map]
  · have distinctLength : Slice.len positions ≠ Slice.len opened := by
      simpa only [ne_eq, UScalar.eq_equiv, Slice.len_val] using lengthEq
    simp [proposed_base_ordinals, distinctLength, baseOrdinalsSpec, lengthEq, observe]

#print axioms proposed_ordered_checks_refines
#print axioms proposed_base_ordinals_refines

end OrderedCpuChecks
