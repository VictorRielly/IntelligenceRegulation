import SlotVerifyBytes

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace ClaimBind

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open alloc.vec (Vec)

private theorem collect_items {α β : Type} (source : List α) (size : source.length ≤ Usize.max)
    (adapt : α → β)
    (body : Vec β × Usize → Result (ControlFlow (Vec β × Usize) (Vec β)))
    (doneAt : ∀ (out : Vec β) (i : Usize), i.val = source.length → body (out, i) = ok (done out))
    (nextAt : ∀ (out : Vec β) (i : Usize) (live : i.val < source.length)
      (updated : Vec β) (newIndex : Usize),
      Vec.push out (adapt source[i.val]) = ok updated → i + 1#usize = ok newIndex →
      body (out, i) = ok (cont (updated, newIndex))) (empty : Vec β) (vacant : empty.val = []) :
    ∃ out, loop body (empty, 0#usize) = ok out ∧ out.val = source.map adapt := by
  have go (remain : Nat) : ∀ (out : Vec β) (i : Usize), i.val + remain = source.length →
      out.length = i.val → ∃ result, loop body (out, i) = ok result ∧
        result.val = out.val ++ (source.drop i.val).map adapt := by
    induction remain with
    | zero =>
      intro out i ended _
      have last : i.val = source.length := by omega
      refine ⟨out, ?_, ?_⟩
      · rw [loop, doneAt out i last, bind_ok]
      · simp only [last, List.drop_length, List.map_nil, List.append_nil]
    | succ remain ih =>
      intro out i live length
      have inside : i.val < source.length := by omega
      have room : out.length < Usize.max := by omega
      obtain ⟨updated, wrote, wroteValues⟩ :=
        SlotVerify.spec_success (Vec.push_spec out (adapt source[i.val]) room)
      have incrementFits : i.val + (1#usize).val ≤ Usize.max := by change i.val + 1 ≤ Usize.max; omega
      obtain ⟨index, advance, indexVal⟩ := SlotVerify.spec_success (Usize.add_spec incrementFits)
      have nextVal : index.val = i.val + 1 := indexVal
      have updatedLength : updated.length = index.val := by
        change updated.val.length = index.val
        rw [wroteValues, List.length_append, nextVal]
        exact congrArg (· + 1) length
      obtain ⟨result, continued, values⟩ := ih updated index (by omega) updatedLength
      refine ⟨result, ?_, ?_⟩
      · rw [loop, nextAt out i inside updated index wrote advance, bind_ok]
        exact continued
      · rw [values, wroteValues, nextVal, List.drop_eq_getElem_cons inside, List.map_cons,
          List.append_assoc, List.singleton_append]
  have emptyLength : empty.length = (0#usize).val := by
    change empty.val.length = 0
    rw [vacant]
    rfl
  obtain ⟨out, ran, values⟩ := go source.length empty 0#usize (by simp) emptyLength
  refine ⟨out, ran, ?_⟩
  simpa only [vacant, show (0#usize).val = 0 from rfl, List.nil_append, List.drop_zero] using values

theorem native_claim_values (claims : Slice batch_claims.SourceClaim) :
    ∃ out, batch_claims.values claims = ok out ∧ out.val = claims.val.map batch_claims.SourceClaim.value := by
  unfold batch_claims.values batch_claims.values_loop
  let empty := Vec.with_capacity field.Fp2 claims.len
  apply collect_items claims.val claims.length_ineq batch_claims.SourceClaim.value
    (fun (out, i) => batch_claims.values_loop.body claims out i) _ _ empty rfl
  · intro out i ending
    have stop : ¬ i < claims.len := by change ¬ i.val < claims.val.length; omega
    simp [batch_claims.values_loop.body, stop]
  · intro out i live updated newIndex wrote advance
    have active : i < claims.len := live
    obtain ⟨claim, read, exactClaim⟩ := SlotVerify.spec_success (Slice.index_usize_spec claims i live)
    rw [← exactClaim] at wrote
    simp [batch_claims.values_loop.body, active, read, wrote, advance]

theorem native_copy_point (point : Option (Vec field.Fp2)) :
    batch_claims.copy_point point = ok point := by
  cases point with
  | none => rfl
  | some source =>
    let empty := Vec.with_capacity field.Fp2 source.len
    have go := collect_items source.val source.property id
      (fun (out, i) => batch_claims.copy_point_loop.body source out i)
      (by
        intro out i ending
        have stop : ¬i < source.len := by change ¬ i.val < source.val.length; omega
        simp [batch_claims.copy_point_loop.body, stop])
      (by
        intro out i live updated newIndex wrote advance
        have active : i < source.len := live
        obtain ⟨limb, indexed, exactLimb⟩ := SlotVerify.spec_success (Vec.index_usize_spec source i live)
        have read : Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp2) source i = ok limb := indexed
        rw [← exactLimb] at wrote
        change Vec.push out limb = ok updated at wrote
        simp [batch_claims.copy_point_loop.body, active, read, wrote, advance])
      empty rfl
    obtain ⟨out, run, values⟩ := go
    have exactCopy : out = source := Vec.ext out source (by simpa using values)
    have nativeRun : batch_claims.copy_point_loop source empty 0#usize = ok source := by
      simpa only [batch_claims.copy_point_loop, exactCopy] using run
    change Aeneas.Std.bind (batch_claims.copy_point_loop source empty 0#usize)
      (fun copied : Vec field.Fp2 => ok (some copied)) = ok (some source)
    rw [nativeRun, bind_ok]

theorem native_same_layout (layout : batch_claims.ClaimLayout) :
    core.cmp.PartialEq.ne.trait_default batch_claims.ClaimLayout.Insts.CoreCmpPartialEqClaimLayout layout layout =
      ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    batch_claims.ClaimLayout.Insts.CoreCmpPartialEqClaimLayout.eq]

end ClaimBind

#print axioms ClaimBind.native_claim_values
#print axioms ClaimBind.native_copy_point
