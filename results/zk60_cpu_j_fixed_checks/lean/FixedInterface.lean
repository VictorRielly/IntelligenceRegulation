import FixedNative

set_option autoImplicit false
set_option Elab.async false

namespace BlockChecks.Native

open Aeneas.Std Result block_fixed_checks
open ZK60.Exec ZK60.Exec.Block ZK60.J.Blk

/-- Representation of the three lists of the actual decoded opening. -/
structure OpeningRep (native : OpeningLengths) (model : OpeningZk) : Prop where
  groups : native.groups.val = model.groupVecs.length
  proximity : native.proximity.val = model.proxVec.length
  columns : native.columns.val = model.columns.length

theorem legacy_rep (n : OpeningLengths) (m : OpeningZk) (rep : OpeningRep n m) :
    legacyFlag n = legacyEmpty m := by
  apply Bool.eq_iff_iff.mpr
  simp [legacyFlag, legacyEmpty, rep.groups, rep.proximity, rep.columns]

/-- Native result agrees on success and refusal with the exact preflight of jBlockVerify. -/
theorem entry_for_core {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (b6b : Option (List UInt8))
    (a h : OpeningLengths) (aRep : OpeningRep a core.aOpen) (hRep : OpeningRep h core.hOpen)
    (depth : Usize) (depthRep : depth.val = J.P.maskPath) (paths : Slice Usize)
    (pathsRep : paths.val.map UScalar.val = core.maskOpen.columns.map (fun c => c.path.length)) :
    ∃ r, entry J.revision2 J.P.preChecks.toBool b6b.isSome a h depth paths J.towerOk = ok r ∧
      outcome r = entryModel J core b6b := by
  obtain ⟨r, ran, view⟩ := entry_run J.revision2 J.P.preChecks.toBool b6b.isSome J.towerOk a h depth paths
  refine ⟨r, ran, ?_⟩
  simpa only [entryModel, legacy_rep a core.aOpen aRep, legacy_rep h core.hOpen hRep, depthRep, pathsRep] using view

theorem outcome_ok (r : core.result.Result Unit CheckError) : outcome r = .ok () ↔ r = .Ok () := by
  cases r with
  | Ok u => cases u; simp [outcome]
  | Err e => simp [outcome]

/-- Whole block acceptance uses these entry checks and the unchanged interior. -/
theorem native_block_entry {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (k : Nat)
    (core : Core) (b6b : Option (List UInt8)) (t : Tr)
    (a h : OpeningLengths) (aRep : OpeningRep a core.aOpen) (hRep : OpeningRep h core.hOpen)
    (depth : Usize) (depthRep : depth.val = J.P.maskPath) (paths : Slice Usize)
    (pathsRep : paths.val.map UScalar.val = core.maskOpen.columns.map (fun c => c.path.length))
    (out : List (ZK60.J.Lane × ZK60.J.TermClaim) × Tr) :
    jBlockVerify H J k core b6b t = some out ↔
      entry J.revision2 J.P.preChecks.toBool b6b.isSome a h depth paths J.towerOk = ok (.Ok ()) ∧
      ∃ bytes, b6b = some bytes ∧ blockTail H J k core bytes t = some out := by
  obtain ⟨r, ran, view⟩ := entry_for_core J core b6b a h aRep hRep depth depthRep paths pathsRep
  rw [block_cut_some, ran]
  have accepted : entryModel J core b6b = .ok () ↔ r = .Ok () := by rw [← view, outcome_ok]
  simp only [accepted, Result.ok.injEq]
  constructor
  · rintro ⟨bytes, hb, hr, ht⟩; exact ⟨hr, bytes, hb, ht⟩
  · rintro ⟨hr, bytes, hb, ht⟩; exact ⟨bytes, hb, hr, ht⟩

/-- Byte representation, independent of the adapter which computes the position digest. -/
def DigestRep (a : Aeneas.Std.Array U8 32#usize) (d : Dig) : Prop :=
  a.val.map UScalar.val = d.toList.map UInt8.toNat

private theorem map_inj {α β : Type} (f : α → β) (hf : Function.Injective f) :
    Function.Injective (fun xs : List α => xs.map f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

private theorem native_vals_injective : Function.Injective (fun xs : List U8 => xs.map UScalar.val) :=
  map_inj UScalar.val (fun _ _ h => UScalar.eq_of_val_eq h)

private theorem model_vals_injective : Function.Injective (fun xs : List UInt8 => xs.map UInt8.toNat) := by
  apply map_inj
  intro x y h
  exact UInt8.toNat_inj.mp h

theorem digest_rep_eq (a b : Aeneas.Std.Array U8 32#usize) (x y : Dig)
    (aRep : DigestRep a x) (bRep : DigestRep b y) : a.val = b.val ↔ x = y := by
  constructor
  · intro h
    have mapped := aRep.symm.trans ((congrArg (fun xs : List U8 => xs.map UScalar.val) h).trans bRep)
    exact Subtype.ext (model_vals_injective mapped)
  · intro h
    exact native_vals_injective (aRep.trans ((congrArg (fun d : Dig => d.toList.map UInt8.toNat) h).trans bRep.symm))

/-- The same claim lists and transcript tag used at the end of blockStep. -/
theorem finish_for_block (ic oc : List ZClaim) (ni no : Usize)
    (niRep : ni.val = ic.length) (noRep : no.val = oc.length)
    (a b : Aeneas.Std.Array U8 32#usize) (pos fin : Dig) (aRep : DigestRep a pos) (bRep : DigestRep b fin) :
    finish ni no a b = ok (.Ok ()) ↔ ic.isEmpty = true ∧ oc.isEmpty = true ∧ pos = fin := by
  obtain ⟨r, ran, view⟩ := finish_run ni no a b
  rw [ran, Result.ok.injEq, ← outcome_ok, view, finishCheck_ok, niRep, noRep, digest_rep_eq a b pos fin aRep bRep]
  simp

end BlockChecks.Native

#print axioms BlockChecks.Native.entry_for_core
#print axioms BlockChecks.Native.native_block_entry
#print axioms BlockChecks.Native.digest_rep_eq
#print axioms BlockChecks.Native.finish_for_block
