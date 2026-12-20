import MaskColumnOne

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result ControlFlow
open SlotIrEval (next_index)

def firstFailure {α ε : Type} (f : α → Option ε) : List α → Option ε
  | [] => none
  | x :: xs => match f x with
    | some e => some e
    | none => firstFailure f xs

theorem scan_loop {α β ε : Type} (xs : List α) (limit : xs.length ≤ Usize.max)
    (f : α → Option ε) (observe : β → ε)
    (body : Usize → Result (ControlFlow Usize (Option β)))
    (atEnd : ∀ i, i.val = xs.length → body i = ok (done none))
    (atStep : ∀ i (inside : i.val < xs.length), ∃ value : Option β,
      body i = (do
        match value with
        | some e => ok (done (some e))
        | none => let next ← i + 1#usize; ok (cont next)) ∧
      value.map observe = f xs[i.val])
    (remaining : Nat) (i : Usize) (distance : i.val + remaining = xs.length) :
    ∃ out, loop body i = ok out ∧ out.map observe = firstFailure f (xs.drop i.val) := by
  induction remaining generalizing i with
  | zero =>
    have ending : i.val = xs.length := by omega
    refine ⟨none, ?_, ?_⟩
    · rw [loop, atEnd i ending]
      simp only [bind_ok]
    · rw [ending, List.drop_length]
      rfl
  | succ remaining ih =>
    have inside : i.val < xs.length := by omega
    obtain ⟨value, stepRun, stepView⟩ := atStep i inside
    have dropped : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) :=
      List.drop_eq_getElem_cons inside
    cases value with
    | some e =>
      refine ⟨some e, ?_, ?_⟩
      · rw [loop, stepRun]
        simp only [bind_ok]
      · rw [dropped, firstFailure, ← stepView]
        rfl
    | none =>
      obtain ⟨next, inc, moved⟩ := next_index i xs.length inside limit
      obtain ⟨out, ran, view⟩ := ih next (by omega)
      refine ⟨out, ?_, ?_⟩
      · rw [loop, stepRun, inc, bind_ok]
        simp only [bind_ok]
        exact ran
      · rw [dropped, firstFailure, ← stepView]
        simpa only [Option.map_none, moved] using view

open ZK60.Exec (HIn Dig MTag Fp Fp2 OCol)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (mColsCheckR lrV2)

theorem columns_zip (H : HIn → Dig) (tag : MTag) (omega512 omega4096 : Fp) (root : Dig)
    (ws : List (List Fp2)) (q prox rs : List Fp2) (cs : List OCol) (indices : List Nat) :
    mColsCheckR lrV2 H tag omega512 omega4096 root 23 ws q prox rs cs indices =
      firstFailure (fun p => oneOutcome H tag omega512 omega4096 root ws q prox rs p.1 p.2)
        (cs.zip indices) := by
  induction cs generalizing indices with
  | nil => cases indices <;> rfl
  | cons c cs ih =>
    cases indices with
    | nil => rfl
    | cons j js =>
      rw [columns_cons, List.zip_cons_cons, firstFailure, ih]
      split <;> simp_all only

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.scan_loop
#print axioms SlotVerify.MaskColumns.columns_zip
