import MaskColumnScan

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open CpuMerkleAuthenticate (RustDigest)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord slice_read)
open ZK60.Exec (HIn Dig MTag Fp Fp2 MErr)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (mColsCheckR lrV2)

theorem firstFailure_map {α β ε : Type} (f : β → Option ε) (g : α → β) (xs : List α) :
    firstFailure f (xs.map g) = firstFailure (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, firstFailure, ih]

theorem check_prepared_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : SlotVerify.HashAgrees step hash H) (tag : MTag)
    (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (powers : Slice field.Fp) (omega512 : Fp)
    (prepared : powers.val.map toExecFp = ZK60.Exec.powList omega512 512)
    (omega4096 : field.Fp) (root : RustDigest)
    (weights : Slice (alloc.vec.Vec field.Fp2)) (enough : 23 ≤ weights.val.length)
    (q prox scalars : Slice field.Fp2) (columns : Slice NativeColumn) (indices : Slice Usize) :
    ∃ out, mask_columns.check_prepared step hash leafKey nodeKey powers omega4096 root
        weights q prox scalars columns indices = ok out ∧
      out.map errorOf = mColsCheckR lrV2 H tag omega512 (toExecFp omega4096) (toExecDig root)
        23 (MaskDirect.weightRows weights) (q.val.map toWord) (prox.val.map toWord)
        (scalars.val.map toWord) (columns.val.map columnOf) (indices.val.map UScalar.val) := by
  let xs := columns.val.zip indices.val
  let f := fun p : NativeColumn × Usize => oneOutcome H tag omega512 (toExecFp omega4096)
    (toExecDig root) (MaskDirect.weightRows weights) (q.val.map toWord) (prox.val.map toWord)
    (scalars.val.map toWord) (columnOf p.1) p.2.val
  let body := fun i => mask_columns.check_prepared_loop.body step hash leafKey nodeKey
    powers omega4096 root weights q prox scalars columns indices i
  have limit : xs.length ≤ Usize.max := by
    have bound := columns.length_ineq
    change columns.val.length ≤ Usize.max at bound
    simp only [xs, List.length_zip]
    omega
  have atEnd (i : Usize) (ending : i.val = xs.length) : body i = ok (done none) := by
    have atMin : i.val = min columns.val.length indices.val.length := by
      simpa only [xs, List.length_zip] using ending
    by_cases more : i < columns.len
    · have stop : ¬ i < indices.len := by
        change i.val < columns.val.length at more
        change ¬ i.val < indices.val.length
        omega
      simp only [body, mask_columns.check_prepared_loop.body, more, stop, ↓reduceIte]
    · simp only [body, mask_columns.check_prepared_loop.body, more, ↓reduceIte]
  have atStep (i : Usize) (inside : i.val < xs.length) : ∃ value : Option mask_columns.Refusal,
      body i = (do
        match value with
        | some e => ok (done (some e))
        | none => let next ← i + 1#usize; ok (cont next)) ∧
      value.map errorOf = f xs[i.val] := by
    have bounds : i.val < columns.val.length ∧ i.val < indices.val.length := by
      simpa only [xs, List.length_zip, Nat.lt_min] using inside
    obtain ⟨value, ran, view⟩ := check_one_refines step hash H agrees tag leafKey nodeKey leaf node
      powers omega512 prepared omega4096 root weights enough q prox scalars
      columns.val[i.val] indices.val[i.val]
    have colMore : i < columns.len := bounds.1
    have idxMore : i < indices.len := bounds.2
    refine ⟨value, ?_, ?_⟩
    · simp only [body, mask_columns.check_prepared_loop.body, colMore, idxMore, ↓reduceIte,
        slice_read columns i bounds.1, slice_read indices i bounds.2, bind_ok, ran]
      cases value <;> rfl
    · simpa only [xs, f, List.getElem_zip] using view
  obtain ⟨out, ran, view⟩ := scan_loop xs limit f errorOf body atEnd
    (fun i inside => by
      obtain ⟨value, ran, view⟩ := atStep i inside
      refine ⟨value, ?_, view⟩
      cases value <;> simpa only using ran) xs.length 0#usize (by simp)
  refine ⟨out, ran, ?_⟩
  rw [columns_zip, List.zip_map, firstFailure_map]
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, xs, f, Prod.map] using view

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.firstFailure_map
#print axioms SlotVerify.MaskColumns.check_prepared_refines
