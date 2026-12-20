import SourcePrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerColumn

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (eqW)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord indexed_loop slice_read next_index spec_success)
open private prefixStep prefix_bit prefix_weight from SourcePrefix

/-- The native row weight reads the top bit first, using the checked prefix bit routine. -/
theorem row_weight_refines (point : Slice field.Fp2) (row : Usize) (width : point.length ≤ Usize.numBits) :
    ∃ result, first_column.row_weight point row = ok result ∧
      toWord result = eqW (point.val.map toWord) row.val := by
  let entries := (point.val.map toWord).zipIdx
  have count : entries.length = point.length := by simp [entries, Slice.length]
  let inv (_ : Nat) (raw : field.Fp2) (model : Fp2) := toWord raw = model
  have atEnd : ∀ raw i, i.val = entries.length → first_column.row_weight_loop.body point row raw i = ok (done raw) := by
    intro raw i finished
    have stop : ¬ i < point.len := by
      change ¬ i.val < point.length
      omega
    simp [first_column.row_weight_loop.body, stop]
  have step : ∀ raw i model (active : i.val < entries.length), inv i.val raw model →
      ∃ next j,
        first_column.row_weight_loop.body point row raw i = ok (cont (next, j)) ∧
        j.val = i.val + 1 ∧ inv j.val next (prefixStep point.length row.val model entries[i.val]) := by
    intro raw i model active relation
    have live : i.val < point.length := by omega
    have inside : i < point.len := live
    let x := point.val[i.val]
    have read : Slice.index_usize point i = ok x := slice_read point i live
    have entry : entries[i.val] = (toWord x, i.val) := by
      simp only [entries, List.getElem_zipIdx, List.getElem_map, Nat.zero_add, x] <;> rfl
    obtain ⟨span, offset, shifted, spanRun, offsetRun, shiftRun, select⟩ :=
      prefix_bit row i point.len live width
    obtain ⟨weight, weightRun, value⟩ := prefix_weight x shifted _ select
    obtain ⟨j, inc, jVal⟩ := next_index i point.length live point.length_ineq
    refine ⟨fromWord ((toWord raw).mul (toWord weight)), j, ?_, jVal, ?_⟩
    · simp only [first_column.row_weight_loop.body, inside, ↓reduceIte, read, spanRun, offsetRun, shiftRun,
        lift, weightRun, SlotIrEval.mul_run, inc, bind_ok]
    · change toWord (fromWord _) = _
      rw [toWord_fromWord, relation, value, entry]
      rfl
  obtain ⟨out, run, model⟩ := indexed_loop entries (prefixStep point.length row.val)
    (fun (raw, i) => first_column.row_weight_loop.body point row raw i)
    inv atEnd step entries.length field.Fp2.ONE 0#usize Fp2.one (by simp) SlotVerify.word_one
  refine ⟨out, run, ?_⟩
  change toWord out = _ at model
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at model
  have sameStep : prefixStep point.length row.val = fun a p =>
      a.mul (if (row.val >>> (point.length - p.2 - 1)) % 2 = 0 then Fp2.one.sub p.1 else p.1) := rfl
  rw [sameStep] at model
  simpa only [eqW, entries, List.length_map, show point.val.length = point.length from rfl] using model

def sumRow (point : List Fp2) (base : Nat) (aim : Fp2) (entry : Fp × Nat) : Fp2 :=
  aim.add ((eqW point (base + entry.2)).mulBase entry.1)

theorem fold_rows_refines (words : Slice field.Fp) (point : Slice field.Fp2) (base : Usize) (aim : field.Fp2)
    (width : point.length ≤ Usize.numBits) (room : base.val + words.length ≤ Usize.max) :
    ∃ result, first_column.fold_rows words point base aim = ok result ∧
      toWord result = ((words.val.map toExecFp).zipIdx).foldl
        (sumRow (point.val.map toWord) base.val) (toWord aim) := by
  let entries := (words.val.map toExecFp).zipIdx
  have count : entries.length = words.length := by simp [entries, Slice.length]
  let inv (_ : Nat) (raw : field.Fp2) (model : Fp2) := toWord raw = model
  have atEnd : ∀ raw i, i.val = entries.length → first_column.fold_rows_loop.body words point base raw i = ok (done raw) := by
    intro raw i finished
    have stop : ¬ i < words.len := by
      change ¬ i.val < words.length
      omega
    simp [first_column.fold_rows_loop.body, stop]
  have advance : ∀ raw i target (active : i.val < entries.length), inv i.val raw target →
      ∃ next j,
        first_column.fold_rows_loop.body words point base raw i = ok (cont (next, j)) ∧
        j.val = i.val + 1 ∧ inv j.val next (sumRow (point.val.map toWord) base.val target entries[i.val]) := by
    intro raw i target active relation
    have live : i.val < words.length := by omega
    have inside : i < words.len := live
    let v := words.val[i.val]
    have read : Slice.index_usize words i = ok v := slice_read words i live
    have entry : entries[i.val] = (toExecFp v, i.val) := by
      simp only [entries, List.getElem_zipIdx, List.getElem_map, Nat.zero_add, v] <;> rfl
    obtain ⟨row, rowRun, rowVal⟩ := spec_success (Usize.add_spec (x := base) (y := i) (by omega))
    obtain ⟨weight, ran, view⟩ := row_weight_refines point row width
    obtain ⟨j, inc, jVal⟩ := next_index i words.length live words.length_ineq
    refine ⟨fromWord ((toWord raw).add ((toWord weight).mulBase (toExecFp v))), j, ?_, jVal, ?_⟩
    · simp only [first_column.fold_rows_loop.body, inside, ↓reduceIte, rowRun, ran, read,
        SlotVerify.mul_base_run, SlotIrEval.add_run, toWord_fromWord, inc, bind_ok]
    · change toWord (fromWord _) = _
      change toWord raw = target at relation
      simp only [toWord_fromWord, relation, view, rowVal, entry, sumRow]
  obtain ⟨out, run, modeled⟩ := indexed_loop entries (sumRow (point.val.map toWord) base.val)
    (fun (raw, i) => first_column.fold_rows_loop.body words point base raw i)
    inv atEnd advance entries.length aim 0#usize (toWord aim) (by simp) rfl
  refine ⟨out, run, ?_⟩
  change toWord out = _ at modeled
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using modeled

#print axioms row_weight_refines
#print axioms fold_rows_refines

end TowerColumn
