import MaskDirectPrepared

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.MaskColumns

open Aeneas Aeneas.Std slot_ir_eval
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord)

theorem map_getD_at {α β : Type} (f : α → β) (xs : List α) (default : β) (i : Nat)
    (inside : i < xs.length) : (xs.map f).getD i default = f xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using inside),
    Option.getD_some, List.getElem_map]

theorem pair_view (column : Slice field.Fp) (i j : Nat)
    (hi : i < column.val.length) (hj : j < column.val.length) :
    toWord ⟨column.val[i], column.val[j]⟩ =
      ZK60.Exec.fp2Of (column.val.map toExecFp) i j := by
  rw [ZK60.Exec.fp2Of, map_getD_at toExecFp column.val ZK60.Exec.Fp.zero i hi,
    map_getD_at toExecFp column.val ZK60.Exec.Fp.zero j hj]
  rfl

end SlotVerify.MaskColumns

#print axioms SlotVerify.MaskColumns.map_getD_at
#print axioms SlotVerify.MaskColumns.pair_view
