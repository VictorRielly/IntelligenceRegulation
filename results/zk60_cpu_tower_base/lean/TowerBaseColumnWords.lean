import TowerBaseAuth

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (generatorAt)

def pairOf (words : alloc.vec.Vec field.Fp) : Fp2 :=
  ⟨(words.val.map toExecFp).getD 0 ZK60.Exec.Fp.zero,
    (words.val.map toExecFp).getD 1 ZK60.Exec.Fp.zero⟩

theorem vector_read {A : Type} (words : alloc.vec.Vec A) (i : Usize)
    (inside : i.val < words.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) words i =
      ok words.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨value, run, same⟩ := SlotIrEval.spec_success (alloc.vec.Vec.index_usize_spec words i inside)
  simpa only [same] using run

private theorem map_getD_at {A B : Type} (f : A → B) (xs : List A) (default : B)
    (i : Nat) (inside : i < xs.length) : (xs.map f).getD i default = f xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using inside),
    Option.getD_some, List.getElem_map]

theorem pair_read (words : alloc.vec.Vec field.Fp) (length : words.length = 2) :
    (do
      let lo ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) words 0#usize
      let hi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) words 1#usize
      field.Fp2.new lo hi) = ok (fromWord (pairOf words)) := by
  have lo : (0#usize).val < words.length := by change 0 < words.length; omega
  have hi : (1#usize).val < words.length := by change 1 < words.length; omega
  rw [vector_read words 0#usize lo, bind_ok, vector_read words 1#usize hi, bind_ok]
  simp only [pairOf, map_getD_at toExecFp words.val ZK60.Exec.Fp.zero 0 lo,
    map_getD_at toExecFp words.val ZK60.Exec.Fp.zero 1 hi, field.Fp2.new]
  rfl

theorem ne_refines (x y : field.Fp2) :
    core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 x y =
      ok (decide (toWord x ≠ toWord y)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    SlotVerify.eq_run]

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.vector_read
#print axioms SlotVerify.TowerBase.pair_read
#print axioms SlotVerify.TowerBase.ne_refines
