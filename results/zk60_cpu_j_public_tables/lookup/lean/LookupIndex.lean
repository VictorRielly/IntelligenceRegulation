import LookupField

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp2 msbBits msbIndex_msbBits)
open ZK60.Exec.Block.DefW16 (subW)
open ZK60.Exec.Block.Join.W16 (wordGF)
open ZK60.Exec.Block.Join.W16.Tab (foldWd supW tabSubS)
open ZK60.Exec.Block.Join.W16U1 (c0)
open ZK60.Exec.Block.Join.W16U1.Tab (gateTabU1 tabTupEU1 tabNarrowU1 tabNarrowU1_eq)
open SlotIrEval (spec_success)

def rangeDescriptor (index : Nat) : Nat × Nat × Nat :=
  let width := (subW c0).getD index 0
  (width, supW width, (tabSubS c0).getD index 0 * 16384)

private def rangeWords (entry : U64 × Usize × U64) : Nat × Nat × Nat :=
  (entry.1.val, entry.2.1.val, entry.2.2.val)

private theorem range_array_values :
    lookup_tables.RANGES.val.map rangeWords = (List.range 13).map rangeDescriptor := by
  simp only [lookup_tables.RANGES, Array.make_val, List.map_cons, List.map_nil, rangeWords,
    UScalar.ofNatCore_val_eq]
  decide +kernel

theorem native_range_descriptor (index : Usize) (inside : index.val < 13) :
    ∃ entry, Array.index_usize lookup_tables.RANGES index = ok entry ∧
      (entry.1.val, entry.2.1.val, entry.2.2.val) = rangeDescriptor index.val := by
  have thirteen : (13#usize).val = 13 := by scalar_tac
  have inArray : index.val < lookup_tables.RANGES.val.length := by
    rw [Array.property, thirteen]
    exact inside
  obtain ⟨entry, read, word⟩ := spec_success
    (Array.index_usize_spec lookup_tables.RANGES index (by simpa using inArray))
  refine ⟨entry, read, ?_⟩
  have view := congrArg (fun xs => xs[index.val]?) range_array_values
  have onRange : index.val < (List.range 13).length := by simpa only [List.length_range] using inside
  simp only [List.getElem?_map, List.getElem?_eq_getElem inArray, List.getElem?_eq_getElem onRange,
    List.getElem_range, Option.map_some, Option.some.injEq] at view
  rw [word]
  exact view

theorem range_descriptor_bounds (index : Nat) (inside : index < 13) :
    (rangeDescriptor index).1 ≤ 16 ∧ 0 < (rangeDescriptor index).2.1 ∧
      (rangeDescriptor index).2.1 ≤ 16384 ∧ (rangeDescriptor index).2.2 ≤ 49152 := by
  have bounded : ∀ j : Fin 13, (rangeDescriptor j.val).1 ≤ 16 ∧ 0 < (rangeDescriptor j.val).2.1 ∧
      (rangeDescriptor j.val).2.1 ≤ 16384 ∧ (rangeDescriptor j.val).2.2 ≤ 49152 := by decide +kernel
  exact bounded ⟨index, inside⟩

def lookupGateBound (groups table : Nat) : Nat :=
  if table = 16 then 256
  else if table = 17 then groups * 4096
  else (rangeDescriptor (table - 18)).2.1

theorem gate_model_bound (groups table index : Nat)
    (isGate : 16 ≤ table) (tableFits : table < 25) (indexFits : index < 16384) :
    gateTabU1 groups (table - 16) (msbBits 14 index) =
      if index < lookupGateBound groups table then 1 else 0 := by
  unfold gateTabU1 lookupGateBound
  have idx := msbIndex_msbBits 14 index indexFits
  by_cases u8 : table = 16
  · subst table
    simp only [Nat.sub_self, idx, ↓reduceIte]
  by_cases act : table = 17
  · subst table
    simp only [Nat.reduceSub, Nat.one_ne_zero, show (17 : Nat) ≠ 16 by decide, idx, ↓reduceIte]
  have full : 18 ≤ table := by omega
  have j : table - 18 < 7 := by omega
  have after : table - 16 - 2 = table - 18 := by omega
  have narrow : tabNarrowU1.getD (table - 18) 0 = table - 18 := by
    rw [tabNarrowU1_eq, ← show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_range j, Option.getD_some]
  have noByte : table - 16 ≠ 0 := by omega
  have noAct : table - 16 ≠ 1 := by omega
  simp only [noByte, noAct, u8, act, ↓reduceIte, idx, after, narrow, rangeDescriptor]

def lookupEntryModel (exp : Int → Int) (act : Nat → Int → Int)
    (groups table index : Nat) (beta gamma : Fp2) : Fp2 :=
  if table < 16 then foldWd beta gamma (tabTupEU1 exp act groups table index)
  else wordGF (gateTabU1 groups (table - 16) (msbBits 14 index))

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_range_descriptor
