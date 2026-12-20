import LookupIndex

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result ControlFlow slot_weight_fold
open D102.FieldBridge (toExecFp)
open ZK60.Circuit (GF)
open ZK60.Exec (Fp)
open SlotIrEval (next_index slice_read spec_success)

def modelsActivationWords (input : lookup_tables.LookupInputs) (act : Nat → Int → Int) : Prop :=
  ∀ index (inside : index < input.activation.val.length),
    toExecFp input.activation.val[index] = Fp.ofGF (act (index / 4096) ((index % 4096 : Nat) : Int) : GF)

/-- Public exp and ACT data in the native table layout, with the approved zero at every ACT center. -/
structure LookupRowsPlaced (input : lookup_tables.LookupInputs) (exp : Int → Int) (act : Nat → Int → Int) : Prop where
  groupsNonzero : 0 < input.groups.val
  groupsFit : input.groups.val ≤ 4
  expSize : input.exp.val.length = 256
  actSize : input.activation.val.length = input.groups.val * 4096
  expWords : ∀ index (inside : index < input.exp.val.length),
    toExecFp input.exp.val[index] = Fp.ofGF (exp index : GF)
  actWords : modelsActivationWords input act
  actCenter : ∀ group < input.groups.val, act group 2048 = 0

private theorem center_inside (group groups size : Nat) (area : size = groups * 4096)
    (inside : group < groups) : group * 4096 + 2048 < size := by omega

private theorem lookup_center_runs (values : Slice field.Fp) (groups : Usize)
    (area : values.val.length = groups.val * 4096)
    (center : ∀ group (inside : group < groups.val),
      values.val[group * 4096 + 2048]'(center_inside group groups.val values.val.length area inside) = 0#u64) :
    lookup_tables.lookup_table_loop0 values groups 0#usize true = ok true := by
  have width : (4096#usize).val = 4096 := by scalar_tac
  have mid : (2048#usize).val = 2048 := by scalar_tac
  have maxCols : groups.val ≤ Usize.max := by scalar_tac
  have go (remaining : Nat) (group : Usize) (left : group.val + remaining = groups.val) :
      lookup_tables.lookup_table_loop0 values groups group true = ok true := by
    induction remaining generalizing group with
    | zero =>
      have stopped : ¬ group < groups := by change ¬ group.val < groups.val; omega
      rw [lookup_tables.lookup_table_loop0, loop]
      simp only [lookup_tables.lookup_table_loop0.body, stopped, ite_false, bind_ok]
    | succ remaining ih =>
      have inside : group.val < groups.val := by omega
      have active : group < groups := inside
      have inArray := center_inside group.val groups.val values.val.length area inside
      have room := values.length_ineq
      obtain ⟨start, multiplied, startVal⟩ := spec_success (UScalar.mul_spec (x := group) (y := 4096#usize)
        (by rw [width, UScalar.max_USize_eq]; omega))
      obtain ⟨offset, added, offsetVal⟩ := spec_success (UScalar.add_spec (x := start) (y := 2048#usize)
        (by rw [startVal, width, mid, UScalar.max_USize_eq]; omega))
      have address : offset.val = group.val * 4096 + 2048 := by rw [offsetVal, startVal, width, mid]
      have read : Slice.index_usize values offset = ok (0#u64) := by
        have within : offset.val < values.val.length := by rw [address]; exact inArray
        have read := slice_read values offset within
        simpa only [address, center group.val inside] using read
      obtain ⟨next, moved, nextVal⟩ := next_index group groups.val inside maxCols
      have nextRun := ih next (by omega)
      rw [lookup_tables.lookup_table_loop0, loop]
      simp only [lookup_tables.lookup_table_loop0.body, active, ↓reduceIte, multiplied, added, read, moved, bind_ok,
        decide_true]
      exact nextRun
  exact go groups.val 0#usize (by simp)

theorem native_lookup_centers (input : lookup_tables.LookupInputs) (exp : Int → Int) (act : Nat → Int → Int)
    (placed : LookupRowsPlaced input exp act) :
    lookup_tables.lookup_table_loop0 input.activation input.groups 0#usize true = ok true := by
  apply lookup_center_runs input.activation input.groups placed.actSize
  intro group inside
  have present := center_inside group input.groups.val input.activation.val.length placed.actSize inside
  have index_group : (group * 4096 + 2048) / 4096 = group := by omega
  have index_gate : (group * 4096 + 2048) % 4096 = 2048 := by omega
  have word := placed.actWords (group * 4096 + 2048) present
  have zero : Fp.ofGF (0 : GF) = Fp.zero := by decide +kernel
  rw [index_group, index_gate] at word
  change toExecFp input.activation.val[group * 4096 + 2048] = Fp.ofGF (act group (2048 : Int) : GF) at word
  rw [placed.actCenter group inside, Int.cast_zero, zero] at word
  apply UScalar.eq_of_val_eq
  rw [← raw_word input.activation.val[group * 4096 + 2048], word]
  rfl

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_lookup_centers
