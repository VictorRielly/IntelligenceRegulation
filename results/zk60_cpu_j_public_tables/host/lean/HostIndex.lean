import WeightFoldField
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp Fp2)
open D102.FieldBridge (toExecFp ofExecFp ofExecFp_toExecFp)
open SlotIrEval (spec_success)
open host_tables (HostTable)

def hostSize : HostTable → Nat
  | .SupportD | .CausalMask | .Gamma | .QueryCosine | .QuerySine => 524288
  | .KeyCosine | .KeySine => 131072
  | .SupportF | .Group => 2097152
  | .SupportL | .Ones => 16384

def hostInputSize : HostTable → Nat
  | .Gamma => 3072
  | .Group => 9216
  | .QueryCosine | .QuerySine | .KeyCosine | .KeySine => 8192
  | _ => 0

def hostPadded (values : List Fp) (column width : Nat) : Fp :=
  if column < width then values.getD column Fp.zero else Fp.zero

def hostRotary (values : List Fp) (index stride : Nat) (sine : Bool) : Fp :=
  let value := values.getD (index / stride * 64 + index % 128 % 64) Fp.zero
  if sine = true ∧ index % 128 < 64 then Fp.zero.sub value else value

def hostEntry (table : HostTable) (values : List Fp) (index : Nat) : Fp2 :=
  Fp2.fromBase <| match table with
  | .SupportD => if index % 4096 < 3072 then Fp.one else Fp.zero
  | .SupportL => if index / 128 < 9 then Fp.one else Fp.zero
  | .SupportF => if index % 16384 < 9216 then Fp.one else Fp.zero
  | .CausalMask => if index % 128 ≤ index / 128 % 128 then Fp.one else Fp.zero
  | .Gamma => hostPadded values (index % 4096) 3072
  | .Group => hostPadded values (index % 16384) 9216
  | .QueryCosine => hostRotary values index 4096 false
  | .QuerySine => hostRotary values index 4096 true
  | .KeyCosine => hostRotary values index 1024 false
  | .KeySine => hostRotary values index 1024 true
  | .Ones => Fp.one

def hostValues (table : HostTable) (values : List Fp) : List Fp2 :=
  (List.range (hostSize table)).map (hostEntry table values)

theorem host_len_runs (table : HostTable) :
    ∃ len, host_tables.host_len table = ok len ∧ len.val = hostSize table := by
  cases table <;> refine ⟨_, rfl, ?_⟩ <;> simp only [hostSize] <;> scalar_tac

theorem host_input_len_runs (table : HostTable) :
    ∃ len, host_tables.host_input_len table = ok len ∧ len.val = hostInputSize table := by
  cases table <;> refine ⟨_, rfl, ?_⟩ <;> simp only [hostInputSize] <;> scalar_tac

@[simp] theorem host_fp_one : toExecFp field.Fp.ONE = Fp.one := by
  rw [field.Fp.ONE]
  rfl

theorem native_from_base (value : field.Fp) :
    field.Fp2.from_base value = ok (fromWord (Fp2.fromBase (toExecFp value))) := by
  have zero : ofExecFp Fp.zero = field.Fp.ZERO := fp_zero_word ▸ ofExecFp_toExecFp field.Fp.ZERO
  simp only [field.Fp2.from_base, fromWord, Fp2.fromBase, ofExecFp_toExecFp, zero]

theorem native_indicator (live : Bool) :
    host_tables.indicator live = ok (ofExecFp (if live then Fp.one else Fp.zero)) := by
  cases live <;>
    simp [host_tables.indicator, ← host_fp_one, ← fp_zero_word, ofExecFp_toExecFp]

theorem mapped_field_at (values : Slice field.Fp) (index : Nat) (inside : index < values.val.length) :
    (values.val.map toExecFp).getD index Fp.zero = toExecFp values.val[index] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]

end SlotVerify.WeightFold.Native
