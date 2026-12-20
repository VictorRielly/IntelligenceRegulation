module
public import Aeneas
public import SlotIrEval.Types

@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_fun "core::num::{usize}::checked_next_power_of_two"]
def core.num.Usize.checked_next_power_of_two (word : Usize) : Result (Option Usize) :=
  let size := word.val.nextPowerOfTwo
  if h : size < 2 ^ UScalarTy.Usize.numBits then ok (some (Usize.ofNatCore size h)) else ok none

@[rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros (word : Usize) : Result U32 :=
  ok ⟨BitVec.ofNat 32 word.bv.ctz.toNat⟩

@[rust_fun
  "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
    {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) (left right : Option T) : Result Bool :=
  match left, right with
  | some a, some b => cmpPartialEqInst.eq a b
  | none, none => ok true
  | _, _ => ok false
