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

@[rust_fun "core::slice::{[@T]}::split_last"]
def core.slice.Slice.split_last {T : Type _} (slice : Slice T) : Result (Option (T × Slice T)) :=
  ok (slice.val.getLast?.map fun last =>
    (last, Slice.from slice.val.dropLast (by
      rw [List.length_dropLast]
      exact Nat.le_trans (Nat.sub_le _ _) slice.property)))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::append"]
def Aeneas.Std.alloc.vec.Vec.append {T : Type _} (_ : Type _) (left right : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  let joined := left.val ++ right.val
  if fit : joined.length ≤ Usize.max then
    ok (alloc.vec.Vec.from joined fit, alloc.vec.Vec.new T)
  else Result.fail .maximumSizeExceeded
