-- Concrete Rust stdlib implementations for the external functions used by
-- `BatSpikeSplit/Funs.lean` (generated verbatim by Aeneas `-split-files` from
-- unmodified `bat_kernel.rs::add_eq_slice`).
module
public import Aeneas
public import BatSpikeSplit.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open bat_spike

/-- [core::fmt::{impl core::fmt::Debug for (V, U, T)}::fmt] (unused by add_eq_slice) -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@V, @U, @T)>}::fmt"]
axiom TupleVUT.Insts.CoreFmtDebug.fmt
  {V : Type _} {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug V)
  (DebugInst1 : core.fmt.Debug U) (DebugInst2 : core.fmt.Debug T) :
  (V × U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::hash::impls::{impl core::hash::Hash for u64}::hash] (unused by add_eq_slice) -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- [core::iter::traits::iterator::Iterator::any] (unused by add_eq_slice) -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::any"]
axiom core.iter.traits.iterator.Iterator.any.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self)

/-- [core::slice::iter::Iter::any] (unused by add_eq_slice) -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T))

/-- Concrete model of Rust `core::slice::{[T]}::split_first`
    (`/rustc/library/core/src/slice/mod.rs:202`):
    returns `None` on empty slice, `Some((s[0], s[1..]))` on non-empty slice. -/
@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first
  {T : Type _} (s : Slice T) : Result (Option (T × (Slice T))) :=
  match h : s.val with
  | [] => ok none
  | x :: xs =>
    ok (some (x, Slice.from xs (by
      have hlen := s.property
      rw [h] at hlen
      simp only [List.length_cons] at hlen
      omega)))

/-- Concrete model of Rust `core::tuple::{impl PartialEq for (V, U, T)}::eq`
    (`/rustc/library/core/src/tuple.rs:30`):
    short-circuiting componentwise `self.0 == other.0 && self.1 == other.1 && self.2 == other.2`. -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq"]
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq
  V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U) (cmpPartialEqInst2 :
  core.cmp.PartialEq T T)
  (lhs rhs : V × U × T) : Result Bool := do
  let b0 ← cmpPartialEqInst.eq lhs.1 rhs.1
  if b0 then
    let b1 ← cmpPartialEqInst1.eq lhs.2.1 rhs.2.1
    if b1 then cmpPartialEqInst2.eq lhs.2.2 rhs.2.2
    else ok false
  else ok false
