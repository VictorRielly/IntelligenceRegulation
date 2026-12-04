-- Concrete Rust stdlib implementations for the external functions used by
-- `BatT5SpikeSplit/Funs.lean` (generated verbatim by Aeneas `-split-files` from
-- `bat_t5_spike`, mirroring Sol's T5 candidate `a6fb204c4`).
module
public import Aeneas
public import BatT5SpikeSplit.Types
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
open bat_t5_spike

/-- [core::fmt::{impl core::fmt::Debug for (V, U, T)}::fmt] (unused by BAT functions) -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@V, @U, @T)>}::fmt"]
axiom TupleVUT.Insts.CoreFmtDebug.fmt
  {V : Type _} {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug V)
  (DebugInst1 : core.fmt.Debug U) (DebugInst2 : core.fmt.Debug T) :
  (V × U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::hash::impls::{impl core::hash::Hash for u64}::hash] (unused by BAT functions) -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- Concrete model of Rust `core::option::{impl Try for Option<T>}::branch`:
    `Some(v) => ControlFlow::Continue(v)`, `None => ControlFlow::Break(None)`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} (o : Option T) :
  Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => ok (core.ops.control_flow.ControlFlow.Continue v)
  | none => ok (core.ops.control_flow.ControlFlow.Break none)

/-- Concrete model of Rust `core::option::{impl FromResidual<Option<!>> for Option<T>}::from_residual`:
    returns `None`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) (_r : Option Never) : Result (Option T) :=
  ok none

/-- Concrete model of Rust `core::slice::{[T]}::split_first`:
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

/-- Concrete model of Rust `core::tuple::{impl PartialEq for (V, U, T)}::eq`:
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
