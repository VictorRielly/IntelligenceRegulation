module
public import WireFieldReader.Types
@[expose] public section

open Aeneas Aeneas.Std

/-- Model of `Option::filter`. The predicate runs once on `some` and is skipped on `none`. -/
def core.option.Option.filter {T P : Type _}
    (predicate : core.ops.function.FnOnce P T Bool) (value : Option T) (captured : P) :
    Result (Option T) :=
  match value with
  | none => .ok none
  | some item => do
    let keep ← predicate.call_once captured item
    .ok (if keep then some item else none)

def wireStrBytes (s : Str) : ByteArray :=
  ⟨(s.val.map fun b => UInt8.ofBitVec b.bv).toArray⟩

/-- The Rust conversion copies valid UTF-8. The invalid-slice branch lies outside Rust `str`. -/
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  match String.fromUTF8? (wireStrBytes s) with
  | some text => .ok text
  | none => .fail .panic

def frameSlicePrefix {T : Type _} (bytes : Slice T) (atIndex : Usize) : Slice T :=
  .from (bytes.val.take atIndex.val) (by
    exact (List.length_take_le _ _).trans (show atIndex.val ≤ Usize.max by scalar_tac))

/-- Rust's checked split returns two borrowed views when the split point is within the slice. -/
def core.slice.Slice.split_at_checked {T : Type _} (bytes : Slice T) (atIndex : Usize) :
    Result (Option (Slice T × Slice T)) :=
  if atIndex.val ≤ bytes.length then .ok (some (frameSlicePrefix bytes atIndex, bytes.drop atIndex))
  else .ok none
