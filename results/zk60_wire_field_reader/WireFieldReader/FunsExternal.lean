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
