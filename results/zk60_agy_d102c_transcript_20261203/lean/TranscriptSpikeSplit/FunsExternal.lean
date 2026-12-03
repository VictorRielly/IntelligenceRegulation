-- Concrete external definitions for `TranscriptSpikeSplit/Funs.lean`
-- (generated verbatim by Aeneas `-split-files` from `transcript_spike`).
-- Binds `blake3_hash` directly to the repo's concrete executable `ZK60.Exec.blake3H`
-- (`ZK60Formal.ExecTranscript`) and `Option::as_ref` to `ok o` — ZERO opaque axioms
-- used by any transcript function.
import Aeneas
import TranscriptSpikeSplit.Types
import ZK60Formal.ExecTranscript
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
open transcript_spike

/-- [core::hash::impls::{impl core::hash::Hash for u64}::hash] (unused by Transcript) -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- Exact concrete model of Rust `core::option::Option::as_ref` (identity on value-level Option). -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (o : Option T) : Result (Option T) := ok o

/-- Exact byte-vector conversion between Aeneas `Array Std.U8 32#usize` and `ZK60.Exec.Dig`. -/
def toExecDig (a : Array Std.U8 32#usize) : ZK60.Exec.Dig :=
  ⟨a.val.map (fun b => UInt8.ofBitVec b.bv), by rw [List.length_map, a.property]; scalar_tac⟩

def ofExecDig (d : ZK60.Exec.Dig) : Array Std.U8 32#usize :=
  Array.from (d.toList.map (fun b => ⟨b.toBitVec⟩)) (by
    have hd : d.toList.length = 32 := d.2
    rw [List.length_map, hd]; scalar_tac)

/-- Concrete BLAKE3 hash (unkeyed or keyed) bound directly to `ZK60.Exec.blake3H`
(`ZK60Formal.ExecBlake3`). Zero opaque hash axioms. -/
def blake3.blake3_hash
  (key : Option (Array Std.U8 32#usize)) (msg : Slice Std.U8) :
  Result (Array Std.U8 32#usize) :=
  ok (ofExecDig (ZK60.Exec.blake3H ⟨key.map toExecDig, msg.val.map (fun b => UInt8.ofBitVec b.bv)⟩))
