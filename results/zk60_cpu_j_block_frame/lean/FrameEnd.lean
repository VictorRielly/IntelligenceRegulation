import FrameReads

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig leNat)
open ZK60.Exec.Block
open ZK60.J.Blk (rdU32)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.bitvec_fromLEBytes_toNat WireFieldReader.observeResult from WireFieldReaderBridge

def readEnd : Rd Dig :=
  Rd.bnd rdDig (fun marker rest =>
    if rest = [] then .ok (marker, []) else .error "trailing joint classifier block bytes")

private theorem convert_trailing :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "trailing joint classifier block bytes") =
      ok "trailing joint classifier block bytes" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "trailing joint classifier block bytes")) =
      some "trailing joint classifier block bytes" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem native_frame_end (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.frame_end ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView frameDigest bytes r next.val = readEnd (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, ran, fits, model⟩ := native_digest_view bytes pos inside
  unfold readEnd
  cases r with
  | Err err =>
    refine ⟨.Err err, next, ?_, fits, ?_⟩
    · simp [Reader.frame_end, ran, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [Rd.bnd, ← model]
      rfl
  | Ok digest =>
    by_cases same : next.val = bytes.length
    · have nativeSame : next = bytes.len := UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using same)
      have empty : remainingBytes bytes next.val = [] := List.length_eq_zero_iff.mp (by rw [remaining_len, same, Nat.sub_self])
      refine ⟨.Ok digest, next, ?_, fits, ?_⟩
      · simp [Reader.frame_end, ran, core.result.Result.Insts.CoreOpsTry.branch, nativeSame]
      · rw [Rd.bnd, ← model]
        simp [readView, observeAt, WireFieldReader.observeResult, empty, Rd.bnd, Except.map]
    · have nativeDifferent : next ≠ bytes.len := fun eq => same (by simpa only [Slice.len_val] using congrArg UScalar.val eq)
      have tail : remainingBytes bytes next.val ≠ [] := by
        intro empty
        have h := congrArg List.length empty
        rw [remaining_len, List.length_nil] at h
        omega
      refine ⟨.Err "trailing joint classifier block bytes", next, ?_, fits, ?_⟩
      · simp [Reader.frame_end, ran, core.result.Result.Insts.CoreOpsTry.branch, nativeDifferent, same, convert_trailing]
      · rw [Rd.bnd, ← model]
        simp [readView, observeAt, WireFieldReader.observeResult, tail, Rd.bnd, Except.map]

theorem from_le32 (value : Array U8 4#usize) :
    (core.num.U32.from_le_bytes value).val = leNat (toExecBytes value.val) := by
  unfold core.num.U32.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, WireFieldReader.bitvec_fromLEBytes_toNat, List.map_map]
  rfl

private theorem cast32_to_index (value : U32) : (UScalar.cast .Usize value).val = value.val := by
  have width : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
    change 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize value width

def frameLength (a : Array U8 4#usize) : Usize :=
  UScalar.cast .Usize (core.num.U32.from_le_bytes a)

theorem frameLength_val (a : Array U8 4#usize) :
    (frameLength a).val = leNat (toExecBytes a.val) := by
  rw [frameLength, cast32_to_index, from_le32]

theorem native_read_u32 (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.take 4#usize ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      readView (fun a => (frameLength a).val) bytes r next.val = rdU32 (remainingBytes bytes pos.val) := by
  obtain ⟨r, next, ran, fits, model⟩ := native_take_view bytes pos 4#usize inside
  have four : (4#usize).val = 4 := by scalar_tac
  refine ⟨r, next, ran, fits, ?_⟩
  have modeledFixed :
      readView (fun a => toExecBytes a.val) bytes r next.val = rdBytes 4 (remainingBytes bytes pos.val) := by
    simpa only [four] using model
  unfold rdU32
  rw [Rd.bnd, ← modeledFixed]
  cases r with
  | Err _ => rfl
  | Ok a =>
    simp [readView, observeAt, WireFieldReader.observeResult, frameLength_val, Rd.bnd, Rd.ret, Except.map]

end JointFrame

#print axioms JointFrame.native_frame_end
#print axioms JointFrame.native_read_u32
