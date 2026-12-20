import SlotIrEval.Loop
import TranscriptBridge

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRead

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (spec_success)
open D102.TranscriptBridge (toExecBytes u64_from_le_bytes_val toExecDig_toList)

theorem take_success (wire : Slice U8) (len : Usize) (present : len.val ≤ wire.length) :
    ∃ head rest, frontier_read.take wire len = ok (.Ok (head, rest)) ∧
      head.val = wire.val.take len.val ∧ rest.val = wire.val.drop len.val ∧
      head.length = len.val := by
  obtain ⟨⟨head, rest⟩, split, headLength, _, headValues, restValues⟩ :=
    spec_success (core.slice.Slice.split_at.spec wire len present)
  have available : ¬ len > wire.len := by change ¬ len.val > wire.length; omega
  refine ⟨head, rest, ?_, headValues, restValues, headLength⟩
  simp only [frontier_read.take, available, ↓reduceIte, split, bind_ok, uncurry_apply_pair]

theorem take_refused (wire : Slice U8) (len : Usize) (absent : wire.length < len.val) :
    frontier_read.take wire len = ok (.Err .Truncated) := by
  have missing : len > wire.len := absent
  simp only [frontier_read.take, missing, ↓reduceIte]

theorem copy_array (n : Usize) (bytes : Slice U8) (size : bytes.length = n.val) :
    ∃ out : Array U8 n, core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 bytes =
      ok (.Ok out) ∧ out.val = bytes.val := by
  obtain ⟨r, ran, facts⟩ := spec_success
    (core.array.TryFromArrayCopySlice.try_from.step n core.marker.CopyU8 bytes)
  cases r with
  | Ok out => exact ⟨out, ran, facts.1⟩
  | Err e =>
    cases e
    exact (facts size).elim

theorem digest_success (wire : Slice U8) (present : 32 ≤ wire.length) :
    ∃ value rest, frontier_read.digest wire = ok (.Ok (value, rest)) ∧
      value.val = wire.val.take 32 ∧ rest.val = wire.val.drop 32 := by
  obtain ⟨head, rest, taken, headValues, restValues, headLength⟩ :=
    take_success wire 32#usize present
  obtain ⟨value, copied, values⟩ := copy_array 32#usize head headLength
  refine ⟨value, rest, ?_, values.trans headValues, restValues⟩
  simp only [frontier_read.digest, taken, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, copied]

theorem digest_refused (wire : Slice U8) (absent : wire.length < 32) :
    frontier_read.digest wire = ok (.Err .Truncated) := by
  simp only [frontier_read.digest, take_refused wire 32#usize absent, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem word_success (wire : Slice U8) (present : 8 ≤ wire.length) :
    ∃ value rest, frontier_read.word wire = ok (.Ok (value, rest)) ∧
      value.val = ZK60.Exec.leNat (toExecBytes (wire.val.take 8)) ∧
      rest.val = wire.val.drop 8 := by
  obtain ⟨head, rest, taken, headValues, restValues, headLength⟩ :=
    take_success wire 8#usize present
  obtain ⟨bytes, copied, values⟩ := copy_array 8#usize head headLength
  refine ⟨core.num.U64.from_le_bytes bytes, rest, ?_, ?_, restValues⟩
  · simp only [frontier_read.word, taken, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, copied, lift]
  · rw [u64_from_le_bytes_val, values, headValues]
    rfl

theorem word_refused (wire : Slice U8) (absent : wire.length < 8) :
    frontier_read.word wire = ok (.Err .Truncated) := by
  simp only [frontier_read.word, take_refused wire 8#usize absent, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

end SlotVerify.FrontierRead

#print axioms SlotVerify.FrontierRead.take_success
#print axioms SlotVerify.FrontierRead.take_refused
#print axioms SlotVerify.FrontierRead.copy_array
#print axioms SlotVerify.FrontierRead.digest_success
#print axioms SlotVerify.FrontierRead.digest_refused
#print axioms SlotVerify.FrontierRead.word_success
#print axioms SlotVerify.FrontierRead.word_refused
