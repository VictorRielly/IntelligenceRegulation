import FrameEnd
import FrameLimit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec.Block
open ZK60.J.Blk (rdU32)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.spec_success WireFieldReader.observeResult from WireFieldReaderBridge
open private JointFrame.cast32_to_index from FrameEnd

def readTower : Rd (List UInt8) :=
  Rd.bnd rdU32 fun length =>
    Rd.bnd (Rd.guard (length = 0 ∨ 1048576 < length) "compact A/H opening exceeds limit") fun _ =>
    rdBytes length

private theorem convert_tower_overflow :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "compact A/H extent overflow") =
      ok "compact A/H extent overflow" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "compact A/H extent overflow")) =
      some "compact A/H extent overflow" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

private theorem convert_tower_truncated :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "truncated compact A/H opening") =
      ok "truncated compact A/H opening" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "truncated compact A/H opening")) =
      some "truncated compact A/H opening" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

private theorem convert_tower_length :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "compact A/H opening exceeds limit") =
      ok "compact A/H opening exceeds limit" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "compact A/H opening exceeds limit")) =
      some "compact A/H opening exceeds limit" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem native_tower_payload (bytes : Slice U8) (pos length : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.take_tower_payload ⟨bytes, pos⟩ length = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      (readView (fun v => toExecBytes v.val) bytes r next.val).toOption =
        (rdBytes length.val (remainingBytes bytes pos.val)).toOption := by
  have addRefines := Usize.checked_add_bv_spec pos length
  cases added : Usize.checked_add pos length with
  | none =>
    rw [added] at addRefines
    have short : ¬ pos.val + length.val ≤ bytes.length := by
      have limit : bytes.length ≤ Usize.max := bytes.length_ineq
      change Usize.max < pos.val + length.val at addRefines
      omega
    refine ⟨.Err "compact A/H extent overflow", pos, ?_, inside, ?_⟩
    · simp [Reader.take_tower_payload, added, lift, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, convert_tower_overflow]
    · rw [← take_current bytes pos.val length.val inside]
      simp [WireFieldReader.takeSpec, short, observeAt, readView, WireFieldReader.observeResult, Except.map, Except.toOption]
  | some ending =>
    rw [added] at addRefines
    have extent : ending.val = pos.val + length.val := addRefines.2.1
    have monotone : pos ≤ ending := by change pos.val ≤ ending.val; omega
    by_cases bounded : ending.val ≤ bytes.length
    · let slice : Slice U8 := .from (bytes.val.slice pos.val ending.val) (by
        have byteBound : bytes.length ≤ Usize.max := bytes.length_ineq
        change ((bytes.val.drop pos.val).take (ending.val - pos.val)).length ≤ Usize.max
        have readBound := List.length_take_le (ending.val - pos.val) (bytes.val.drop pos.val)
        omega)
      have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes ⟨pos, ending⟩ =
          ok (some slice) := by
        simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.get, monotone, bounded, slice]
      obtain ⟨tower, copied, equal⟩ := WireFieldReader.spec_success
        (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 slice (by intros; rfl))
      have exactBytes : tower.val = (bytes.val.drop pos.val).take length.val := by
        rw [← show slice.val = tower.val from congrArg Slice.val equal]
        simp [slice, Slice.from_val, List.slice, extent]
      have fits : pos.val + length.val ≤ bytes.length := by omega
      refine ⟨.Ok tower, ending, ?_, bounded, ?_⟩
      · simp [Reader.take_tower_payload, added, lift, core.result.Result.Insts.CoreOpsTry.branch, get, copied]
      · rw [← take_current bytes pos.val length.val inside]
        simp [WireFieldReader.takeSpec, fits, readView, observeAt, WireFieldReader.observeResult, Except.map,
          exactBytes, extent]
    · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes ⟨pos, ending⟩ =
          ok none := by
        simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.get, monotone, bounded]
      have short : ¬ pos.val + length.val ≤ bytes.length := by omega
      refine ⟨.Err "truncated compact A/H opening", pos, ?_, inside, ?_⟩
      · simp [Reader.take_tower_payload, added, lift, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, get, convert_tower_truncated]
      · rw [← take_current bytes pos.val length.val inside]
        simp [WireFieldReader.takeSpec, short, readView, observeAt, WireFieldReader.observeResult, Except.map, Except.toOption]

theorem native_frame_tower (bytes : Slice U8) (pos : Usize) (inside : pos.val ≤ bytes.length) :
    ∃ r next, Reader.frame_tower ⟨bytes, pos⟩ = ok (r, ⟨bytes, next⟩) ∧ next.val ≤ bytes.length ∧
      (readView (fun v => toExecBytes v.val) bytes r next.val).toOption =
        (readTower (remainingBytes bytes pos.val)).toOption := by
  obtain ⟨r, decodedPos, ran, fits, model⟩ := native_read_u32 bytes pos inside
  unfold readTower
  cases r with
  | Err err =>
    refine ⟨.Err err, decodedPos, ?_, fits, ?_⟩
    · simp [Reader.frame_tower, ran, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [Rd.bnd, ← model]
      rfl
  | Ok count =>
    have countModel : rdU32 (remainingBytes bytes pos.val) =
        .ok ((frameLength count).val, remainingBytes bytes decodedPos.val) := model.symm
    rw [Rd.bnd_of_ok countModel]
    let len := frameLength count
    have nativeLength : UScalar.cast .Usize (core.num.U32.from_le_bytes count) = len := rfl
    have maxVal : (1048576#usize).val = 1048576 := by scalar_tac
    by_cases absent : len = 0#usize
    · have zero : len.val = 0 := by rw [absent]; scalar_tac
      refine ⟨.Err "compact A/H opening exceeds limit", decodedPos, ?_, fits, ?_⟩
      · simp only [Reader.frame_tower, ran, bind_ok]
        try dsimp only
        simp (config := { zeta := true, iota := true }) [lift, core.result.Result.Insts.CoreOpsTry.branch,
          nativeLength, absent, ↓reduceIte, core.convert.IntoFrom.into, convert_tower_length]
      · change _ = (Rd.bnd (Rd.guard (len.val = 0 ∨ 1048576 < len.val) _) _ _).toOption
        simp [Rd.bnd, Rd.guard, zero, readView, observeAt, WireFieldReader.observeResult, Except.map, Except.toOption]
    · have positive : len.val ≠ 0 := fun zero => absent (UScalar.eq_of_val_eq (by simpa using zero))
      by_cases oversize : len > 1048576#usize
      · have tooLong : 1048576 < len.val := by
          change (1048576#usize).val < len.val at oversize
          rwa [maxVal] at oversize
        have nativeTooLong : 1048576 < (core.num.U32.from_le_bytes count).val := by
          simpa only [len, frameLength, JointFrame.cast32_to_index] using tooLong
        refine ⟨.Err "compact A/H opening exceeds limit", decodedPos, ?_, fits, ?_⟩
        · simp only [Reader.frame_tower, ran, bind_ok]
          try dsimp only
          simp (config := { zeta := true, iota := true }) [lift, core.result.Result.Insts.CoreOpsTry.branch,
            nativeLength, absent, native_tower_bound, nativeTooLong, ↓reduceIte,
            core.convert.IntoFrom.into, convert_tower_length]
        · change _ = (Rd.bnd (Rd.guard (len.val = 0 ∨ 1048576 < len.val) _) _ _).toOption
          simp [Rd.bnd, Rd.guard, tooLong, readView, observeAt, WireFieldReader.observeResult, Except.map, Except.toOption]
      · have capped : ¬ 1048576 < len.val := by
          change ¬ (1048576#usize).val < len.val at oversize
          rwa [maxVal] at oversize
        have nativeCapped : ¬ 1048576 < (core.num.U32.from_le_bytes count).val := by
          simpa only [len, frameLength, JointFrame.cast32_to_index] using capped
        obtain ⟨payload, ending, payloadRan, payloadFits, payloadModel⟩ := native_tower_payload bytes decodedPos len fits
        refine ⟨payload, ending, ?_, payloadFits, ?_⟩
        · simp only [Reader.frame_tower, ran, bind_ok]
          try dsimp only
          simp (config := { zeta := true, iota := true }) [lift, core.result.Result.Insts.CoreOpsTry.branch,
            nativeLength, absent, native_tower_bound, nativeCapped, ↓reduceIte, payloadRan]
        · change _ = (Rd.bnd (Rd.guard (len.val = 0 ∨ 1048576 < len.val) _) _ _).toOption
          simpa [Rd.bnd, Rd.guard, positive, capped] using payloadModel

end JointFrame

#print axioms JointFrame.native_tower_payload
#print axioms JointFrame.native_frame_tower
