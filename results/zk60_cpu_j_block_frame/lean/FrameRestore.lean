import FrameEnd
import FrameLimit
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWire

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig leNat)
open ZK60.Exec.Block
open ZK60.J.Blk (rdU32 rdRestore)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (retainedMaskExtent)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit)
open D102.TranscriptBridge (toExecBytes)
open private JointFrame.checked_add JointFrame.checked_mul from FrameLimit
open private WireFieldReader.spec_success WireFieldReader.observeResult from WireFieldReaderBridge
open alloc.vec (Vec)

private theorem convert_retained_truncation :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "truncated column opening") =
      ok "truncated column opening" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "truncated column opening")) =
      some "truncated column opening" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem native_take_retained (wire : Slice U8) (length : Usize) :
    take_mask_wire wire length =
      ok (if length.val ≤ wire.length then (.Ok (frameSlicePrefix wire length), wire.drop length)
        else (.Err "truncated column opening", wire)) := by
  by_cases fit : length.val ≤ wire.length <;>
    simp [take_mask_wire, core.slice.Slice.split_at_checked, fit, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, convert_retained_truncation]

private theorem slice_prefix_view (wire : Slice U8) (length : Usize) :
    toExecBytes (frameSlicePrefix wire length).val =
      (toExecBytes wire.val).take length.val := by
  simp only [frameSlicePrefix, Slice.from_val, toExecBytes, List.map_take]

private theorem slice_suffix_view (wire : Slice U8) (length : Usize) :
    toExecBytes (wire.drop length).val = (toExecBytes wire.val).drop length.val := by
  simp only [Slice.drop, Slice.from_val, toExecBytes, List.map_drop]

theorem retained_slice_view (wire : Slice U8) (length : Usize) :
    ∃ result rest, take_mask_wire wire length = ok (result, rest) ∧
      (match result with
        | .Ok head => some (toExecBytes head.val, toExecBytes rest.val)
        | .Err _ => none) = (rdBytes length.val (toExecBytes wire.val)).toOption := by
  by_cases fit : length.val ≤ wire.length
  · refine ⟨.Ok (frameSlicePrefix wire length), wire.drop length, ?_, ?_⟩
    · simpa only [fit, ↓reduceIte] using native_take_retained wire length
    · have lengthOf : ((toExecBytes wire.val).take length.val).length = length.val := by
        simp [toExecBytes, Nat.min_eq_left fit]
      simp only [slice_prefix_view, slice_suffix_view, rdBytes, lengthOf, ↓reduceIte, Except.toOption]
  · refine ⟨.Err "truncated column opening", wire, ?_, ?_⟩
    · simpa only [fit, ↓reduceIte] using native_take_retained wire length
    · have shorter : ((toExecBytes wire.val).take length.val).length ≠ length.val := by
        rw [List.length_take, show (toExecBytes wire.val).length = wire.length by simp [toExecBytes]]
        omega
      simp only [rdBytes, shorter, ↓reduceIte, Except.toOption]

theorem native_retained_length (wire : Slice U8) :
    ∃ result rest, take_mask_length wire = ok (result, rest) ∧
      (match result with
        | .Ok length => some (length.val, toExecBytes rest.val)
        | .Err _ => none) = (rdU32 (toExecBytes wire.val)).toOption := by
  have four : (4#usize).val = 4 := by scalar_tac
  by_cases inside : 4 ≤ wire.length
  · let field := frameSlicePrefix wire 4#usize
    let rest := wire.drop 4#usize
    have fit : (4#usize).val ≤ wire.length := by rwa [four]
    have count : field.length = 4 := by
      simp [field, frameSlicePrefix, Slice.from_val, four, Nat.min_eq_left inside]
    have at0 : (0#usize).val < field.length := by rw [count]; scalar_tac
    have at1 : (1#usize).val < field.length := by rw [count]; scalar_tac
    have at2 : (2#usize).val < field.length := by rw [count]; scalar_tac
    have at3 : (3#usize).val < field.length := by rw [count]; scalar_tac
    obtain ⟨a, runA, viewA⟩ := WireFieldReader.spec_success (Slice.index_usize_spec field 0#usize at0)
    obtain ⟨b, runB, viewB⟩ := WireFieldReader.spec_success (Slice.index_usize_spec field 1#usize at1)
    obtain ⟨c, runC, viewC⟩ := WireFieldReader.spec_success (Slice.index_usize_spec field 2#usize at2)
    obtain ⟨d, runD, viewD⟩ := WireFieldReader.spec_success (Slice.index_usize_spec field 3#usize at3)
    let word : Array U8 4#usize := Array.make 4#usize [a, b, c, d]
    have exactWord : word.val = field.val := by
      apply List.ext_getElem
      · rw [Array.length_eq, four]; exact count.symm
      · intro j checked other
        have fourBytes : j < 4 := count ▸ other
        interval_cases j <;>
          first | exact viewA | exact viewB | exact viewC | exact viewD
    have read : take_mask_wire wire 4#usize = ok (.Ok field, rest) := by
      simpa only [fit, ↓reduceIte, field, rest] using native_take_retained wire 4#usize
    refine ⟨.Ok (frameLength word), rest, ?_, ?_⟩
    · simp [take_mask_length, read, core.result.Result.Insts.CoreOpsTry.branch, lift, word, frameLength,
        runA, runB, runC, runD]
    · have readBytes : rdBytes 4 (toExecBytes wire.val) =
          .ok (toExecBytes field.val, toExecBytes rest.val) := by
        have lengthOf : ((toExecBytes wire.val).take 4).length = 4 := by
          simp [toExecBytes, Nat.min_eq_left inside]
        have restView : toExecBytes rest.val = (toExecBytes wire.val).drop 4 := by
          simpa only [rest, four] using slice_suffix_view wire 4#usize
        simp only [rdBytes, lengthOf, ↓reduceIte, field, slice_prefix_view, four, restView]
      rw [rdU32, Rd.bnd_of_ok readBytes]
      change some ((frameLength word).val, toExecBytes rest.val) = some (leNat (toExecBytes field.val), toExecBytes rest.val)
      rw [frameLength_val, exactWord]
  · have fit : ¬ (4#usize).val ≤ wire.length := by rwa [four]
    have read : take_mask_wire wire 4#usize = ok (.Err "truncated column opening", wire) := by
      simpa only [fit, ↓reduceIte] using native_take_retained wire 4#usize
    refine ⟨.Err "truncated column opening", wire, ?_, ?_⟩
    · simp [take_mask_length, read, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · have missing : ((toExecBytes wire.val).take 4).length ≠ 4 := by
        rw [List.length_take, show (toExecBytes wire.val).length = wire.length by simp [toExecBytes]]
        omega
      simp only [rdU32, Rd.bnd, rdBytes, missing, ↓reduceIte, Except.toOption]

private theorem checked_add_result (left right : Usize) (fit : left.val + right.val ≤ Usize.max) :
    ∃ value, Usize.checked_add left right = some value ∧ value.val = left.val + right.val := by
  have law := Usize.checked_add_bv_spec left right
  cases actual : Usize.checked_add left right with
  | none =>
    rw [actual] at law
    change Usize.max < left.val + right.val at law
    omega
  | some value =>
    rw [actual] at law
    exact ⟨value, rfl, law.2.1⟩

private theorem checked_mul_result (left right : Usize) (fit : left.val * right.val ≤ Usize.max) :
    ∃ value, Usize.checked_mul left right = some value ∧ value.val = left.val * right.val := by
  have law := Usize.checked_mul_bv_spec left right
  cases actual : Usize.checked_mul left right with
  | none =>
    rw [actual] at law
    change Usize.max < left.val * right.val at law
    omega
  | some value =>
    rw [actual] at law
    exact ⟨value, rfl, law.2.1⟩

private theorem convert_geometry :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "unsupported tree geometry") =
      ok "unsupported tree geometry" := by
  have text : String.fromUTF8? (wireStrBytes (toStr "unsupported tree geometry")) =
      some "unsupported tree geometry" := by decide +kernel
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]

theorem native_mask_extent (layout : FrameLayout) (g : Geom) (placed : FrameLayoutModels layout g) :
    ∃ result, mask_column_extent layout.mask_rows = ok result ∧
      WireFieldReader.observeResult UScalar.val result = retainedMaskExtent g := by
  let rows := layout.mask_rows
  have bound : 32768 + 256 * (8 + (rows.val * 8 + 32) + 32 * 12) ≤ Usize.max := by
    have size : 32768 + 256 * (8 + (rows.val * 8 + 32) + 32 * 12) = g.maskLen := by
      simp [Geom.maskLen, placed.vectors, placed.count, placed.depth, rows, placed.maskRows]
      omega
    rw [size]
    have full := placed.lengthFits
    omega
  unfold retainedMaskExtent jOutColumnsLimit
  rw [placed.count, placed.depth, ← placed.maskRows]
  change ∃ result, mask_column_extent rows = ok result ∧
    WireFieldReader.observeResult UScalar.val result = _
  by_cases zero : rows = 0#usize
  · have empty : rows.val = 0 := by rw [zero]; scalar_tac
    have noRows : layout.mask_rows.val = 0 := empty
    exact ⟨.Err "unsupported tree geometry", by simp [mask_column_extent, zero, convert_geometry],
      by simp [noRows, WireFieldReader.observeResult]⟩
  · have nonzero : rows.val ≠ 0 := fun n => zero (UScalar.eq_of_val_eq (by simpa using n))
    have eight : (8#usize).val = 8 := by scalar_tac
    have thirtyTwo : (32#usize).val = 32 := by scalar_tac
    have header : (392#usize).val = 392 := by scalar_tac
    have columns : (256#usize).val = 256 := by scalar_tac
    obtain ⟨words, wordsRun, wordsValue⟩ := checked_mul_result rows 8#usize (by rw [eight]; omega)
    have exactWords : words.val = rows.val * 8 := by rw [wordsValue, eight]
    obtain ⟨payload, payloadRun, payloadValue⟩ := checked_add_result words 32#usize
      (by rw [exactWords, thirtyTwo]; omega)
    have exactPayload : payload.val = rows.val * 8 + 32 := by rw [payloadValue, exactWords, thirtyTwo]
    obtain ⟨record, recordRun, recordValue⟩ := checked_add_result payload 392#usize
      (by rw [exactPayload, header]; omega)
    have exactRecord : record.val = 8 + (rows.val * 8 + 32) + 32 * 12 := by
      rw [recordValue, exactPayload, header]
      omega
    obtain ⟨extent, extentRun, extentValue⟩ := checked_mul_result record 256#usize
      (by rw [exactRecord, columns]; omega)
    have exactExtent : extent.val = 256 * (8 + (rows.val * 8 + 32) + 32 * 12) := by
      rw [extentValue, exactRecord, columns, Nat.mul_comm]
    have machine : Usize.max < 2 ^ 64 := by
      rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> decide
    have payloadFit : ¬ 2 ^ 64 ≤ rows.val * 8 + 32 := by omega
    have extentFit : ¬ 2 ^ 64 ≤ 256 * (8 + (rows.val * 8 + 32) + 32 * 12) := by omega
    have pathBytes : (12#usize : Usize) * 32#usize = ok 384#usize := by
      rw [JointFrame.checked_mul _ _ (by scalar_tac)]
      congr 1
    have headerBytes : (8#usize : Usize) + 384#usize = ok 392#usize := by
      rw [JointFrame.checked_add _ _ (by scalar_tac)]
      congr 1
    have openingError : alloc.string.String.Insts.CoreConvertFromShared0Str.from
        (toStr "opening too large") = ok "opening too large" := by
      have text : String.fromUTF8? (wireStrBytes (toStr "opening too large")) =
          some "opening too large" := by decide +kernel
      simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, text]
    have nativeNonzero : layout.mask_rows.val ≠ 0 := nonzero
    have fittedPayload : ¬ 2 ^ 64 ≤ layout.mask_rows.val * 8 + 32 := payloadFit
    have fittedExtent : ¬ 2 ^ 64 ≤ 256 * (8 + (layout.mask_rows.val * 8 + 32) + 32 * 12) := extentFit
    refine ⟨.Ok extent, ?_, ?_⟩
    · simp [mask_column_extent, zero, nonzero, lift, wordsRun, payloadRun, pathBytes, headerBytes, recordRun,
        extentRun, MASK_PATH, MASK_CHECKS, openingError, core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [nativeNonzero, fittedPayload, fittedExtent, show (256 : Nat) ≠ 0 by decide,
        show ¬ (30 : Nat) < 12 by decide, or_self, ↓reduceIte, exactExtent, WireFieldReader.observeResult]
      rfl

/-- The frame parser calls the retained-column expander at the root read from this frame. -/
structure MaskExpansionModels {Expander : Type} (ops : MaskExpansion Expander) (backend : Expander)
    (layout : FrameLayout) (g : Geom) (expand : Dig → List UInt8 → Except String (List UInt8)) : Prop where
  runs : ∀ (root : Array U8 32#usize) (wire : Slice U8), ∃ r,
    ops.expand backend layout.mask_rows root wire = ok r ∧
      WireFieldReader.observeResult (fun a => toExecBytes a.val) r =
        expand (frameDigest root) (toExecBytes wire.val)
  extent : ∀ root wire restored bytes,
    retainedMaskExtent g = .ok bytes → expand root wire = .ok restored → restored.length ≤ bytes

end JointFrame

#print axioms JointFrame.native_take_retained
#print axioms JointFrame.native_retained_length
#print axioms JointFrame.native_mask_extent
