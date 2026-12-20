import FrontierExpandNative
import FrameRestore

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.observeResult from WireFieldReaderBridge

theorem message_refines (error : frontier_read.Refusal) :
    frontier_wire.message error = ok (FrontierRead.message error) := by
  cases error with
  | Geometry =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "unsupported tree geometry")) =
        some "unsupported tree geometry" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | ColumnTooLarge =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "column too large")) =
        some "column too large" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | OpeningTooLarge =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "opening too large")) =
        some "opening too large" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | Truncated =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "truncated column opening")) =
        some "truncated column opening" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | WireTruncated =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "private block wire: truncated frame")) =
        some "private block wire: truncated frame" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | Noncanonical =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "noncanonical column word")) =
        some "noncanonical column word" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | PayloadExtent =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "invalid column payload extent")) =
        some "invalid column payload extent" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | Position =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "index outside committed domain")) =
        some "index outside committed domain" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | MissingNode =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "missing frontier node")) =
        some "missing frontier node" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | MissingColumn =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "missing compact column")) =
        some "missing compact column" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]
  | RootOrExtent =>
    have valid : String.fromUTF8? (wireStrBytes (toStr "compact proof extent or commitment root differs")) =
        some "compact proof extent or commitment root differs" := by decide +kernel
    simp only [frontier_wire.message, FrontierRead.message, bind_ok,
      alloc.string.String.Insts.CoreConvertFromShared0Str.from, valid]

/-- The concrete string-result wrapper uses the existing frame reader's observer. -/
theorem expand_wire_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tag : MTag) (count rows depth : Usize) (root : FrontierTables.NativeDigest) (wire : Slice U8) :
    ∃ result, frontier_wire.expand step hash (tag.leaf.map ofExecDig) (tag.node.map ofExecDig)
        count rows depth root wire = ok result ∧
      WireFieldReader.observeResult (fun out => toExecBytes out.val) result =
        expandR lrV2 H tag ⟨count.val, rows.val, depth.val⟩ (toExecDig root) (toExecBytes wire.val) := by
  obtain ⟨result, native, model⟩ := FrontierExpand.expand_refines step hash H agrees platform
    tag count rows depth root wire
  cases result with
  | Ok value =>
    refine ⟨.Ok value, ?_, model⟩
    simp only [frontier_wire.expand, native, bind_ok]
  | Err error =>
    refine ⟨.Err (FrontierRead.message error), ?_, model⟩
    simp only [frontier_wire.expand, native, bind_ok, message_refines]

end SlotVerify.FrontierWire

#print axioms SlotVerify.FrontierWire.message_refines
#print axioms SlotVerify.FrontierWire.expand_wire_refines
