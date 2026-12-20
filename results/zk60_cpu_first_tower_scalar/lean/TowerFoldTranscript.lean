import TowerFoldPacking
import TowerFoldModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr ascii le64 startMsg)
open ZK60.B6b.TowerExec (FirstGeo Role Shp firstOpeningProfile firstT0)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open SlotVerify (HashAgrees modelTr nativeTr)

private def openingStart : Array U8 55#usize := Array.make _ [
  104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 118#u8, 49#u8,
  47#u8, 104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 122#u8,
  107#u8, 45#u8, 109#u8, 114#u8, 49#u8, 47#u8, 98#u8, 54#u8, 98#u8, 45#u8, 119#u8,
  105#u8, 100#u8, 101#u8, 45#u8, 111#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8,
  45#u8, 100#u8, 101#u8, 118#u8, 45#u8, 111#u8, 110#u8, 108#u8, 121#u8, 47#u8, 49#u8]

private def parentLabel : Array U8 22#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8,
  114#u8, 117#u8, 110#u8, 103#u8, 45#u8, 112#u8, 97#u8, 114#u8, 101#u8, 110#u8, 116#u8]

private def aLabel : Array U8 14#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 97#u8, 45#u8, 103#u8, 101#u8, 111#u8, 109#u8, 101#u8,
  116#u8, 114#u8, 121#u8]

private def hLabel : Array U8 14#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 104#u8, 45#u8, 103#u8, 101#u8, 111#u8, 109#u8, 101#u8,
  116#u8, 114#u8, 121#u8]

private def maskLabel : Array U8 23#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 117#u8, 45#u8, 99#u8, 111#u8, 101#u8, 102#u8, 102#u8,
  105#u8, 99#u8, 105#u8, 101#u8, 110#u8, 116#u8, 115#u8, 45#u8, 105#u8, 110#u8, 45#u8,
  104#u8]

private def w2Label : Array U8 15#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 119#u8, 50#u8, 45#u8, 103#u8, 101#u8, 111#u8, 109#u8,
  101#u8, 116#u8, 114#u8, 121#u8]

def modelShape (role : Role) (shape : first_fold.Shape) : Shp :=
  ⟨role, shape.rows.val, shape.width.val, shape.pads.val, shape.checks.val, shape.code_log.val⟩

def modelGeometry (g : first_fold.FirstGeometry) : FirstGeo :=
  ⟨modelShape .a g.a, modelShape .h g.h, modelShape .w2 g.w2⟩

private theorem absorb_shape_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (label : Slice U8) (shape : first_fold.Shape) (role : Role)
    (room : 32 + 8 + label.length + 8 + 40 ≤ Usize.max) :
    first_fold.absorb_shape step hash tr label shape =
      ok (nativeTr ((modelTr tr).absorb H (toExecBytes label.val) (modelShape role shape).bytes)) := by
  obtain ⟨bytes, packed, length, view⟩ :=
    five_words_refines shape.rows shape.width shape.pads shape.checks shape.code_log
  have bytesLength : (alloc.vec.Vec.deref bytes).length = 40 := by
    simpa [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length] using length
  unfold first_fold.absorb_shape
  rw [packed, bind_ok, SlotVerify.absorb_refines step hash H agrees tr _ _ (by omega)]
  simp only [alloc.vec.Vec.deref, Slice.from_val, view, modelShape, Shp.bytes, List.append_assoc]

/-- The fresh first-fold transcript absorbs the parent and all installed shape fields in order. -/
theorem first_transcript_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent : Array U8 32#usize) (g : first_fold.FirstGeometry)
    (u : g.mask_words.val = (modelGeometry g).uWords) :
    first_fold.first_transcript step hash key g parent =
      ok (nativeTr (firstT0 H (toExecDig key) (modelGeometry g) (toExecDig parent))) := by
  obtain ⟨digest, keyed, keyView⟩ := agrees (some key) openingStart.to_slice
  let initial : Transcript := ⟨digest, 0#u64, some key⟩
  have initialBytes : toExecBytes openingStart.val = startMsg (ascii firstOpeningProfile) := by decide +kernel
  have initialView : modelTr initial = Tr.newTagged H (ascii firstOpeningProfile) (toExecDig key) := by
    simp [initial, modelTr, Tr.newTagged, Tr.newKeyed, keyView, Array.val_to_slice, initialBytes]
  have parentBytes : toExecBytes parentLabel.val = ascii "b6b-native-rung-parent" := by decide +kernel
  have aBytes : toExecBytes aLabel.val = ascii "b6b-a-geometry" := by decide +kernel
  have hBytes : toExecBytes hLabel.val = ascii "b6b-h-geometry" := by decide +kernel
  have uBytes : toExecBytes maskLabel.val = ascii "b6b-u-coefficients-in-h" := by decide +kernel
  have w2Bytes : toExecBytes w2Label.val = ascii "b6b-w2-geometry" := by decide +kernel
  let afterParent := (modelTr initial).absorb H (ascii "b6b-native-rung-parent") (toExecDig parent).toList
  let afterA := afterParent.absorb H (ascii "b6b-a-geometry") (modelGeometry g).a.bytes
  let afterH := afterA.absorb H (ascii "b6b-h-geometry") (modelGeometry g).h.bytes
  let afterU := afterH.absorbU64 H (ascii "b6b-u-coefficients-in-h") (UInt64.ofNat g.mask_words.val)
  have usedParent : Transcript.absorb step initial hash parentLabel.to_slice parent.to_slice =
      ok (nativeTr afterParent) := by
    simpa only [afterParent, Array.val_to_slice, parentBytes, toExecDig_toList] using
      SlotVerify.absorb_refines step hash H agrees initial parentLabel.to_slice parent.to_slice (by simp; scalar_tac)
  have usedA : first_fold.absorb_shape step hash (nativeTr afterParent) aLabel.to_slice g.a =
      ok (nativeTr afterA) := by
    simpa only [afterA, Array.val_to_slice, aBytes, SlotVerify.modelTr_nativeTr, modelGeometry] using
      absorb_shape_refines step hash H agrees (nativeTr afterParent) aLabel.to_slice g.a .a (by simp; scalar_tac)
  have usedH : first_fold.absorb_shape step hash (nativeTr afterA) hLabel.to_slice g.h =
      ok (nativeTr afterH) := by
    simpa only [afterH, Array.val_to_slice, hBytes, SlotVerify.modelTr_nativeTr, modelGeometry] using
      absorb_shape_refines step hash H agrees (nativeTr afterA) hLabel.to_slice g.h .h (by simp; scalar_tac)
  have usedU : Transcript.absorb step (nativeTr afterH) hash maskLabel.to_slice (countBytes g.mask_words) =
      ok (nativeTr afterU) := by
    simpa only [afterU, Array.val_to_slice, uBytes, Tr.absorbU64, SlotVerify.modelTr_nativeTr, count_bytes] using
      SlotVerify.absorb_refines step hash H agrees (nativeTr afterH) maskLabel.to_slice
        (countBytes g.mask_words) (by simp [countBytes]; scalar_tac)
  have usedW2 : first_fold.absorb_shape step hash (nativeTr afterU) w2Label.to_slice g.w2 =
      ok (nativeTr (afterU.absorb H (ascii "b6b-w2-geometry") (modelGeometry g).w2.bytes)) := by
    simpa only [Array.val_to_slice, w2Bytes, SlotVerify.modelTr_nativeTr, modelGeometry] using
      absorb_shape_refines step hash H agrees (nativeTr afterU) w2Label.to_slice g.w2 .w2 (by simp; scalar_tac)
  unfold first_fold.first_transcript
  simp only [lift, bind_ok]
  change (do
    let d ← step.digest hash (some key) openingStart.to_slice
    let t ← Transcript.absorb step ⟨d, 0#u64, some key⟩ hash parentLabel.to_slice parent.to_slice
    let t ← first_fold.absorb_shape step hash t aLabel.to_slice g.a
    let t ← first_fold.absorb_shape step hash t hLabel.to_slice g.h
    let t ← Transcript.absorb step t hash maskLabel.to_slice (countBytes g.mask_words)
    first_fold.absorb_shape step hash t w2Label.to_slice g.w2) = _
  simp only [keyed, bind_tc_ok, ← show initial = ⟨digest, 0#u64, some key⟩ from rfl,
    usedParent, usedA, usedH, usedU, usedW2]
  rw [firstT0]
  simp only [afterU, afterH, afterA, afterParent, u, initialView]

#print axioms first_transcript_refines

end TowerFold
