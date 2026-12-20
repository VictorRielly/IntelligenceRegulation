import TowerFoldTranscript

set_option autoImplicit false
set_option Elab.async false

namespace TowerContext

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr ascii le64 startMsg)
open ZK60.B6b.TowerExec (Role LaterGeo context absorbTerminal)
open D102.TranscriptBridge (toExecBytes toExecDig_toList u64_to_le_bytes_eq)
open SlotVerify (HashAgrees modelTr nativeTr absorb_refines)
open private TowerFold.absorb_shape_refines from TowerFoldTranscript

private def contextStart : Array U8 33#usize := Array.make _ [
  104#u8, 97#u8, 115#u8, 104#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 118#u8, 49#u8, 47#u8,
  98#u8, 54#u8, 98#u8, 45#u8, 110#u8, 97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 45#u8, 116#u8,
  111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 112#u8, 108#u8, 97#u8, 110#u8]

private def contextParent : Array U8 16#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 116#u8, 111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 112#u8, 97#u8,
  114#u8, 101#u8, 110#u8, 116#u8]

private def contextW3 : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 116#u8, 111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 119#u8, 51#u8,
  45#u8, 103#u8, 101#u8, 111#u8, 109#u8, 101#u8, 116#u8, 114#u8, 121#u8]

private def contextW4 : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 116#u8, 111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 119#u8, 52#u8,
  45#u8, 103#u8, 101#u8, 111#u8, 109#u8, 101#u8, 116#u8, 114#u8, 121#u8]

private def terminalState : Array U8 26#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 99#u8, 104#u8, 101#u8, 99#u8, 107#u8, 101#u8, 100#u8, 45#u8,
  116#u8, 111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 116#u8, 101#u8, 114#u8, 109#u8, 105#u8, 110#u8,
  97#u8, 108#u8]

private def terminalDraws : Array U8 23#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 99#u8, 104#u8, 101#u8, 99#u8, 107#u8, 101#u8, 100#u8, 45#u8,
  116#u8, 111#u8, 119#u8, 101#u8, 114#u8, 45#u8, 100#u8, 114#u8, 97#u8, 119#u8, 115#u8]

/-- The native plan passes exactly the installed child digest to the first rung. -/
theorem child_parent_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent : Array U8 32#usize) (w3 w4 : first_fold.Shape) (G : LaterGeo)
    (third : TowerFold.modelShape .w3 w3 = G.w3) (fourth : TowerFold.modelShape .w4 w4 = G.w4) :
    tower_context.child_parent step hash key parent w3 w4 =
      ok (ofExecDig (context H (toExecDig key) G (toExecDig parent))) := by
  obtain ⟨digest, keyed, digestView⟩ := agrees (some key) contextStart.to_slice
  let initial : Transcript := ⟨digest, 0#u64, some key⟩
  have initialBytes : toExecBytes contextStart.val = startMsg (ascii "b6b-native-tower-plan") := by
    decide +kernel
  have initialView : modelTr initial = Tr.newTagged H (ascii "b6b-native-tower-plan") (toExecDig key) := by
    simp [initial, modelTr, Tr.newTagged, Tr.newKeyed, digestView, Array.val_to_slice, initialBytes]
  have parentBytes : toExecBytes contextParent.val = ascii "b6b-tower-parent" := by decide +kernel
  have w3Bytes : toExecBytes contextW3.val = ascii "b6b-tower-w3-geometry" := by decide +kernel
  have w4Bytes : toExecBytes contextW4.val = ascii "b6b-tower-w4-geometry" := by decide +kernel
  let afterParent := (modelTr initial).absorb H (ascii "b6b-tower-parent") (toExecDig parent).toList
  let afterW3 := afterParent.absorb H (ascii "b6b-tower-w3-geometry") G.w3.bytes
  let afterW4 := afterW3.absorb H (ascii "b6b-tower-w4-geometry") G.w4.bytes
  have absorbedParent : Transcript.absorb step initial hash contextParent.to_slice parent.to_slice =
      ok (nativeTr afterParent) := by
    simpa only [afterParent, Array.val_to_slice, parentBytes, toExecDig_toList] using
      absorb_refines step hash H agrees initial contextParent.to_slice parent.to_slice (by simp; scalar_tac)
  have absorbedW3 : first_fold.absorb_shape step hash (nativeTr afterParent) contextW3.to_slice w3 =
      ok (nativeTr afterW3) := by
    simpa only [afterW3, Array.val_to_slice, w3Bytes, SlotVerify.modelTr_nativeTr, third] using
      TowerFold.absorb_shape_refines step hash H agrees (nativeTr afterParent) contextW3.to_slice w3 .w3
        (by simp; scalar_tac)
  have absorbedW4 : first_fold.absorb_shape step hash (nativeTr afterW3) contextW4.to_slice w4 =
      ok (nativeTr afterW4) := by
    simpa only [afterW4, Array.val_to_slice, w4Bytes, SlotVerify.modelTr_nativeTr, fourth] using
      TowerFold.absorb_shape_refines step hash H agrees (nativeTr afterW3) contextW4.to_slice w4 .w4
        (by simp; scalar_tac)
  unfold tower_context.child_parent
  simp only [lift, bind_ok]
  change (do
    let d ← step.digest hash (some key) contextStart.to_slice
    let t ← Transcript.absorb step ⟨d, 0#u64, some key⟩ hash contextParent.to_slice parent.to_slice
    let t ← first_fold.absorb_shape step hash t contextW3.to_slice w3
    let t ← first_fold.absorb_shape step hash t contextW4.to_slice w4
    ok t.state) = _
  simp only [keyed, bind_tc_ok, ← show initial = ⟨digest, 0#u64, some key⟩ from rfl,
    absorbedParent, absorbedW3, absorbedW4, Result.ok.injEq]
  change ofExecDig afterW4.state = ofExecDig (context H (toExecDig key) G (toExecDig parent))
  simp only [afterW4, afterW3, afterParent, initialView, context]

/-- On success the outer trial absorbs the ending state followed by its little-endian draw count. -/
theorem absorb_terminal_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (outer ending : Transcript) :
    tower_context.absorb_terminal step hash outer ending =
      ok (nativeTr (absorbTerminal H (modelTr outer) (modelTr ending))) := by
  have stateBytes : toExecBytes terminalState.val = ascii "b6b-checked-tower-terminal" := by decide +kernel
  have drawBytes : toExecBytes terminalDraws.val = ascii "b6b-checked-tower-draws" := by decide +kernel
  have terminalBytes : toExecBytes ending.state.val = (modelTr ending).state.toList :=
    (toExecDig_toList ending.state).symm
  let counter := (core.num.U64.to_le_bytes ending.counter).to_slice
  have counterBytes : toExecBytes (core.num.U64.to_le_bytes ending.counter).val = le64 (modelTr ending).counter :=
    u64_to_le_bytes_eq ending.counter
  let stated := (modelTr outer).absorb H (ascii "b6b-checked-tower-terminal") (modelTr ending).state.toList
  have afterState : Transcript.absorb step outer hash terminalState.to_slice ending.state.to_slice =
      ok (nativeTr stated) := by
    simpa only [stated, Array.val_to_slice, stateBytes, terminalBytes] using
      absorb_refines step hash H agrees outer terminalState.to_slice ending.state.to_slice (by simp; scalar_tac)
  have afterCount : Transcript.absorb step (nativeTr stated) hash terminalDraws.to_slice counter =
      ok (nativeTr (absorbTerminal H (modelTr outer) (modelTr ending))) := by
    simpa only [stated, Array.val_to_slice, drawBytes, counter, counterBytes, Tr.absorbU64, absorbTerminal,
      SlotVerify.modelTr_nativeTr] using
      absorb_refines step hash H agrees (nativeTr stated) terminalDraws.to_slice counter
        (by simp [counter]; scalar_tac)
  unfold tower_context.absorb_terminal
  simp only [lift, bind_ok]
  change (do
    let t ← Transcript.absorb step outer hash terminalState.to_slice ending.state.to_slice
    Transcript.absorb step t hash terminalDraws.to_slice counter) = _
  simp only [afterState, bind_tc_ok, afterCount]

#print axioms child_parent_refines
#print axioms absorb_terminal_refines

end TowerContext
