import TowerBaseLabels

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open ZK60.Exec (HIn Dig Tr Fp2 ascii)
open ZK60.B6b.TowerExec (Shp)

def startState (H : HIn → Dig) (shape : Shp) (t : Tr) (root maskRoot : Dig)
    (target maskTarget : Fp2) : Tr :=
  let t := t.absorb H (ascii "b6b-base-geometry") shape.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") maskRoot.toList
  t.absorbFp2 H (ascii "b6b-base-targets") [target, maskTarget]

/-- The exact four-absorb suffix inside the extracted `start`. -/
def startAbsorbs {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (shape : base_check.Shape) (t : Transcript) (root maskRoot : RustDigest)
    (target maskTarget : field.Fp2) : Result Transcript := do
  let bytes ← base_check.shape_bytes shape
  let t ← Transcript.absorb step t hash Labels.geometry bytes.deref
  let t ← Transcript.absorb step t hash Labels.dataRoot root.to_slice
  let t ← Transcript.absorb step t hash Labels.maskRoot maskRoot.to_slice
  Transcript.absorb_fp2 step t hash Labels.targets (Array.make 2#usize [target, maskTarget]).to_slice

theorem start_absorbs_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (shape : base_check.Shape)
    (t : Transcript) (root maskRoot : RustDigest) (target maskTarget : field.Fp2) :
    startAbsorbs step hash shape t root maskRoot target maskTarget =
      ok (nativeTr (startState H (shapeOf shape) (modelTr t) (toExecDig root)
        (toExecDig maskRoot) (toWord target) (toWord maskTarget))) := by
  obtain ⟨bytes, bytesRun, bytesLength, bytesView⟩ := shape_bytes_refines shape
  have byteSize : bytes.deref.length = 40 := by
    simpa only [Slice.length, MaskDirect.deref_values] using bytesLength
  have rootSize : root.to_slice.length = 32 := Array.length_to_slice _
  have maskSize : maskRoot.to_slice.length = 32 := Array.length_to_slice _
  have targetSize : (Array.make 2#usize [target, maskTarget]).to_slice.length = 2 := Array.length_to_slice _
  have room : 256 ≤ Usize.max := by scalar_tac
  have firstFit : 32 + 8 + Labels.geometry.length + 8 + bytes.deref.length ≤ Usize.max := by
    rw [Labels.geometry_length, byteSize]
    omega
  have rootFit : 32 + 8 + Labels.dataRoot.length + 8 + root.to_slice.length ≤ Usize.max := by
    rw [Labels.dataRoot_length, rootSize]
    omega
  have maskFit : 32 + 8 + Labels.maskRoot.length + 8 + maskRoot.to_slice.length ≤ Usize.max := by
    rw [Labels.maskRoot_length, maskSize]
    omega
  have targetsFit : 32 + 8 + Labels.targets.length + 8 +
      16 * (Array.make 2#usize [target, maskTarget]).to_slice.length ≤ Usize.max := by
    rw [Labels.targets_length, targetSize]
    omega
  rw [startAbsorbs, bytesRun, bind_ok,
    absorb_refines step hash H agrees _ _ _ firstFit, bind_ok,
    absorb_refines step hash H agrees _ _ _ rootFit, bind_ok,
    absorb_refines step hash H agrees _ _ _ maskFit, bind_ok,
    absorb_fp2_refines step hash H agrees _ _ _ targetsFit]
  simp only [startState, modelTr_nativeTr, Labels.geometry_view, Labels.dataRoot_view,
    Labels.maskRoot_view, Labels.targets_view, MaskDirect.deref_values,
    bytesView, Array.val_to_slice, toExecDig_toList, show (Array.make 2#usize [target, maskTarget]).val = [target, maskTarget] from rfl,
    List.map_cons, List.map_nil]

theorem start_state_counter (H : HIn → Dig) (shape : Shp) (t : Tr)
    (root maskRoot : Dig) (target maskTarget : Fp2) :
    (startState H shape t root maskRoot target maskTarget).counter = t.counter := rfl

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.start_absorbs_refines
#print axioms SlotVerify.TowerBase.start_state_counter
