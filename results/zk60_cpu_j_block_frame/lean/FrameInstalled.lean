import FrameDecode
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace JointFrame

open Aeneas Aeneas.Std Result wire_field_reader
open ZK60.Exec (Dig HIn MTag)
open ZK60.Exec.Block (Geom Core)
open ZK60.J.Blk (JFrame jDecode jLimit jCoreOf)
open ZK60.J.Run (jDecFrame)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (retainedMaskExtent blockTowerCap maskColumns)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.observeResult from WireFieldReaderBridge
open private JointFrame.fullFrameView from FrameDecode

def decodedCore (result : JFrame × Dig) : (Core × Option (List UInt8)) × Dig :=
  ((jCoreOf result.1, some result.1.tower), result.2)

theorem native_installed_frame {E : Type} (ops : MaskExpansion E) (backend : E)
    (bytes : Slice U8) (layout : FrameLayout) (geom : Nat → Geom) (revision2 : Nat → Bool)
    (k : Fin ZK60.J.blocks) (placed : FrameLayoutModels layout (geom k.val))
    (aligned : (geom k.val).slots.length = (geom k.val).terms.length)
    (revision : layout.revision2 = revision2 k.val)
    (index : Usize) (position : index.val = k.val + 1) (binding start : Array U8 32#usize)
    (hash : HIn → Dig) (tag : MTag)
    (expands : MaskExpansionModels ops backend layout (geom k.val)
      (expandR lrV2 hash tag (maskColumns (geom k.val)))) :
    (do let r ← decode_joint_block ops bytes layout index binding start backend
        ok (WireFieldReader.observeResult (decodedCore ∘ JointFrame.fullFrameView) r).toOption) =
      ok (jDecFrame geom
        (fun j => jLimit (geom j) ZK60.J.blocks (j + 1) (revision2 j) blockTowerCap)
        (fun j => retainedMaskExtent (geom j)) (expandR lrV2 hash tag (maskColumns (geom k.val)))
        blockTowerCap k.val (toExecBytes bytes.val) (frameDigest binding) (frameDigest start)) := by
  have refines := native_decodes_frame ops backend bytes layout (geom k.val) placed aligned index binding start
    (expandR lrV2 hash tag (maskColumns (geom k.val))) expands
  let model := jDecode (geom k.val) (jLimit (geom k.val) 26 index.val layout.revision2 1048576)
    28 index.val (frameDigest binding) (frameDigest start) (retainedMaskExtent (geom k.val))
    (expandR lrV2 hash tag (maskColumns (geom k.val))) 1048576 (toExecBytes bytes.val)
  change _ = ok model.toOption at refines
  have coreModel : jDecFrame geom
      (fun j => jLimit (geom j) ZK60.J.blocks (j + 1) (revision2 j) blockTowerCap)
      (fun j => retainedMaskExtent (geom j)) (expandR lrV2 hash tag (maskColumns (geom k.val)))
      blockTowerCap k.val (toExecBytes bytes.val) (frameDigest binding) (frameDigest start) =
        model.toOption.map decodedCore := by
    unfold jDecFrame
    simp only [← position, ← revision]
    change (match model with
      | .ok (f, e) => some ((jCoreOf f, some f.tower), e)
      | .error _ => none) = _
    cases model with
    | error _ => rfl
    | ok value => cases value; rfl
  rw [coreModel]
  cases native : decode_joint_block ops bytes layout index binding start backend with
  | div => simp [native] at refines
  | vis e k => simp [native] at refines
  | ret value =>
    have exactFrame : (WireFieldReader.observeResult JointFrame.fullFrameView value).toOption = model.toOption :=
      Result.ok_injective (by simpa only [native, bind_ok] using refines)
    have mapped : (WireFieldReader.observeResult (decodedCore ∘ JointFrame.fullFrameView) value).toOption =
        ((WireFieldReader.observeResult JointFrame.fullFrameView value).toOption.map decodedCore) := by
      cases value <;> rfl
    simp only [bind_ok, mapped, exactFrame]

end JointFrame

#print axioms JointFrame.native_installed_frame
