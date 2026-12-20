import FrontierWireNative
import FrontierMaskExtent

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierWire

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag)
open ZK60.Exec.Block (Geom)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns)
open D102.TranscriptBridge (toExecBytes)
open private WireFieldReader.observeResult from WireFieldReaderBridge

/-- Exact installed count/path constants, with the row count supplied by the frame layout. -/
def maskExpansion {Backend : Type} (step : StepHash Backend) (tag : MTag) :
    wire_field_reader.MaskExpansion Backend where
  expand hash rows root wire := frontier_wire.expand step hash
    (tag.leaf.map ofExecDig) (tag.node.map ofExecDig) 256#usize rows 12#usize root wire

/-- Both published expansion fields follow from the actual native expander and existing layout pins. -/
theorem mask_expansion_models {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tag : MTag) (layout : wire_field_reader.FrameLayout) (g : Geom)
    (placed : JointFrame.FrameLayoutModels layout g) :
    JointFrame.MaskExpansionModels (maskExpansion step tag) hash layout g
      (expandR lrV2 H tag (maskColumns g)) := by
  refine ⟨?_, FrontierRestore.mask_expansion_extent H tag g⟩
  intro root wire
  obtain ⟨result, native, model⟩ := expand_wire_refines step hash H agrees platform tag
    256#usize layout.mask_rows 12#usize root wire
  refine ⟨result, native, ?_⟩
  have geometry : ZK60.Lib.SegmentRun.JHonest.RetainedFrontier.Columns.mk
      (256#usize).val layout.mask_rows.val (12#usize).val = maskColumns g := by
    simp only [maskColumns, placed.count, placed.depth, placed.maskRows]
    rfl
  have digest : toExecDig root = JointFrame.frameDigest root := by
    apply Subtype.ext
    rfl
  simpa only [geometry, digest] using model

end SlotVerify.FrontierWire

#print axioms SlotVerify.FrontierWire.mask_expansion_models
