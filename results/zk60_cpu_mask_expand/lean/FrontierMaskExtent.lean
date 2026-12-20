import FrontierExtentModel
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWire

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierRestore

open ZK60.Exec (HIn Dig MTag)
open ZK60.Exec.Block (Geom)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)

/-- The exact model-side extent field required by the frame reader's MaskExpansionModels. -/
theorem mask_expansion_extent (H : HIn → Dig) (tag : MTag) (g : Geom)
    (root : Dig) (wire restored : List UInt8) (bytes : Nat)
    (geometry : retainedMaskExtent g = .ok bytes)
    (accepted : expandR lrV2 H tag (maskColumns g) root wire = .ok restored) :
    restored.length ≤ bytes :=
  (expanded_exact_limit H tag (maskColumns g) root wire restored bytes geometry accepted).le

end SlotVerify.FrontierRestore

#print axioms SlotVerify.FrontierRestore.mask_expansion_extent
