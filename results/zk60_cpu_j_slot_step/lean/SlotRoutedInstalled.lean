import SlotRoutedStep
import SlotEndpointProjection
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoWireJ

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block (BlockParams Hist Acc)
open ZK60.J (blocks)
open ZK60.J.Blk (jSlotStep)
open SlotVerify.Endpoint (EndpointGeometry project slot_project routesEveryDefinition)
open SlotVerify.Whole (proofOf)

def compactEndpoint : EndpointGeometry := ⟨12, 8, 133⟩

theorem installedRoutesMatch (block : Fin blocks) : RoutesMatch ⟨true, true⟩ block.val := by
  exact ⟨by rw [ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_site_in]; rfl,
    by rw [ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_site_out]; rfl⟩

/-- The endpoint projection from the shipped compact dimensions to the installed
model preserves the routed transition and its whole returned record. -/
theorem output_project (H : HIn → Dig) (P : BlockParams) (i o k slot : Nat) (hist : Hist)
    (names : U32 → String) (proof : Proof) (acc : Acc) (t : Tr) (out : NativeResult)
    (routing : routesEveryDefinition P k)
    (matched : modelRoutedResult (project P compactEndpoint i o) slot names proof out =
      jSlotStep H (project P compactEndpoint i o) k slot hist (proofOf proof) acc t) :
    modelRoutedResult P slot names proof out = jSlotStep H P k slot hist (proofOf proof) acc t := by
  have sameModel :
      modelRoutedResult P slot names proof out =
        modelRoutedResult (project P compactEndpoint i o) slot names proof out := by
    rcases out with ⟨outcome, tr, after⟩
    cases outcome <;> rfl
  rw [sameModel, matched]
  exact slot_project H P compactEndpoint i o k slot hist (proofOf proof) acc t (fun df h => routing slot _ _ df h)

end SlotVerify.Routed

#print axioms SlotVerify.Routed.installedRoutesMatch
#print axioms SlotVerify.Routed.output_project
