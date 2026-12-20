import FrontierFinishNative
import FrontierGeometryInstalled

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierExpand

open ZK60.Exec ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR readInitialLevelR)
open private sortedUnique rdPosition readParentLevel from
  ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

def expandModel (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    Except String (List UInt8) := do
  let _ ← jOutColumnsLimit D.count D.rows D.depth
  let (positions, rest) ← rdMany (rdPosition D) D.count wire
  let selected := sortedUnique positions
  let (records, tree, rest) ← readInitialLevelR lrV2 H tag D selected rest
  let (_, tree, ending) ← (List.range D.depth).foldlM
    (fun state level => readParentLevel H tag level state) (selected, tree, rest)
  FrontierFinish.finishModel D positions records tree ending root

theorem expandR_staged (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    expandR lrV2 H tag D root wire = expandModel H tag D root wire := by
  rfl

end SlotVerify.FrontierExpand

#print axioms SlotVerify.FrontierExpand.expandR_staged
