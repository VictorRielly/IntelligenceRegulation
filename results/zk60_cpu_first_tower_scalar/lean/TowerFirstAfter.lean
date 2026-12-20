import TowerFoldModel
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000

namespace TowerFold

open ZK60.Exec (Dig HIn Tr MTag Fp2 ascii)
open ZK60.B6b.TowerExec (FirstGeo BlockSrc WTerm FirstRungP Batch Role claimBatch oldCols firstBatchW blockT3)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule oldColsR firstBlockReplayR)

/-- The native opening sampler starts at the transcript returned by the first scalar fold. -/
def replayAfterScalar (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)
    (G : FirstGeo) (nttLog : Nat) (allowZero : Bool) (aRoot hRoot : Dig) (p : FirstRungP)
    (weighted : List WTerm) (out : Fp2 × List Fp2 × Fp2 × Tr) : Option Batch := do
  let (eps, point, target, t) := out
  let (positions, t) ← (t.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices
    H G.a.checks G.a.domain
  guard (positions.length = p.cols.length)
  let opened ← oldColsR lr H tags G aRoot hRoot point positions p.cols
  firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t target opened) (ascii "b6b-w2-bat-weights") eps
    target point weighted opened allowZero

end TowerFold
