import TowerWireFirstRead
import TowerWireEnvelopeNative

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver

/-- Exact main-opening decoding, including refusals, at the public geometry. -/
theorem decode_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tags : Role → MTag) (first : tower_first.Geometry) (First : FirstGeo)
    (aPin : colsOf first.a = First.a.cols) (hPin : colsOf first.h = First.h.cols)
    (rounds : first.rounds.val = First.k) (aBounds : ColumnBounds first.a) (hBounds : ColumnBounds first.h)
    (depths : first.a.depth.val = first.h.depth.val)
    (later : tower_wire.LaterGeometry) (Later : LaterGeo)
    (w2 : colsOf later.w2 = Later.w2.cols) (w3 : colsOf later.w3 = Later.w3.cols)
    (w4 : colsOf later.w4 = Later.w4.cols)
    (rounds2 : later.rounds2.val = Later.w2.rowVars) (rounds3 : later.rounds3.val = Later.w3.rowVars)
    (message : later.message_words.val = Later.w4.width) (pads : later.pad_words.val = Later.w4.pads)
    (depth2 : later.w2.depth.val ≤ 30) (depth3 : later.w3.depth.val ≤ 30) (depth4 : later.w4.depth.val ≤ 30)
    (aRoot hRoot : Array U8 32#usize) (wire : Slice U8) :
    ValueRefines (tower_wire.decode step hash first later ((tags First.a.role).leaf.map ofExecDig)
      ((tags First.a.role).node.map ofExecDig) ((tags First.h.role).leaf.map ofExecDig)
      ((tags First.h.role).node.map ofExecDig) aRoot hRoot wire) towerOf
      (decodeTower Later (firstDecodeR lrV2 H tags First (toExecDig aRoot) (toExecDig hRoot))
        (toExecBytes wire.val)) := by
  rw [envelope_normalized]
  exact envelope_refines _ _
    (first_decode_refines step hash H agrees platform tags first First aPin hPin rounds
      aBounds hBounds depths aRoot hRoot)
    later Later (tail_refines later Later w2 w3 w4 rounds2 rounds3 message pads depth2 depth3 depth4) wire

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.decode_refines
