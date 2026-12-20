import TowerWireFirstHeader
import TowerWireFirstDecodeFactor

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval
open D102.TranscriptBridge (toExecBytes)
open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver
open ZK60.Lib.SegmentRun.JHonest

theorem first_read_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tags : Role → MTag) (g : tower_first.Geometry) (G : FirstGeo)
    (aPin : colsOf g.a = G.a.cols) (hPin : colsOf g.h = G.h.cols)
    (rounds : g.rounds.val = G.k) (aBounds : ColumnBounds g.a) (hBounds : ColumnBounds g.h)
    (depths : g.a.depth.val = g.h.depth.val) (aRoot hRoot : Array U8 32#usize) (wire : Slice U8) :
    ValueRefines (firstReadNative step hash g (tags G.a.role) (tags G.h.role) aRoot hRoot wire)
      firstOf (firstReadModel H tags G (toExecDig aRoot) (toExecDig hRoot) (toExecBytes wire.val)) := by
  obtain ⟨aCount, _, _⟩ := geometry_fields g.a G.a aPin
  obtain ⟨hCount, _, _⟩ := geometry_fields g.h G.h hPin
  unfold firstReadNative firstReadModel
  by_cases counts : G.a.checks = G.h.checks
  · have nativeCounts : g.a.count = g.h.count := UScalar.eq_of_val_eq (by omega)
    simp only [bne_iff_ne, ne_eq, nativeCounts, not_true_eq_false, ↓reduceIte]
    rw [if_pos counts]
    refine bind_value_refines _ _ (fun bytes : Slice U8 => toExecBytes bytes.val) firstOf _
      (fun rest => do
        let (root, rest) ← rdDig rest
        let (fold, rest) ← rdFold G.k rest
        firstHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot) root fold rest) ?_ ?_
    · let expected : Array U8 8#usize := Array.make 8#usize
        [72#u8, 76#u8, 66#u8, 54#u8, 66#u8, 70#u8, 48#u8, 49#u8]
      have expectedValue : toExecBytes expected.val = BlockFirstWire.magic := by decide +kernel
      obtain ⟨out, ran, same⟩ := magic_refines wire expected
      refine ⟨out, ?_, ?_⟩
      · simpa only [expected] using ran
      · simpa only [expectedValue] using same
    · intro rest
      refine bind_value_refines _ _
        (fun pair : Array U8 32#usize × Slice U8 => (toExecDig pair.1, toExecBytes pair.2.val))
        firstOf _ (fun rootCut => do
          let (fold, rest) ← rdFold G.k rootCut.2
          firstHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot) rootCut.1 fold rest)
        (digest_refines rest) ?_
      intro rootCut
      rcases rootCut with ⟨root, rest⟩
      refine bind_value_refines _ _
        (fun pair : tower_read.Fold × Slice U8 => (foldOf pair.1, toExecBytes pair.2.val))
        firstOf _ (fun foldCut =>
          firstHeaderModel H tags G (toExecDig aRoot) (toExecDig hRoot) (toExecDig root)
            foldCut.1 foldCut.2) ?_ ?_
      · simpa only [ValueRefines, readView, rounds] using fold_refines g.rounds rest
      · intro foldCut
        exact first_header_refines step hash H agrees platform tags g G aPin hPin aBounds hBounds
          (by omega) depths aRoot hRoot root foldCut.1 foldCut.2
  · have nativeCounts : g.a.count ≠ g.h.count := UScalar.ne_of_val_ne (by omega)
    simp only [bne_iff_ne]
    rw [if_pos nativeCounts, if_neg counts]
    exact value_refused .Geometry firstOf

theorem first_decode_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (platform : System.Platform.numBits = 64)
    (tags : Role → MTag) (g : tower_first.Geometry) (G : FirstGeo)
    (aPin : colsOf g.a = G.a.cols) (hPin : colsOf g.h = G.h.cols)
    (rounds : g.rounds.val = G.k) (aBounds : ColumnBounds g.a) (hBounds : ColumnBounds g.h)
    (depths : g.a.depth.val = g.h.depth.val) (aRoot hRoot : Array U8 32#usize) (wire : Slice U8) :
    ValueRefines (tower_first.decode step hash g ((tags G.a.role).leaf.map ofExecDig)
      ((tags G.a.role).node.map ofExecDig) ((tags G.h.role).leaf.map ofExecDig)
      ((tags G.h.role).node.map ofExecDig) aRoot hRoot wire) firstOf
      (firstDecodeR lrV2 H tags G (toExecDig aRoot) (toExecDig hRoot)
        (toExecBytes wire.val)) := by
  rw [first_decode_normalized, ← first_read_model_eq]
  exact first_read_refines step hash H agrees platform tags g G aPin hPin rounds aBounds hBounds
    depths aRoot hRoot wire

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.first_read_refines
#print axioms SlotVerify.TowerWire.first_decode_refines
