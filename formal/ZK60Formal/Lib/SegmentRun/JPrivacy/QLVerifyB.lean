/-
The shared query-log model of the honest prover, part 42: shape facts for the receipt verifier's budget.

* `jValidates_slots`: a frame the shape check accepts has the geometry's slot count;
* **`decodeBlockOC_slots`**: every frame the block decoder by queries returns, on any answers, has `g.slots.length`
  slots (`AllRet`); **`vDecFrameOC_slots`**: the same for `QLVerify.vDecFrameOC` at block `k` (`(Pb k).geom`), the
  shape fact `PF` the generic budget (`QLVAcc.BoundedBy.decodeFrameP`) asks for the block slot loop.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at block index `blocks` (past the schedule) the frame decoder by queries
refuses with no query (the failure control) and its shape fact holds.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVerify

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVerifyB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.J.Blk (JFrame jValidates jCoreOf)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (decodeBlockOC qvJDecode)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vDecFrameOC ncDecFrame_past)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)

variable {PublicBlock : Type} {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem jValidates_slots (g : Geom) (mt : ℕ) (f : JFrame) (h : jValidates g mt f = true) :
    f.slots.length = g.slots.length := by
  unfold jValidates at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- **Every frame the block decoder returns has the geometry's slot count.** -/
theorem decodeBlockOC_slots (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) :
    AllRet (fun e => ∀ v, e = .ok v → v.1.slots.length = g.slots.length)
      (decodeBlockOC lo tag g rev2 k binding start bytes) := by
  unfold decodeBlockOC qvJDecode
  split
  · exact allRet_ret fun v hv => by cases hv
  · split_ifs
    · exact allRet_ret fun v hv => by cases hv
    · refine allRet_bind (allRet_true _) fun x _ => ?_
      rcases x with e | ⟨r, rest⟩
      · exact allRet_ret fun v hv => by cases hv
      · refine allRet_ret fun v hv => ?_
        dsimp only at hv
        split_ifs at hv with h1 h2
        · cases hv
          exact jValidates_slots g _ r.1 h2

/-- **Every frame the frame decoder by queries returns has block `k`'s slot count.** -/
theorem vDecFrameOC_slots (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (k : ℕ) (bytes : List UInt8)
    (b s : Dig) :
    AllRet (fun o => ∀ v, o = some v → v.1.1.slots.length = (Pb k).geom.slots.length)
      (vDecFrameOC lo V Pb k bytes b s) := by
  unfold vDecFrameOC
  split_ifs with h1 hk
  · refine allRet_bind (decodeBlockOC_slots lo _ _ _ _ _ _ _) fun x hx => allRet_ret fun v hv => ?_
    rcases x with e | ⟨dec, ending⟩
    · cases hv
    · cases hv
      exact hx _ rfl
  · exact allRet_ret fun v hv => by cases hv
  · exact allRet_ret fun v hv => by cases hv

section NonVac

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = blocks
  honestAccepts k := ∀ (V : PublicInstance Unit) (Pb : ℕ → BlockParams) (bytes : List UInt8) (b s : Dig),
    vDecFrameOC (L := 64) lrV2OC V Pb k bytes b s = .ret none ∧
    AllRet (fun o => ∀ v, o = some v → v.1.1.slots.length = (Pb k).geom.slots.length)
      (vDecFrameOC (L := 64) lrV2OC V Pb k bytes b s)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨blocks, rfl, fun V Pb bytes b s => ⟨ncDecFrame_past V Pb bytes b s, vDecFrameOC_slots lrV2OC V Pb blocks bytes b s⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVerifyB
