/-
`MaskTrueJ.ShapeOk` (the public slot shape bounds `slot_accTrue` reads) at J's three stages, by closed evaluation of
the installed slot lists, as `SlotArithJ`'s degree bounds:

* `inc_shapeOk`: IN-C, slots `0..3`, at every draw context and endpoint log;
* `outc_shapeOk`: OUT-C, slots `0..7`;
* `blk_shapeOk`: every block, slots `0..22`, from `ShieldU1Run`.

Non-vacuity: the facts are closed (witness: IN-C's list); failure fixture: past the schedule (`(0, 0, 0)`) the slot
has no variables, so `0 < slotN` fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ShapeOkJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify
open ZK60.HonestClassify (slotN slotD)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ (five_lt_gP)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ (ShapeOk)

/-- The closed shape facts of one slot triple `(m, k, d)`. -/
def TripleOk (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 + t.2.1 ∧ t.1 + t.2.1 < 64 ∧ (t.1 + t.2.1) * t.2.2 + 2 ≤ 512 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ 5

instance (t : ℕ × ℕ × ℕ) : Decidable (TripleOk t) := by unfold TripleOk; infer_instance

theorem shapeOk_of (S : ℕ) (Q : BlockParams) (s : ℕ) (hs : s < S) (h : TripleOk (slotShape Q s)) :
    ShapeOk S Q s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨hs, h1, h2, h3, h4, lt_of_le_of_lt h5 five_lt_gP⟩

private theorem incList_ok : ∀ i < 4,
    TripleOk (([(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] : List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)) := by
  decide

private theorem outcList_ok : ∀ i < 8,
    TripleOk (([(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] :
      List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)) := by
  decide

private theorem blkList_ok : ∀ i < 23, TripleOk (Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0)) := by
  decide

/-- **IN-C shape bounds** at every draw context and endpoint log. -/
theorem inc_shapeOk (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e : ℕ → ℕ) :
    ∀ i < 4, ShapeOk 4 (StageV.atLog ((inInstanceV P).bp cx) (e i)) i := by
  intro i hi
  obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  refine shapeOk_of 4 _ i hi ?_
  change TripleOk ((incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.getD i (0, 0, 0))
  rw [hsl]
  exact incList_ok i hi

/-- **OUT-C shape bounds.** -/
theorem outc_shapeOk (P : NativeWiring.ShieldInstance) :
    ∀ i < 8, ShapeOk 8 (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) i := by
  intro i hi
  obtain ⟨_, _, _, hsl⟩ := shdP_outcLay_nums P.statement P.weightsDigest
  refine shapeOk_of 8 _ i hi ?_
  change TripleOk ((outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).geomSlots.getD i
    (0, 0, 0))
  rw [rc_outcLay_verdict, hsl]
  exact outcList_ok i hi

/-- **Block shape bounds**, every block, from the run's shape. -/
theorem blk_shapeOk (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ∀ i < 23, ShapeOk 23 (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i := by
  intro i hi
  have hs := ZK60.HonestShieldU1.shdU1_Pk0_slots P.stageTag P.ioIn P.ioOut P.checkOpening P.statement hR k.val
    k.isLt
  refine shapeOk_of 23 _ i hi ?_
  change TripleOk ((ZK60.ProtocolClassify.shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement
    k.val).geom.slots.getD i (0, 0, 0))
  rw [hs]
  exact blkList_ok i hi

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ
  premises t := t = (8, 1, 3)
  honestAccepts t := TripleOk t ∧ ¬ TripleOk (0, 0, 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8, 1, 3), rfl, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JHonest.ShapeOkJ
