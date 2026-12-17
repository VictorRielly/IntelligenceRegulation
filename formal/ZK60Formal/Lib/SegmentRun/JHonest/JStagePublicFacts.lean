/-
The public J facts at the installed endpoint verifiers (`InstalledCover28Base.inInstanceV`, `outInstanceV`) that the
writer-success lemmas take as premises: `DimOf`, `lay.logN = pub.lt`, `ed.encCols ≤ 2^64`, `InEncodeHonest.GroupBoundsOk`
and `OutRetainedHonest.OutBoundsOk`.

They are closed evaluations: the installed stage dimensions (`shdP_stgDim`, `shdP_epDim`), the installed layouts' row
counts (`shdP_incLay_nums`, `shdP_outcLay_nums`: IN-C `A` 41 rows, `H` 76; OUT-C `A` 76, `H` 38) and the stage
geometry's mask group (`256` columns of `2 ns + 4` words at depth `12`). None depends on the statement or the sample.

Non-vacuity: the facts hold at every `ShieldInstance`, the shape `ShieldInstanceOk` fixes included. Failure fixture:
a stage dimension whose rate is not `2^logN + checks` is not `DimOf`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base
import ZK60Formal.Lib.SegmentRun.JHonest.OutRetainedHonest
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.JStagePublicFacts

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest.WriterShape (DimOf)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)

theorem inV_eq (P : NativeWiring.ShieldInstance) :
    inInstanceV P = shdP_incV P.stageTag P.statement P.embeddingDigest P.embeddingFold P.inRow := rfl

theorem outV_eq (P : NativeWiring.ShieldInstance) :
    outInstanceV P = shdP_outcV P.stageTag P.statement P.weightsDigest P.outRow P.verdict := rfl

theorem stgDim_dimOf : DimOf 12 shdP_stgDim := ⟨rfl, by decide⟩

theorem epDim_dimOf : DimOf 8 shdP_epDim := ⟨rfl, by decide⟩

/-- **IN-C public facts**: `DimOf` for the stage and endpoint dimensions, `lay.logN = pub.lt`, the endpoint's
encoded column count below `2^64`. -/
theorem inV_facts (P : NativeWiring.ShieldInstance) :
    DimOf (inInstanceV P).pub.lt (inInstanceV P).blk ∧ DimOf (inInstanceV P).pub.epLogN (inInstanceV P).ed ∧
      (inInstanceV P).lay.logN = (inInstanceV P).pub.lt ∧ (inInstanceV P).ed.encCols ≤ 2 ^ 64 := by
  rw [inV_eq]
  refine ⟨stgDim_dimOf, epDim_dimOf, rfl, ?_⟩
  show shdP_epDim.encCols ≤ 2 ^ 64
  decide

/-- **OUT-C public facts**: `DimOf` for the stage dimension and `lay.logN = pub.lt`. -/
theorem outV_facts (P : NativeWiring.ShieldInstance) :
    DimOf (outInstanceV P).pub.lt (outInstanceV P).blk ∧ (outInstanceV P).lay.logN = (outInstanceV P).pub.lt := by
  rw [outV_eq]
  exact ⟨stgDim_dimOf, rfl⟩

private theorem limit_ok (count rows depth : ℕ) (h0 : 0 < count) (hr : 0 < rows) (hd : depth ≤ 30)
    (hb : count * (8 + (rows * 8 + 32) + 32 * depth) < 2 ^ 32) :
    ∃ lim, OutWire.jOutColumnsLimit count rows depth = .ok lim ∧ lim < 2 ^ 32 := by
  refine ⟨count * (8 + (rows * 8 + 32) + 32 * depth), ?_, hb⟩
  unfold OutWire.jOutColumnsLimit
  have h1 : ¬ (count = 0 ∨ rows = 0 ∨ 30 < depth) := by omega
  have hp : ¬ 2 ^ 64 ≤ rows * 8 + 32 := by
    have : count * (rows * 8 + 32) ≤ count * (8 + (rows * 8 + 32) + 32 * depth) := Nat.mul_le_mul_left _ (by omega)
    have : rows * 8 + 32 ≤ count * (rows * 8 + 32) := Nat.le_mul_of_pos_left _ h0
    omega
  have hn : ¬ 2 ^ 64 ≤ count * (8 + (rows * 8 + 32) + 32 * depth) := by omega
  rw [ite_eq_right h1, ite_eq_right hp, ite_eq_right hn]

/-- **IN-C group bounds**: each retained group of the installed IN-C geometry has a native bound below `2^32`. -/
theorem inV_groupBounds (P : NativeWiring.ShieldInstance) : InEncodeHonest.GroupBoundsOk (inInstanceV P) := by
  obtain ⟨ha, hh, -, hgs⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  have hns : (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).ns = 4 := by
    have h1 : (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.length =
        (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).ns := by
      simp [Lay.geomSlots, Lay.ns]
    rw [← h1, hgs]
    rfl
  intro i d hd
  rw [inV_eq] at hd
  match i, hd with
  | 0, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit Block.W16R2.maskQ
      (2 * (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).ns + 4) Block.W16R2.maskPath =
        .ok lim ∧ lim < 2 ^ 32
    rw [hns]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | 1, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit 256 (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).aRows 14 = .ok lim ∧ lim < 2 ^ 32
    rw [ha]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | 2, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit 256 (incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).hRows 14 = .ok lim ∧ lim < 2 ^ 32
    rw [hh]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | 3, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit 256 6 11 = .ok lim ∧ lim < 2 ^ 32
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | n + 4, hd => cases hd

/-- **OUT-C group bounds**: each retained group of the installed OUT-C geometry has a native bound below `2^32`. -/
theorem outV_bounds (P : NativeWiring.ShieldInstance) : OutRetainedHonest.OutBoundsOk (outInstanceV P) := by
  obtain ⟨ha, hh, -, hgs⟩ := shdP_outcLay_nums P.statement P.weightsDigest
  have hns : (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).ns = 8 := by
    have h1 : (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).geomSlots.length =
        (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).ns := by
      simp [Lay.geomSlots, Lay.ns]
    rw [← h1, hgs]
    rfl
  intro i d hd
  rw [outV_eq] at hd
  match i, hd with
  | 0, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit Block.W16R2.maskQ
      (2 * (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).ns + 4) Block.W16R2.maskPath =
        .ok lim ∧ lim < 2 ^ 32
    rw [hns]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | 1, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit 256 (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).aRows 14 = .ok lim ∧ lim < 2 ^ 32
    rw [ha]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | 2, hd =>
    cases hd
    show ∃ lim, OutWire.jOutColumnsLimit 256 (outcLay (shdP_outcPub P.statement P.weightsDigest) 14).hRows 14 = .ok lim ∧ lim < 2 ^ 32
    rw [hh]
    exact limit_ok _ _ _ (by decide) (by decide) (by decide) (by decide)
  | n + 3, hd => cases hd

/-! ## Non-vacuity and failure fixture -/

/-- Failure fixture: a stage dimension whose rate is not `2^12 + checks` is not `DimOf 12`. -/
theorem badRate_not_dimOf : ¬ DimOf 12 ⟨256, 2 ^ 12, 2 ^ 14, 14⟩ := by
  rintro ⟨h, -⟩
  have := congrArg Dim.vec h
  revert this
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dim
  premises d := d = shdP_stgDim
  honestAccepts d := DimOf 12 d

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨shdP_stgDim, rfl, stgDim_dimOf⟩

end ZK60.Lib.SegmentRun.JHonest.JStagePublicFacts
