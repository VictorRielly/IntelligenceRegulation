/-
Reuse the existing W16R2 coefficient-form M opening and interpolation
PCS sender for J's legacy endpoint openings. Roots in the stage header
and the opening algorithm are projected from the same witness tables.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
import ZK60Formal.HonestOpenFields

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OpeningBackends

open ZK60.Exec ZK60.Exec.StageV
open ZK60.HonestOpen (Table MTable rootOf mTab bOpen bMask)
open ZK60.Circuit (GF)

structure CommitShape where
  logN : ℕ
  depth : ℕ
  checks : ℕ

private def CommitShape.prm (g : CommitShape) : PcsPrm := ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩

def CommitShape.ofStage (logN : ℕ) (d : ZK60.Exec.Block.Dim) : CommitShape := ⟨logN, d.path, d.checks⟩

/-- Honest table opening at the same point/rate convention as `pcsAt`.
A mismatching committed root is refused before generating an opening. -/
def pcsFrom (H : HIn → Dig) (tag : MTag) (g : CommitShape) (table : Table)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr) : Except String Block.OpeningZk :=
  if g.depth < g.logN ∨ rootOf H tag g.depth table ≠ root then .error "endpoint table root or rate differs"
  else .ok (bOpen H tag g.prm g.depth table cs t).1

noncomputable def maskRootOf (H : HIn → Dig) (tag : MTag) (slots : ℕ) (table : MTable) : Dig :=
  rootOf H tag 12 (mTab slots (cosetPt (rootFp 12)) table)

/-- `maskField` reads the code over the 512 coefficient and 4096
commitment cosets, regardless of the endpoint's PCS width. -/
noncomputable def maskFrom (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (table : MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) : Except String Block.MaskOpening :=
  if maskRootOf H tag slots table ≠ root then .error "mask table root differs"
  else .ok (bMask H tag U hbij table slots fs t).1

structure StageTables where
  a : Table
  m : MTable
  h : List Fp2 → Table

structure EndpointAlgorithms where
  roots : EndpointSlotRoots
  openings : OwnedEndpoints.LocalOpenings

/-- IN and OUT differ only in their parameters and in the schedule
that supplies their actual head draws. A, H, and M are not independently
picked on the root-publishing and opening call paths. -/
noncomputable def endpointFrom (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (shape : CommitShape)
    (t : StageTables) : EndpointAlgorithms :=
  ⟨⟨rootOf H tag shape.depth t.a, maskRootOf H tag slots t.m, fun ch => rootOf H tag shape.depth (t.h ch)⟩,
    ⟨maskFrom H tag U hbij slots t.m, pcsFrom H tag shape t.a, fun ch => pcsFrom H tag shape (t.h ch)⟩⟩

def tokenFrom (H : HIn → Dig) (tag : MTag) (V : IncV) (endpoint : Table) :
    Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk :=
  pcsFrom H tag (CommitShape.ofStage V.pub.epLogN V.ed) endpoint

private def toyDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def toyHash : HIn → Dig := fun _ => toyDig 3
private def toy (wrong : Bool) : Except String ℕ := do
  let table : Table := ⟨[[Fp.new 3, Fp.new 5, Fp.new 7]], fun _ => [Fp.new 11], fun _ => toyDig 13⟩
  let o ← pcsFrom toyHash .legacy ⟨1, 2, 1⟩ table (toyDig (if wrong then 31 else 3)) [] (Tr.new toyHash [])
  .ok o.columns.length

set_option maxRecDepth 8192 in
theorem pcsRoot_fixture : toy false = .ok 1 ∧ toy true = .error "endpoint table root or rate differs" := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b := toy b = .ok 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, pcsRoot_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.OpeningBackends
