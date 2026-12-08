/-
The 28-cursor cover specification on the restated covers (`sealedCover28SpecB`), replacing
`InstalledCover28Sealed.sealedCover28Spec`'s use of the defective `HonestSampleDetOk`.

Each refusing reachable cursor fires a site of the same extractor family (`InstalledCover28Sealed.siteExtractor`):
IN-C by `InCoverB.inc_cover_of_detOkB`, block `k` by `BlkCoverK.blk_cover_of_detOkK`, OUT-C by
`OutCoverB.outc_cover_of_detOkB`. The premise bundle is `SealedPremisesB`: the public instance facts
(`ShieldInstanceOk`), the honest-sample predicate without the defective clauses (`HonestSampleDetOkB`), the corrected
tower input (`TowerOkJK`, the one temporary input) and the tower witness facts (`TowerFactsJ`). As in the original
spec, a sample outside the bundle fires the reserved site `(c, 2, 0)`; the sealed bound charges that event to the
honest sample distribution, under which it has measure zero.

Non-vacuity: the reserved-site disjunct fires on a sample outside the bundle (`sealedSiteFiresB_of_not`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Sealed
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverB
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverK
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverB

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.SealedCoverB

open ZK60 ZK60.Exec
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB (HonestSampleDetOkB)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerOkJK)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts (TowerFactsJ)

/-- **The premise bundle of the restated covers** at `(P, t0, s)`. -/
def SealedPremisesB (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ShieldInstanceOk P ∧ HonestSampleDetOkB P t0 s ∧ TowerOkJK P t0 s ∧ TowerFactsJ P t0 s

/-- Site firing predicate: the reserved site `(c, 2, 0)` outside the bundle, or the site's extractor fires. -/
noncomputable def sealedSiteFiresB (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ SealedPremisesB P t0 s) ∨
    extractorFires P (InstalledCover28Sealed.siteExtractor P t0 c kind idx) s

/-- **The 28-cursor cover on the restated covers.** -/
noncomputable def sealedCover28SpecB (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledCover28Spec P t0 where
  fires := sealedSiteFiresB P t0
  cover c s st hc hr htr hstep := by
    by_cases hOk : SealedPremisesB P t0 s
    · obtain ⟨hPOk, hSOk, hTowerOk, hFacts⟩ := hOk
      cases c with
      | done => exact absurd rfl hc
      | inC =>
        obtain ⟨kind, idx, hfire⟩ := InCoverB.inc_cover_of_detOkB P t0 s st hr htr hPOk hSOk hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | block k =>
        obtain ⟨kind, idx, hfire⟩ :=
          BlkCoverK.blk_cover_of_detOkK P t0 k s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | outC =>
        obtain ⟨kind, idx, hfire⟩ :=
          OutCoverB.outc_cover_of_detOkB P t0 s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr hfire⟩
    · refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, Or.inl ⟨hc, rfl, rfl, hOk⟩⟩
      cases c with
      | done => exact absurd rfl hc
      | inC => decide
      | block k => simp [cursorSiteCounts]
      | outC => decide

/-- The reserved site fires on a sample outside the bundle. -/
theorem sealedSiteFiresB_of_not (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ¬ SealedPremisesB P t0 s) :
    sealedSiteFiresB P t0 .outC ⟨2, by decide⟩ ⟨0, by decide⟩ s :=
  Or.inl ⟨by simp, rfl, rfl, h⟩

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      ¬ SealedPremisesB P t0 s → sealedSiteFiresB P t0 .outC ⟨2, by decide⟩ ⟨0, by decide⟩ s) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨sealedSiteFiresB_of_not, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.SealedCoverB
