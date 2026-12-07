/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `SealedCoverG` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The 28-cursor cover on the guarded predicate (`sealedCover28SpecG`, FINDING 7 option (a)).

`SealedCoverB.sealedCover28SpecB` with `HonestSampleDetOkB` replaced by the guarded `HonestDetOkGC.HonestSampleDetOkG3`
and the site family by `BlkAlphaSiteJ.siteExtractorA` (block `k`'s reserved kind-5 site `0` is its LogUp `α` site).
IN-C: `InCoverGC.inc_cover_of_detOkG`; block `k`: `BlkCoverGKC.blk_cover_of_detOkGA`; OUT-C:
`OutCoverGC.outc_cover_of_detOkG`; old-family sites carry over (`firesA_of_fires`). Same site counts, so the budget
`InstalledCover28.cursorSiteCounts` and the total `≤ εcTarget = 2^-40` are unchanged. A sample outside the premise
bundle `SealedPremisesG` fires the reserved site `(c, 2, 0)` as before.

Non-vacuity: the reserved-site disjunct fires on a sample outside the bundle (`sealedSiteFiresG_of_not`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverGC
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverGKC
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverGC

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.SealedCoverGC

open ZK60 ZK60.Exec
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC (HonestSampleDetOkG3)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (siteExtractorC firesC_of_firesA)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerOkJK)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts (TowerFactsJ)

/-- **The premise bundle of the restated covers** at `(P, t0, s)`. -/
def SealedPremisesG (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ShieldInstanceOk P ∧ HonestSampleDetOkG3 P t0 s ∧ TowerOkJK P t0 s ∧ TowerFactsJ P t0 s

/-- Site firing predicate: the reserved site `(c, 2, 0)` outside the bundle, or the site's extractor fires. -/
noncomputable def sealedSiteFiresG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ SealedPremisesG P t0 s) ∨
    extractorFires P (siteExtractorC P t0 c kind idx) s

/-- **The 28-cursor cover on the restated covers.** -/
noncomputable def sealedCover28SpecG (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledCover28Spec P t0 where
  fires := sealedSiteFiresG P t0
  cover c s st hc hr htr hstep := by
    by_cases hOk : SealedPremisesG P t0 s
    · obtain ⟨hPOk, hSOk, hTowerOk, hFacts⟩ := hOk
      cases c with
      | done => exact absurd rfl hc
      | inC =>
        obtain ⟨kind, idx, hfire⟩ := InCoverGC.inc_cover_of_detOkG P t0 s st hr htr hPOk hSOk hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | block k =>
        obtain ⟨kind, idx, hfire⟩ :=
          BlkCoverGKC.blk_cover_of_detOkGA P t0 k s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr (firesC_of_firesA P t0 (.block k) kind idx s hfire)⟩
      | outC =>
        obtain ⟨kind, idx, hfire⟩ :=
          OutCoverGC.outc_cover_of_detOkG P t0 s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr hfire⟩
    · refine ⟨⟨2, by decide⟩, ⟨0, ?_⟩, Or.inl ⟨hc, rfl, rfl, hOk⟩⟩
      cases c with
      | done => exact absurd rfl hc
      | inC => decide
      | block k => simp [cursorSiteCounts]
      | outC => decide

/-- The reserved site fires on a sample outside the bundle. -/
theorem sealedSiteFiresG_of_not (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ¬ SealedPremisesG P t0 s) :
    sealedSiteFiresG P t0 .outC ⟨2, by decide⟩ ⟨0, by decide⟩ s :=
  Or.inl ⟨by simp, rfl, rfl, h⟩

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      ¬ SealedPremisesG P t0 s → sealedSiteFiresG P t0 .outC ⟨2, by decide⟩ ⟨0, by decide⟩ s) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨sealedSiteFiresG_of_not, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.SealedCoverGC
