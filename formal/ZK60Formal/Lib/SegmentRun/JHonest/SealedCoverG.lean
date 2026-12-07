/-
The 28-cursor cover on the guarded predicate (`sealedCover28SpecG`, FINDING 7 option (a)).

`SealedCoverB.sealedCover28SpecB` with `HonestSampleDetOkB` replaced by the guarded `HonestDetOkG.HonestSampleDetOkG`
and the site family by `BlkAlphaSiteJ.siteExtractorA` (block `k`'s reserved kind-5 site `0` is its LogUp `α` site).
IN-C: `InCoverG.inc_cover_of_detOkG`; block `k`: `BlkCoverGK.blk_cover_of_detOkGA`; OUT-C:
`OutCoverG.outc_cover_of_detOkG`; old-family sites carry over (`firesA_of_fires`). Same site counts, so the budget
`InstalledCover28.cursorSiteCounts` and the total `≤ εcTarget = 2^-40` are unchanged. A sample outside the premise
bundle `SealedPremisesG` fires the reserved site `(c, 2, 0)` as before.

Non-vacuity: the reserved-site disjunct fires on a sample outside the bundle (`sealedSiteFiresG_of_not`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverG
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverGK
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverG

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.SealedCoverG

open ZK60 ZK60.Exec
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkG (HonestSampleDetOkG)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (siteExtractorA firesA_of_fires)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerOkJK)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts (TowerFactsJ)

/-- **The premise bundle of the restated covers** at `(P, t0, s)`. -/
def SealedPremisesG (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ShieldInstanceOk P ∧ HonestSampleDetOkG P t0 s ∧ TowerOkJK P t0 s ∧ TowerFactsJ P t0 s

/-- Site firing predicate: the reserved site `(c, 2, 0)` outside the bundle, or the site's extractor fires. -/
noncomputable def sealedSiteFiresG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (s : NativeWiring.NativeSample) : Prop :=
  (c ≠ .done ∧ kind.val = 2 ∧ idx.val = 0 ∧ ¬ SealedPremisesG P t0 s) ∨
    extractorFires P (siteExtractorA P t0 c kind idx) s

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
        obtain ⟨kind, idx, hfire⟩ := InCoverG.inc_cover_of_detOkG P t0 s st hr htr hPOk hSOk hstep
        exact ⟨kind, idx, Or.inr (firesA_of_fires P t0 .inC kind idx s hfire)⟩
      | block k =>
        obtain ⟨kind, idx, hfire⟩ :=
          BlkCoverGK.blk_cover_of_detOkGA P t0 k s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr hfire⟩
      | outC =>
        obtain ⟨kind, idx, hfire⟩ :=
          OutCoverG.outc_cover_of_detOkG P t0 s st hr htr hPOk hSOk hTowerOk hFacts hstep
        exact ⟨kind, idx, Or.inr (firesA_of_fires P t0 .outC kind idx s hfire)⟩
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

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := ∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
    ¬ SealedPremisesG P t0 s → sealedSiteFiresG P t0 .outC ⟨2, by decide⟩ ⟨0, by decide⟩ s

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, sealedSiteFiresG_of_not⟩

end ZK60.Lib.SegmentRun.JHonest.SealedCoverG
