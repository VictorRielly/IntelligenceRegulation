/-
All corrected completeness sites, with only the active opening anchors
kept as a named temporary parameter. Padding sites use no-query models.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCollSiteJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteNoneJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteHeadsJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInHeadJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInSlotJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteBlkCurJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteSumBlkJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SolCompSitesJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_obind disc_mono_e)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ (inCurAt inHeadAt inSlotCurR_eq inCurS inCurS_run inCurS_key disc_inCurS
  inCurB inCurOC_bounded inCurB_le)
open ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ (loopB_snoc)
open ZK60.Lib.SegmentRun.JHonest.SiteOutCurJ (outCurAt outHeadAt outSlotCurR_eq outCurS outCurS_run outCurS_key
  disc_outCurS outCurB outCurOC_bounded outCurB_le)
open ZK60.Lib.SegmentRun.JHonest.SiteSumJ (scSiteAt scSiteOC scSiteOC_run scSiteOC_bounded disc_scSiteOC
  scSiteOC_key pairE_unitDeg)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

open ZK60.Lib.SegmentRun.JHonest.SolCollCoreJ
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (CollSpec)
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor)
open ZK60.Lib.SegmentRun.JHonest.SiteSumIOJ (inCurB_step3 outCurB_step3 jStPB_ctx)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

open ZK60.Lib.SegmentRun.JHonest.SolCollSiteJ

/-- Exactly the active opening indices; collision and padding indices are excluded. -/
def IsOpeningSite : Cursor → Fin 7 → ℕ → Prop
  | .inC, kind, i => kind.val = 0 ∨ (kind.val = 1 ∧ i < 32772)
  | .outC, kind, i => kind.val = 0 ∨ (kind.val = 1 ∧ i < 24002)
  | _, _, _ => False

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The temporary, named opening-model input, at the original opening extractors and S's actual objects. -/
def OpeningSitesS : Prop :=
  ∀ (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)), IsOpeningSite c kind idx.val →
      ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase
        (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv c kind idx M

variable (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Transfer an existing family member without changing any of its four obligations. -/
theorem noncollision_model (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hc : CollFireJ.collSlot c kind idx.val = none)
    (h : ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv c kind idx M) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv c kind idx M := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, siteOkPrefix_noncollision Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx hc M hM⟩

/-- Every cursor and kind is covered; only active opening sites remain a temporary input. -/
theorem allSites (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (hOpen : OpeningSitesS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)) :
    ∀ c kind idx, ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv c kind idx M := by
  intro c kind idx
  cases c with
  | inC =>
    cases hc : CollFireJ.collSlot .inC kind idx.val with
    | some bq =>
      obtain ⟨b, q⟩ := bq
      exact inCollisionSites Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks kind idx b q hc
    | none =>
      apply noncollision_model Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .inC kind idx hc
      fin_cases kind
      · exact hOpen tok v hv .inC 0 idx (Or.inl rfl)
      · by_cases hp : 32781 ≤ idx.val
        · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .inC 1 idx
            (Or.inl ⟨rfl, hp⟩)
        · have hlo : idx.val < 32772 := by
            by_contra hn
            have hg : 32772 ≤ idx.val ∧ idx.val < 32781 := by omega
            simp [CollFireJ.collSlot, hg] at hc
          exact hOpen tok v hv .inC 1 idx (Or.inr ⟨rfl, hlo⟩)
      · exact SiteInSlotJ.inC2SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteSumIOJ.inC3SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteInCurJ.inC4SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteInHeadJ.inAlphaSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact Fin.elim0 idx
  | outC =>
    cases hc : CollFireJ.collSlot .outC kind idx.val with
    | some bq =>
      obtain ⟨b, q⟩ := bq
      exact outCollisionSites Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks kind idx b q hc
    | none =>
      apply noncollision_model Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .outC kind idx hc
      fin_cases kind
      · exact hOpen tok v hv .outC 0 idx (Or.inl rfl)
      · by_cases hp : 24132 ≤ idx.val
        · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .outC 1 idx
            (Or.inl ⟨rfl, hp⟩)
        · have hlo : idx.val < 24002 := by
            by_contra hn
            have hg : 24002 ≤ idx.val ∧ idx.val < 24132 := by omega
            simp [CollFireJ.collSlot, hg] at hc
          exact hOpen tok v hv .outC 1 idx (Or.inr ⟨rfl, hlo⟩)
      · exact SiteOutCurJ.outC2SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteSumIOJ.outC3SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteOutCurJ.outC4SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact SiteHeadsJ.outAlphaSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
      · exact Fin.elim0 idx
  | block k =>
    have hc : CollFireJ.collSlot (.block k) kind idx.val = none := by simp [CollFireJ.collSlot]
    apply noncollision_model Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (.block k) kind idx hc
    fin_cases kind
    · exact Fin.elim0 idx
    · exact Fin.elim0 idx
    · exact SiteBlkCurJ.blkC2SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks k idx
    · exact SiteSumBlkJ.blkC3SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks k idx
    · exact SiteBlkCurJ.blkC4SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks k idx
    · by_cases hi : idx.val = 0
      · exact SiteHeadsJ.blkAlphaSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks k idx hi
      · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (.block k) 5 idx
          (by simp [SiteNoneJ.NoneSite, hi])
    · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (.block k) 6 idx
        (by simp [SiteNoneJ.NoneSite])
  | done => exact Fin.elim0 idx

/-- All prefix contexts satisfy the original invariant outright. -/
theorem allFresh (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (hOpen : OpeningSitesS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)) :
    ∀ c kind idx (cs : JFullSaltedCoins rJ tJ rB tB), InstalledCover28Fresh.ReprogInvariant
      (fun G => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
      (fun _ => False) :=
  prefixSqueezeFresh_of_siteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (allSites Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks hOpen)

end S

/-- An active opening is retained, while the first replacement collision index is excluded. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i := IsOpeningSite .inC 0 i ∧ ¬ IsOpeningSite .inC 1 32772 ∧ ¬ IsOpeningSite .outC 1 24002

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_⟩
  change IsOpeningSite .inC 0 0 ∧ ¬ IsOpeningSite .inC 1 32772 ∧ ¬ IsOpeningSite .outC 1 24002
  simp [IsOpeningSite]

end ZK60.Lib.SegmentRun.JHonest.SolCompSitesJ
