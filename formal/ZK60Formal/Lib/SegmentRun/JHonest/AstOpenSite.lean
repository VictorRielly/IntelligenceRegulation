/- Opening anchors instantiated at the deployed salted protocol's actual data. -/
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenZero
import ZK60Formal.Lib.SegmentRun.JHonest.CompleteSVJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
set_option maxRecDepth 512

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenSite

open ZK60 ZK60.Exec ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.AstOpenPhase (Phase)
open ZK60.Lib.SegmentRun.JHonest.AstOpenAt
open ZK60.Lib.SegmentRun.JHonest.AstOpenAnchor
open ZK60.Lib.SegmentRun.JHonest.AstOpenZero
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

open ZK60.Lib.SegmentRun.JHonest.AstOpenS
open ZK60.Lib.SegmentRun.JHonest.AstOpenSelect
open ZK60.Lib.SegmentRun.JHonest.AstOpenExtract
open ZK60.Lib.SegmentRun.JHonest.AstOpenZero
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open JRunInterface (Cursor orderedCursors)


variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

theorem in_site_run (p : Phase) (step : (ℕ × ℕ) → Option ℕ)
    (g : (ℕ × ℕ) → List Fp2 → Finset Dig) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (SiteAtJ.siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv false p) step g cs .inC).run G =
      tailPair (liftH G)
        (inChecks (dInstS Lq hL20 R cfg tok v G cs)
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) p) step g := by
  rw [SiteAtJ.siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ step g G cs .inC
    (by simp [orderedCursors])]
  simp only [tailPair, inChecks_shared, AstOpenShared.sharedStateCursor,
    openingS_run Lq hL20, cursorAt, phaseAt, Bool.false_eq_true, ite_false]

theorem out_site_run (isA : Bool) (step : (ℕ × ℕ) → Option ℕ)
    (g : (ℕ × ℕ) → List Fp2 → Finset Dig) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (SiteAtJ.siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv true (if isA then .a else .h)) step g cs .outC).run G =
      tailPair (liftH G)
        (outChecks (dInstS Lq hL20 R cfg tok v G cs)
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) isA) step g := by
  rw [SiteAtJ.siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ step g G cs .outC
    (by simp [orderedCursors])]
  simp only [tailPair, outChecks_shared, AstOpenShared.sharedStateCursor,
    openingS_run Lq hL20, cursorAt, phaseAt, ite_true]

theorem opening_siteOk (out : Bool) (p : Phase) (step : (ℕ × ℕ) → Option ℕ)
    (g : (ℕ × ℕ) → List Fp2 → Finset Dig)
    (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (hc : c ∈ orderedCursors)
    (hrun : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig), (SiteAtJ.siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p) step g cs c).run G =
      pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hs : ∀ y j, step y = some j → j ≤ 32771) :
    ∃ M, SiteAtJ.SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) c kind idx M := by
  refine ⟨_, SiteAtJ.siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (openingS Lq R hR hWeights hIn hOut cfg dBase tok v hv out p) step g hd hks c kind idx hc hrun
    (e := 0) ?_ ?_ (bF := 942928) (bS := 32771) ?_ (by decide) hs (by decide)⟩
  · intro cs G st _
    exact disc_openingS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv out p hd G cs st
  · intro cs G st t y h
    exact openingS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv out p G cs _ st t y h
  · intro cs x st
    exact openingS_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv out p cs x st

theorem inC0SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 0)) :
    ∃ M, SiteAtJ.SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) .inC 0 idx M := by
  apply opening_siteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv false (linePhase idx.val)
    lineStep lineSet hd hks .inC 0 idx (by simp [orderedCursors])
  · intro cs G
    rw [in_site_run Lq hL20]
    rw [tailPair_line _ _ (inChecks_bound _ _ _ _)]
    rw [pairE_inC0]
    rfl
  · intro y j h
    exact (lineStep_le y j h).trans (by decide)

theorem outC0SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 0)) :
    ∃ M, SiteAtJ.SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) .outC 0 idx M := by
  apply opening_siteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv true (if decide (idx.val = 0) then .a else .h)
    lineStep lineSet hd hks .outC 0 idx (by simp [orderedCursors])
  · intro cs G
    rw [out_site_run Lq hL20]
    rw [tailPair_line _ _ (outChecks_bound _ _ _ _)]
    rw [pairE_outC0]
    rfl
  · intro y j h
    exact (lineStep_le y j h).trans (by decide)

theorem inC1SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 1)) (hi : idx.val < 32772) :
    ∃ M, SiteAtJ.SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) .inC 1 idx M := by
  apply opening_siteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv false (zeroPhase false idx.val)
    (zeroStep false idx.val) zeroSet hd hks .inC 1 idx (by simp [orderedCursors])
  · intro cs G
    rw [in_site_run Lq hL20]
    exact (pairE_inC1 _ _ _ idx hi (inChecks_bound _ _ _)).symm
  · exact zeroStep_le false idx.val

theorem outC1SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 1)) (hi : idx.val < 24002) :
    ∃ M, SiteAtJ.SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) .outC 1 idx M := by
  apply opening_siteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv true (if decide (idx.val ≤ 12000) then .a else .h)
    (zeroStep true idx.val) zeroSet hd hks .outC 1 idx (by simp [orderedCursors])
  · intro cs G
    rw [out_site_run Lq hL20]
    exact (pairE_outC1 _ _ _ idx hi (outChecks_bound _ _ _)).symm
  · exact zeroStep_le true idx.val

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom)

def OpeningPremisesAt (R : ClassifyRunPublicP shieldS0) : Prop :=
  R.Valid ∧ ShieldU1Run R ∧ (∀ b ∈ R.blks, b.pub.Valid) ∧ R.inp.Valid ∧ R.out.Valid ∧
    (startMsg (jDeployedConfigS R).domain).length ≠ 47 ∧ (jDeployedConfigS R).key.isSome = true

theorem openingPremises_adm : OpeningPremisesAt admRunS := by
  refine ⟨admRunS_valid, admRunS_shieldU1, admRunS_weightsValid, admRunS_inValid, admRunS_outValid, ?_,
    CompleteSVJ.jConfigPinsS_adm.keySome⟩
  rw [(jDeployedConfigS_dom admRunS).2.2]
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := OpeningPremisesAt R ∧ classifySpecP R admTokS = some 0 ∧
    classifySpecP R oobTokS = none ∧ (startMsg (List.replicate 35 (0 : UInt8))).length = 47

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, openingPremises_adm, admTokS_admissible, oobTokS_refused, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenSite
