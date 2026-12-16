/- Completeness of the verdict-checked salted protocol with every site model constructed. -/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCompSVJ
import ZK60Formal.Lib.SegmentRun.JHonest.AstOpenSite

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SolCompClosedJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Circuit ZK60.Sound
open ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge (prHC_mono)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private prHC_compl_le' from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

open ZK60.Lib.SegmentRun.JHonest.SolCompSitesJ (OpeningSitesS allFresh)
open ZK60.Lib.SegmentRun.JHonest.SolCompBoundJ (nonrefusal_prefix_le_eps)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- All active opening sites satisfy the original site contract at the actual deployed objects. -/
theorem openingSites (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true) :
    OpeningSitesS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) := by
  intro tok v hv c kind idx hop
  cases c with
  | inC =>
    rcases hop with h0 | ⟨h1, hi⟩
    · have hk : kind = 0 := Fin.ext h0
      subst kind
      exact AstOpenSite.inC0SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
    · have hk : kind = 1 := Fin.ext h1
      subst kind
      exact AstOpenSite.inC1SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx hi
  | outC =>
    rcases hop with h0 | ⟨h1, hi⟩
    · have hk : kind = 0 := Fin.ext h0
      subst kind
      exact AstOpenSite.outC0SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx
    · have hk : kind = 1 := Fin.ext h1
      subst kind
      exact AstOpenSite.outC1SiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks idx hi
  | block _ => exact False.elim hop
  | done => exact False.elim hop

/-- Completeness at the final SV protocol; all cover, freshness and opening premises are discharged. -/
theorem jDeployedSV_complete (hRValid : R.Valid) (hPins : JConfigPinsS R cfg)
    (hd : (startMsg cfg.domain).length ≠ 47) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget :=
  SolCompSVJ.jDeployedSV_completePrefixJ Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    hRValid hPins hd (openingSites Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hd hPins.keySome)

end Main

/-- The concrete admitted deployed run satisfies completeness without any supplied site model. -/
theorem jDeployedSV_complete_adm (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (dBase : ShieldSample.Draws)
    (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain) :
    Complete (classifyModelP admRunS)
      (jDeployedShieldProtocolSV Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
        (jDeployedConfigS admRunS) dBase rJ tJ rB tB) εcTarget :=
  jDeployedSV_complete Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
    (jDeployedConfigS admRunS) dBase rJ tJ rB tB admRunS_valid CompleteSVJ.jConfigPinsS_adm
    (SolCompSVJ.deployedDomainPin admRunS)

/-- All public premises, an admitted token, and completeness for every public draw and rung choice.
The out-of-vocabulary token and forbidden start length are failure controls. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := SolCompSVJ.PublicPremisesAtS R ∧ (classifyModelP R).admissible admTokS ∧
    classifySpecP R oobTokS = none ∧
    (∀ (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (dBase : ShieldSample.Draws)
      (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
      (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain),
      Complete (classifyModelP admRunS)
        (jDeployedShieldProtocolSV Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) dBase rJ tJ rB tB) εcTarget) ∧
    0 < prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) ∧
    prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) < 1 ∧
    εcTarget < 1 ∧ (startMsg (List.replicate 35 (0 : UInt8))).length = 47

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, SolCompSVJ.publicPremises_adm, ⟨0, admTokS_admissible⟩, oobTokS_refused,
    jDeployedSV_complete_adm, toy_hit_pos, toy_hit_le, InstalledRefusalBound.epsCTarget_lt_one, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SolCompClosedJ
