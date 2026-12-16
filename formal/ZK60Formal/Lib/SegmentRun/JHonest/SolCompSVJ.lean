/-
Completeness at the verdict-checked salted protocol through the corrected
prefix sites. All freshness models are assembled here. The active opening
anchors remain one named temporary input until their delivery is available.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCompSitesJ
import ZK60Formal.Lib.SegmentRun.JHonest.SolCompBoundJ
import ZK60Formal.Lib.SegmentRun.JHonest.CompleteSVJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.SolCompSVJ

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

/-- The final SV completeness conclusion, with only public pins and the named opening-site input.
The sample facts, cover, noncollision models, collision models and freshness contract are discharged. -/
theorem jDeployedSV_completePrefixJ (hRValid : R.Valid) (hPins : JConfigPinsS R cfg)
    (hd : (startMsg cfg.domain).length ≠ 47)
    (hOpen : OpeningSitesS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine CompleteSVJ.jDeployedSV_complete_of_nonrefusalJ Lq hL20 R hR hWeights hIn hOut cfg dBase
    rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hFresh := allFresh Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hPins.keySome hOpen
  have hRef := nonrefusal_prefix_le_eps Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins
    tok v hv hFresh
  rw [jDeployedSV_prove]
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

end Main

/-- The deployed configuration's domain pin is a proved public fact. -/
theorem deployedDomainPin (R : ClassifyRunPublicP shieldS0) :
    (startMsg (jDeployedConfigS R).domain).length ≠ 47 := by
  rw [(jDeployedConfigS_dom R).2.2]
  decide

/-- The complete public-premise list, with no honest-sample or freshness assumption. -/
def PublicPremisesAtS (R : ClassifyRunPublicP shieldS0) : Prop :=
  R.Valid ∧ ShieldU1Run R ∧ (∀ b ∈ R.blks, b.pub.Valid) ∧ R.inp.Valid ∧ R.out.Valid ∧
    JConfigPinsS R (jDeployedConfigS R) ∧ (startMsg (jDeployedConfigS R).domain).length ≠ 47

theorem publicPremises_adm : PublicPremisesAtS admRunS :=
  ⟨admRunS_valid, admRunS_shieldU1, admRunS_weightsValid, admRunS_inValid, admRunS_outValid,
    CompleteSVJ.jConfigPinsS_adm, deployedDomainPin admRunS⟩

/-- The same conclusion at the concrete deployed configuration and nonempty admissible run. -/
theorem jDeployedSV_complete_adm (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (dBase : ShieldSample.Draws)
    (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
    (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)
    (hOpen : OpeningSitesS Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)) :
    Complete (classifyModelP admRunS)
      (jDeployedShieldProtocolSV Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
        (jDeployedConfigS admRunS) dBase rJ tJ rB tB) εcTarget :=
  jDeployedSV_completePrefixJ Lq hL20 admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
    (jDeployedConfigS admRunS) dBase rJ tJ rB tB admRunS_valid CompleteSVJ.jConfigPinsS_adm
    (deployedDomainPin admRunS) hOpen

/-- Concrete public premises and an admissible token; the hit fixture has positive mass and a strict bound.
Failure controls are the out-of-vocabulary token and a domain of the forbidden start-message length. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := PublicPremisesAtS R ∧ (classifyModelP R).admissible admTokS ∧
    classifySpecP R oobTokS = none ∧
    0 < prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) ∧
    prH (Q := Bool) (D := Bool) (fun H => SiteHit toyCtx H) < 1 ∧
    εcTarget < 1 ∧ (startMsg (List.replicate 35 (0 : UInt8))).length = 47

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, publicPremises_adm, ⟨0, admTokS_admissible⟩, oobTokS_refused, toy_hit_pos, toy_hit_le,
    InstalledRefusalBound.epsCTarget_lt_one, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SolCompSVJ
