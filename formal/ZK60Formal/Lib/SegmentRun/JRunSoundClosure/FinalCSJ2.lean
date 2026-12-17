/-
Profile J v2 (D109), the reduction lane: **the deployed soundness theorem at SU with the census input reduced to its
open fields** (`CenOpAS.J7CenOpS`) and **the bundle's matrix pin `hXf` discharged by definition**.

* `tgS`, `kJS`: the joint tower's tags and key read off the configuration (`cfg.pubAt s`'s are these for every `s`,
  by `rfl`; the NTT log is `21`).
* `evAcc_S`: the accept direction at S's families (`WideExec.projectWide_accept`); `evalClaims_ne_S`: the function
  equality `hEv` of `CenAS.J7CensusAS` is false there, so `FinalCSJ.jDeployedSU_knowledgeSoundF`'s `cd` cannot be
  supplied as stated.
* **`XfS`**: the census table of a fixed replay `PreOC` at the prover's statement, `xJS U (tgS cfg) … ((aProj s0
  A).bind PreOC)`. It does not read the query bound, so the bundle's matrix `Xf A := XfS … PreOC A` satisfies `hXf`
  by `rfl`.
* **`cenSU_le2`**: the census term at S's families from `J7CenOpS.bound` with every public fact supplied (`hU` from
  the bundle, `384 ≤ Lq`, the pins by `rfl`, `18 ≤ 21`, `evAcc_S`): `≤ εCenJ q + q·2^-128`.
* **`jDeployedSU_knowledgeSoundF2`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …)
  (q·2^-100 + 2^-95)`. Premises: public facts, the bundle `vd` at `Xf := XfS … PreOC`, the replay `PreOC` (one
  function, independent of the query bound) and the open census data `co` (`J7CenOpS` per prover). Gone: `cd`, `hXf`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenOpAS`'s (the accept direction on the indexed census; failure
control: the reversed census, where the function equality fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenOpAS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP Code
open ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV (IncV StageSeg)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU hExt_le_farSU)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX knowledgeSound_of_runSoundX jRunSoundX_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsPix0 jcsPlane)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ (planesOk_of_jrelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj aProj_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ jcIxJ_hix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg aRunAccS FarFactsS farSU_le
  foldSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT (εJ95 εJ95_lt_one one_le_εJ95_of_ge)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleLG (J7DataTQG jrunTQ_le_εJBG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA OutSatA jDeployedSU_opensOut_acc)

open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleLG (jrunTQ_leG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (runCen_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ (jfxEpsFarD_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAS (J7CensusAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (xJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS farFactsS_pin hs_of_domS hL_of_domS JHdrPinS decOS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)

open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fitRS fit2S fit3S fitBS fitMS badSU_leC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenOpAS (J7CenOpS evalClaims_ne)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectWide projectWide_accept)
open ZK60.B6b.TowerExec (Role LaterP SiteJ)

/-! ## 1. The public pins at S -/

section Pins

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The joint tower's tags, read off the configuration. -/
def tgS : Role → MTag := cfg.P₀.towerTags

/-- The joint tower's key, read off the configuration. -/
def kJS : Dig := cfg.P₀.jointKey

theorem tgS_pin (s : ClsStmt Hdr) : (cfg.pubAt s).tags = tgS cfg := rfl

theorem kJS_pin (s : ClsStmt Hdr) : (cfg.pubAt s).jointKey = kJS cfg := rfl

theorem nL_pin (s : ClsStmt Hdr) : (cfg.pubAt s).nttLog = 21 := rfl

/-- **The accept direction at S's families**: a successful `evalClaims` is `jEvalClaims`'s value. -/
theorem evAcc_S {L : ℕ} (hL20 : 2 ^ 20 ≤ L) (s : ClsStmt Hdr) (G : QB L → Dig) (c : Census) (wc : List SiteJ)
    (h : (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).evalClaims c = some wc) : jEvalClaims c = some wc :=
  projectWide_accept c wc h

/-- **`hEv` is false at S's families** (`CenAS.J7CensusAS.hEv`, `FinalCSJ`'s `cd`). -/
theorem evalClaims_ne_S {L : ℕ} (hL20 : 2 ^ 20 ≤ L) (s : ClsStmt Hdr) (G : QB L → Dig) :
    ¬ ((iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).evalClaims = jEvalClaims) :=
  evalClaims_ne _ rfl

end Pins

/-! ## 2. The bundle's matrix and the census term -/

section Cen

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **The bundle's matrix**: the census table of the replay `PreOC` at the prover's statement. It reads neither the
query bound nor the census data, only `PreOC`. -/
noncomputable def XfS {K' : Type} [Field K'] [Algebra GF K'] (U : K')
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : (QB Lq → Dig) → ℕ → K' :=
  xJS U (tgS cfg) (fit64S hL20) (fitRS hL20) ((aProj s0 A).bind PreOC)

open Classical in
/-- **THE CENSUS TERM AT S FROM THE OPEN DATA**: at S's families read at the prover's statement, for the bundle's
matrix `XfS … PreOC A`, `Pr[RunAcc ∧ ¬ CensusOK] ≤ εCenJ q + q·2^-128` for every `q < 2^100`. -/
theorem cenSU_le2 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K' 7)
    (hdom : cfg.domain = jRunDomainBytes)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100)
    (c : J7CenOpS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
      (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
      (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q) :
    prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U jcsEv
        (XfS Lq hL20 R cfg U PreOC s0 A) G) ≤ εCenJ q + (q : ℝ≥0∞) * uJ := by
  refine le_trans (c.bound (aProj_bounded s0 hA) hq hU (by omega) (tgS_pin cfg) (kJS_pin cfg) (nL_pin cfg)
    (by norm_num) (evAcc_S cfg hL20)) (le_of_eq ?_)
  unfold εCenJ
  ring

end Cen

/-! ## 3. The theorem -/

section Thm

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw)
  (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)

include hL64 hp hcan in
open Classical in
/-- **THE DEPLOYED SOUNDNESS THEOREM AT SU, CENSUS REDUCED**: `KnowledgeSound (classifyModelP R)
(jDeployedShieldProtocolSU …) (q·2^-100 + 2^-95)` from public facts, the bundle `vd` (at `Xf := XfS … PreOC`), the
replay `PreOC` and the open census data `co`. No `hXf`; no `hEv`. -/
theorem jDeployedSU_knowledgeSoundF2 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type} (π : K' → GF) {α : Type}
    (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (s0 : ClsStmt Hdr)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQG (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain (hs_of_domS hdom)
        (hL_of_domS hdom hL20)
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        jcsEv (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
        (InSatA Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) π s0 A (XfS Lq hL20 R cfg U PreOC s0 A))
        (OutSatA Lq R π s0 A (XfS Lq hL20 R cfg U PreOC s0 A)) π jcIxJ (aProj s0 A) (aSg (aProj s0 A)) q vOC)
    (co : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7CenOpS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
        (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw
        (icsDS hL20 cfg) (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
    (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · exact badSU_leC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
      (icsDS hL20 cfg) (laterChainR lrV2) U π jcsEv vOC s0 A q hA hq (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
      (hPb A) (vd q A hA hq)
      (cenSU_le2 Lq hL20 R cfg U hbij (vd q A hA hq).hU hdom PreOC s0 A q hA hq (co q A hA hq))
      (farFactsS_pin Lq hL20 hL64 R cfg hdom hp hcan)
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
      (fun _ _ _ _ => True) q A hA).trans (one_le_εJ95_of_ge (not_lt.mp hq))

end Thm

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `CenOpAS`'s (the accept direction on the indexed census; failure control: the
reversed census). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenOpAS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenOpAS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
