/-
Profile J v2 (D109), lane J7b, the census data `co`, item 3: **`co` AT S, FOR EVERY ADVERSARY**.

* **`hP2S`**: S's recording replay `SBCoT.P2S` returns `(T.tr2, T.root, T.wc, fr, tail)` on every trace of S's run at
  the prover's statement whose joint attachment decodes to `(fr, tail)` (`SBPq.kcS2_hPreM` at `XsS`, `RpS`, `BpS`);
* **`coS`**: `SBCz2.J7CenOpZ2` at S's actual objects (`cfg.pubAt`, `cfg.baseEntry`, `cfg.hw`, `icsDS`, `tgS cfg`,
  `kJS cfg`, `nL := 21`, the leaf authenticator `auLeaf lrV2OC.oc`, `attachmentCfg (kJS cfg) 21`, `P2S`, the
  projected prover `aProj s0 A`), `SBCq.coG` with every replay fact from its gated S provider (`SBCoT`, `SBNtW`,
  `RootFS.rtRootS`, `SBPe.auK_leaf`, `CenAuSJ.auContract_S`, `SBRb2.jVerT_bounded`, `FinalCSJ2`'s pins);
* **`cenSU_coS`**: the census slot `Pr[CenEvS .. (preOf P2S) ..] ≤ εCenJ q + q·uJ` (`SBCzS.cenSU_Z2` at `coS`), for
  every adversary.

Remaining premises: `2^20 ≤ Lq < 2^64`, `cfg.domain = jRunDomainBytes`, `JHdrPinS cfg.hw`, `U² = 7`, `U` a basis,
`|K'| = p²`, `A.Bounded q`, `1 ≤ q < 2^100`: public facts and the adversary budget only. None carries a conclusion.

No new probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBHq`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBNtW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPq
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHl
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCqS

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS hL_of_domS hs_of_domS JHdrPinS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fitRS fit2S fit3S fitBS fitMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS kJS tgS_pin kJS_pin nL_pin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz2 (J7CenOpZ2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenZS (CenEvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCoT (P2S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's recording replay on a trace at the prover's statement** returns the run's values and the later tail. -/
theorem hP2S (hdom : cfg.domain = jRunDomainBytes) (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) :
    ∀ G (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw (A.run G).1) G)
        (iRL lrV2 (cfg.pubAt (A.run G).1) (icsDS hL20 cfg (A.run G).1) G)
        (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt (A.run G).1) G)
        (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt (A.run G).1) G)
        (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt (A.run G).1) G)
        (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt (A.run G).1) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (P2S Lq hL20 cfg (A.run G)).run G = some (T.tr2, T.root, T.wc, fr, tail) := by
  intro G T fr tail hJ
  have h := SBPq.kcS2_hPreM Lq hL20 cfg (XsS.XsS Lq cfg) (KcS.RpS Lq hL20 cfg) (KcS.BpS Lq cfg)
    (hs_of_domS hdom) (hL_of_domS hdom hL20) (A.run G).1 G ((advF A).run G) (XsS.hXS_runs Lq hL20 cfg _ G)
    (KcS.hR_S Lq hL20 cfg _ G) (KcS.hB_S Lq cfg _ G) T fr tail hJ
  have e : P2S Lq hL20 cfg (A.run G) = P2S Lq hL20 cfg ((A.run G).1, (advF A).run G) :=
    congrArg (P2S Lq hL20 cfg) (Prod.ext rfl (advF_run A G).symm)
  rw [e]
  exact h

variable {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

set_option linter.defProp false in
/-- **`co` AT S, FOR EVERY ADVERSARY**: `J7CenOpZ2` at S's actual objects and the projected prover `aProj s0 A`. -/
noncomputable def coS (hL64 : Lq < 2 ^ 64) (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw)
    (hK : Fintype.card K' = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (qa : ℕ) (hA : A.Bounded qa) :
    J7CenOpZ2 Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20) (fitRS hL20)
      (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg) (tgS cfg)
      (kJS cfg) 21 (auLeaf (lrV2OC (L := Lq)).oc) (attachmentCfg (kJS cfg) 21) (P2S Lq hL20 cfg) (aProj s0 A) qa :=
  SBCq.coG U hbij hL20 hL64 (fit64S hL20) (fitJS hL20) (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20)
    (fitMS hL20) hK cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
    (tgS cfg) (kJS cfg) 21 (kJS_pin cfg) (tgS_pin cfg) (nL_pin cfg) lrV2OC
    (CenAuSJ.auContract_S (fit64S hL20))
    (SBPe.auK_leaf (kJS cfg) (tgS cfg) (NoTrJk.keySepJS cfg).2.1)
    (7500 + ZK60.Lib.SegmentRun.JPrivacy.QLAuth.chainB 1 shield3bOutJointGeo.later)
    (fun sites child ws root fr tl => SBRb2.jVerT_bounded lrV2OC (CenAuSJ.auContract_S (fit64S hL20)) (tgS cfg)
      (attachmentCfg (kJS cfg) 21) 21 shield3bOutJointGeo sites child ws root fr tl)
    le_rfl (P2S Lq hL20 cfg) (aProj s0 A) qa (aProj_bounded s0 hA) _ (SBCoT.hPre2S Lq hL20 cfg)
    (SBCoT.hqPre2S ..) (SBNtW.hPreNT2S Lq hL20 cfg hL64 hdom hp) (SBCoT.hPreM2S Lq hL20 cfg hdom (aProj s0 A))
    (RootFS.rtRootS cfg.pubAt (aProj s0 A)) (SBNtW.hPreW2S Lq hL20 cfg U (aProj s0 A) qa (aProj_bounded s0 hA))
    (SBCoT.hPreK2S Lq hL20 cfg) (SBCoT.hPreT2S Lq hL20 cfg) (hP2S Lq hL20 cfg hdom (aProj s0 A)) _
    (SBCoT.hRbB_S Lq hL20 cfg (fit64S hL20) (tgS cfg) (attachmentCfg (kJS cfg) 21) 21 (kJS cfg))
    (SBCoT.hbV_S cfg)

include hbij in
/-- **THE CENSUS SLOT AT S FROM `coS`, FOR EVERY ADVERSARY**: `Pr[CenEvS .. (preOf P2S) ..] ≤ εCenJ q + q·uJ`. -/
theorem cenSU_coS (R' : ClassifyRunPublicP shieldS0) (cfg' : JDeployedConfigS Hdr PB Θ R')
    (hU : U ^ 2 = algebraMap GF K' 7) (hL64 : Lq < 2 ^ 64) (hdom : cfg'.domain = jRunDomainBytes)
    (hp : JHdrPinS cfg'.hw) (hK : Fintype.card K' = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ)
    (hA : A.Bounded q) (hq : q < 2 ^ 100) (hq1 : 1 ≤ q) :
    prH (CenEvS Lq hL20 R' cfg' U (preOf (P2S Lq hL20 cfg')) s0 A) ≤ εCenJ q + (q : ℝ≥0∞) * uJ :=
  SBCzS.cenSU_Z2 Lq hL20 R' cfg' U hbij hU hdom (auLeaf (lrV2OC (L := Lq)).oc) (attachmentCfg (kJS cfg') 21)
    (P2S Lq hL20 cfg') s0 A q hA hq hq1 (coS Lq hL20 cfg' U hbij hL64 hdom hp hK s0 A q hA)

include hbij in
/-- **The same census slot at the final chain's replay** `PreOCS Lq cfg (kcS ..)` (`SBCoT.preOf_P2S`): the input a
census twin of `SWCenZ.cenSU_leZ` takes in place of the census data. -/
theorem cenSU_coS_kc (R' : ClassifyRunPublicP shieldS0) (cfg' : JDeployedConfigS Hdr PB Θ R')
    (hU : U ^ 2 = algebraMap GF K' 7) (hL64 : Lq < 2 ^ 64) (hdom : cfg'.domain = jRunDomainBytes)
    (hp : JHdrPinS cfg'.hw) (hK : Fintype.card K' = gP ^ 2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ)
    (hA : A.Bounded q) (hq : q < 2 ^ 100) (hq1 : 1 ≤ q) :
    prH (CenEvS Lq hL20 R' cfg' U (SBX.PreOCS Lq cfg' (KcS.kcS Lq cfg' (XsS.XsS Lq cfg') (KcS.RpS Lq hL20 cfg')
      (KcS.BpS Lq cfg'))) s0 A) ≤ εCenJ q + (q : ℝ≥0∞) * uJ := by
  rw [← SBCoT.preOf_P2S]
  exact cenSU_coS Lq hL20 U hbij R' cfg' hU hL64 hdom hp hK s0 A q hA hq hq1

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBHq.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBHq.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCqS
