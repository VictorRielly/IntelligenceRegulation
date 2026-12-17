/-
Profile J v2 (D109), lane J7b, the census data `co` at S on the recording census replay: **the bridge from
`SBCz2.J7CenOpZ2` to the census term at S** (`CenZS.cenB_of_Z`'s twin; the reduction lane's `CenZS.cenSUZ_le` takes
its output unchanged).

* **`cenB_of_Z2`**: `J7CenOpZ2.bound` at S's families with every public fact supplied (`hU`, `384 ≤ Lq`, the pins by
  `rfl`, `18 ≤ 21`, `FinalCSJ2.evAcc_S`) gives `Pr[CenEvS .. (preOf P2) ..] ≤ cenRhs q` for `1 ≤ q < 2^100`;
* **`cenSU_Z2`**: with `CenZS.cenSUZ_le`, the census slot `εCenJ q + q·uJ` (constant unchanged).

At S the replay is `SBCoT.P2S` and `preOf P2S` IS the reduction lane's replay `PreOCS ..` (`SBCoT.preOf_P2S`), so the
census event is the one the final theorem reads. No premise carries a conclusion; the census data `c` is a parameter
(its S instance is this lane's open item). No new probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBCz`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenZS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCzS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS hL_of_domS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fitRS fit2S fit3S fitBS fitMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS kJS XfS tgS_pin kJS_pin nL_pin evAcc_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz2 (J7CenOpZ2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenZS (cenRhs CenEvS cenSUZ_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (LaterP SiteJ)

section Cen

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

open Classical in
/-- **`SBCz2.J7CenOpZ2` supplies the census bound at S** (`CenZS.cenB_of_Z`'s twin). -/
theorem cenB_of_Z2 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K' 7)
    (hdom : cfg.domain = jRunDomainBytes) (au : AuOC Lq) (C : JointCfg)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option PreOut2))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (hq1 : 1 ≤ q)
    (c : J7CenOpZ2 Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
      (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
      (tgS cfg) (kJS cfg) 21 au C P2 (aProj s0 A) q) :
    prH (CenEvS Lq hL20 R cfg U (preOf P2) s0 A) ≤ cenRhs q :=
  c.bound (aProj_bounded s0 hA) hq hq1 hU (by omega) (tgS_pin cfg) (kJS_pin cfg) (nL_pin cfg) (by norm_num)
    (evAcc_S cfg hL20)

open Classical in
/-- **The census slot at S from the census data on the recording census replay.** -/
theorem cenSU_Z2 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K' 7)
    (hdom : cfg.domain = jRunDomainBytes) (au : AuOC Lq) (C : JointCfg)
    (P2 : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option PreOut2))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (hq1 : 1 ≤ q)
    (c : J7CenOpZ2 Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
      (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
      (tgS cfg) (kJS cfg) 21 au C P2 (aProj s0 A) q) :
    prH (CenEvS Lq hL20 R cfg U (preOf P2) s0 A) ≤ εCenJ q + (q : ℝ≥0∞) * uJ :=
  cenSUZ_le Lq hL20 R cfg U (preOf P2) s0 A q (cenB_of_Z2 Lq hL20 R cfg U hbij hU hdom au C P2 s0 A q hA hq hq1 c)

end Cen

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBCz.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBCz.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCzS
