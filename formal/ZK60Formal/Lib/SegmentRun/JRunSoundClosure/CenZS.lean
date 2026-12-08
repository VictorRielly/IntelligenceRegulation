/-
Profile J v2 (D109), the reduction lane: **the census term at S from the census data on the census replay**
(`SBCz.J7CenOpZ`, the coordinator's order of 16:0xZ): the twin of `FinalCSJ2.cenSU_le2` with `co := J7CenOpZ`.

* `cenRhs q` (the census data's bound's right-hand side), **`cenRhs_eq`** (`= εCenJ q + q·uJ`, by `ring`);
* `CenEvS` (the census event at S's families read at the prover's statement, matrix `FinalCSJ2.XfS … PreOC A`);
* **`cenSUZ_le`**: GENERIC in the census data (the coordinator's 16:16Z instruction, FINDING J7b-hd1 ruled (a)): from
  any bound `Pr[CenEvS] ≤ cenRhs q`, `Pr[CenEvS] ≤ εCenJ q + q·uJ`, the census slot of `cenSU_le2` unchanged;
* `cenB_of_Z`: `J7CenOpZ.bound` gives that input at S with every public fact supplied (`hU`, `384 ≤ Lq`, the pins
  by `rfl`, `18 ≤ 21`, `FinalCSJ2.evAcc_S`); the replacement census data needs only its own such bridge.

The census data `c` is a parameter (its fields at S are the J7b lane's: the `jfJC` window and `hFCen` outside the
guard; `hPreK` / `hPreT` are `RedKT.hPreK_S` / `hPreT_S`). `1 ≤ q` is the adversary-budget premise (ruling of
2026-12-08). The guard is paid inside the census slot (`SBUz.cenZ_units`), not from `PredWR'`'s side allowance. No
premise carries a conclusion. The constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBCz`'s (the census guard's collision event has a member, its bound at
two queries is strictly below `1`; failure control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenZS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz (J7CenOpZ)
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (LaterP SiteJ)

section Cen

/-- **The census replay's bound's right-hand side** (`SBCoP.J7CenOpP.bound`'s, `SBCz.J7CenOpZ.bound`'s, and per the
coordinator's ruling on FINDING J7b-hd1 its replacement's). -/
noncomputable def cenRhs (q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) * ((ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT.fjQ : ℕ) : ℝ≥0∞) * uJ
    + ((ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT.fjC : ℕ) : ℝ≥0∞) * uJ)
  + ((q : ℝ≥0∞) * ((ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT.capLJ : ℕ) : ℝ≥0∞) * uJ
    + ((ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT.bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (q : ℝ≥0∞) * uJ)

/-- **The census slot**: `cenRhs q` is exactly `εCenJ q + q·uJ`. -/
theorem cenRhs_eq (q : ℕ) : cenRhs q = εCenJ q + (q : ℝ≥0∞) * uJ := by
  unfold cenRhs εCenJ
  ring

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The census event at S's families read at the prover's statement, for the bundle's matrix `XfS … PreOC A`. -/
def CenEvS {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) : Prop :=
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
      (XfS Lq hL20 R cfg U PreOC s0 A) G

open Classical in
/-- **THE CENSUS TERM AT S FROM THE CENSUS DATA'S BOUND** (the cenSU twin, generic in the census data): whatever census
data proves `Pr[CenEvS] ≤ cenRhs q`, the census slot is `εCenJ q + q·uJ`. -/
theorem cenSUZ_le {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ)
    (hB : prH (CenEvS Lq hL20 R cfg U PreOC s0 A) ≤ cenRhs q) :
    prH (CenEvS Lq hL20 R cfg U PreOC s0 A) ≤ εCenJ q + (q : ℝ≥0∞) * uJ :=
  (cenRhs_eq q) ▸ hB

open Classical in
/-- **`SBCz.J7CenOpZ` supplies the bound** at S's families with every public fact (`hU`, `384 ≤ Lq`, the pins by
`rfl`, `18 ≤ 21`, `FinalCSJ2.evAcc_S`), for `1 ≤ q < 2^100`. -/
theorem cenB_of_Z {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K' 7)
    (hdom : cfg.domain = jRunDomainBytes)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (hq1 : 1 ≤ q)
    (c : J7CenOpZ Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
      (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
      (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q) :
    prH (CenEvS Lq hL20 R cfg U PreOC s0 A) ≤ cenRhs q :=
  c.bound (aProj_bounded s0 hA) hq hq1 hU (by omega) (tgS_pin cfg) (kJS_pin cfg) (nL_pin cfg) (by norm_num)
    (evAcc_S cfg hL20)

end Cen

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBCz.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBCz.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenZS
