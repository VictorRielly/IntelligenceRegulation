/-
Profile J v2 (D109), the S bundle's integration dry run re-run (the coordinator's session-19 item 2), part 2: **the
census term at S from the ruled census data `co := SBCz.J7CenOpZ`** (`Adv := aProj s0 A`, the prediction event
`PredWR'` inside its one census guard).

* **`cenSU_leZ`**: `FinalCSJ2.cenSU_le2` with `c : SBCz.J7CenOpZ …` (same parameters as `CenOpAS.J7CenOpS`) and the
  adversary-budget premise `1 ≤ q` (ruled): at S's families read at the prover's statement, for the bundle's matrix
  `XfS … PreOC A`, `Pr[RunAcc ∧ ¬ CensusOK] ≤ εCenJ q + q·2^-128` for `1 ≤ q < 2^100`. `J7CenOpZ.bound`'s right-hand
  side is `J7CenOpP.bound`'s, so `cenSU_le2`'s ring step closes it: the constant does not move.

No premise carries a conclusion (`c`'s fields are J7b's / the reduction lane's open data).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the budget premise `1 ≤ q` holds at `q = 1`; failure control: not at
`q = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWCenZ

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fitRS fit2S fit3S fitBS fitMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS kJS tgS_pin kJS_pin nL_pin evAcc_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCz (J7CenOpZ)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)

section Cen

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

open Classical in
/-- **THE CENSUS TERM AT S FROM THE RULED CENSUS DATA `J7CenOpZ`**: at S's families read at the prover's statement,
for the bundle's matrix `XfS … PreOC A`, `Pr[RunAcc ∧ ¬ CensusOK] ≤ εCenJ q + q·2^-128` for `1 ≤ q < 2^100`. -/
theorem cenSU_leZ {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K' 7)
    (hdom : cfg.domain = jRunDomainBytes)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List ZK60.B6b.TowerExec.SiteJ
      × ZK60.B6b.TowerExec.LaterP)))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (h1 : 1 ≤ q)
    (c : J7CenOpZ Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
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
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U Stages.jcsEv
        (XfS Lq hL20 R cfg U PreOC s0 A) G) ≤ εCenJ q + (q : ℝ≥0∞) * uJ := by
  refine le_trans (c.bound (aProj_bounded s0 hA) hq h1 hU (by omega) (tgS_pin cfg) (kJS_pin cfg) (nL_pin cfg)
    (by norm_num) (evAcc_S cfg hL20)) (le_of_eq ?_)
  unfold εCenJ
  ring

end Cen

/-! ## Non-vacuity -/

/-- Premise: the budget premise `1 ≤ q` at `q = 1`. Failure control: it fails at `q = 0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := 1 ≤ q
  honestAccepts _ := ¬ (1 ≤ (0 : ℕ))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWCenZ
