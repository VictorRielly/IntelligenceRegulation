/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 1:
**S's block parameters `jPkR lr` give the first rung's tables of v1's `jPk`, and the tower claims' alignment**.

The first rung reads its block parameters only through the tower's claims list `towerClaims P acc` (the coefficient
tables `CfJ coef P wT` and the values `vfJ U P wT`), and that list reads `P` only through `P.logupSumClaim`. At every
leaf rule the balance claim is the closed claim `logupSumW16 c0` (`ClaimsRJ.jPkR_logupJ`; v1's through
`LeafRuleV1Eq.jPkR_eqV1`, never by a closing `rfl` between the two claims). Here:

* **`jPk_lsc`**, **`jPkR_lsc`**: `(jPk ..).logupSumClaim = logupSumW16 c0` and `(jPkR lr ..).logupSumClaim =
  (jPk ..).logupSumClaim`;
* **`towerClaims_lsc`**, **`CfJ_lsc`**, **`vfJ_lsc`**: two block parameter sets with the same balance claim have the
  same claims list, the same padded coefficient tables and the same padded values;
* **`jPkR_tower_alS`**: the twin of `HalJ.jPk_tower_alS` at `jPkR lr` (an accepting slot loop at S's block parameters
  leaves the tower's claims aligned at log size `14`), from `SBInst.jPkR_logCols`, `SBPar.jPkR_defineV1` and the
  closed balance claim.

No premise carries a conclusion; no probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBInst`'s (at the fixture `k = 3` the parameters at `lrV2` have
`logCols = 14` and are a covered set; failure control: `logCols ≠ 13`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimsRJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.HalJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSP

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.J.Blk (towerClaims towerC towerV)
open ZK60.Lib.SegmentRun.JTower (CfJ vfJ padC padV)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (ClaimAlJ slotsLoop_al towerClaims_al logupSumW16_al defineS_al
  progW16_al accAl_empty)
open ZK60.Circuit (GF)

/-! ## 1. The balance claim -/

section Lsc

variable (tag : MTag) (ioIn ioOut : ℕ) (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **v1's balance claim is the closed claim** (through `jPkR_eqV1`, never a closing `rfl`). -/
theorem jPk_lsc (k : ℕ) :
    (ZK60.J.Run.jPk tag ioIn ioOut co Rp k).logupSumClaim = DefW16.logupSumW16 Join.W16U1.c0 := by
  have h := ZK60.Lib.SegmentRun.JHonest.ClaimsRJ.jPkR_logupJ lrV1 tag ioIn ioOut co Rp k
  rw [ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq.jPkR_eqV1] at h
  exact h

/-- **At every leaf rule the balance claim is v1's.** -/
theorem jPkR_lsc (lr : LeafRule) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).logupSumClaim = (ZK60.J.Run.jPk tag ioIn ioOut co Rp k).logupSumClaim :=
  (ZK60.Lib.SegmentRun.JHonest.ClaimsRJ.jPkR_logupJ lr tag ioIn ioOut co Rp k).trans
    (jPk_lsc tag ioIn ioOut co Rp k).symm

end Lsc

/-! ## 2. The claims list and the padded tables read only the balance claim -/

section Tab

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}

/-- **The claims list reads only the balance claim.** -/
theorem towerClaims_lsc (P P' : BlockParams) (h : P.logupSumClaim = P'.logupSumClaim) (acc : Acc) :
    towerClaims P acc = towerClaims P' acc := by
  unfold towerClaims
  rw [h]

/-- The padded coefficient table of a claims list. -/
def padCL (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (l : List (Cm × Block.ZClaim)) (wT : ℕ) :
    Fin wT → (Fin kr → Bool) → μ → K :=
  padC (fun q : Fin l.length => coef (l[q.1]'q.2).1 (l[q.1]'q.2).2) wT

/-- The padded values of a claims list. -/
def padVL (U : K) (l : List (Cm × Block.ZClaim)) (wT : ℕ) : Fin wT → K :=
  padV (fun q : Fin l.length => (l[q.1]'q.2).2.value.toK U) wT

/-- **The padded coefficient tables read only the balance claim.** -/
theorem CfJ_lsc (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (P P' : BlockParams)
    (h : P.logupSumClaim = P'.logupSumClaim) (wT : ℕ) : CfJ coef P wT = CfJ coef P' wT := by
  funext x
  show padCL coef (towerClaims P x.2.2) wT = padCL coef (towerClaims P' x.2.2) wT
  rw [towerClaims_lsc P P' h]

/-- **The padded values read only the balance claim.** -/
theorem vfJ_lsc (U : K) (P P' : BlockParams) (h : P.logupSumClaim = P'.logupSumClaim) (wT : ℕ) :
    vfJ U P wT = vfJ U P' wT := by
  funext x
  show padVL U (towerClaims P x.2.2) wT = padVL U (towerClaims P' x.2.2) wT
  rw [towerClaims_lsc P P' h]

end Tab

/-! ## 3. The alignment at S's block parameters -/

section Al

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **An accepting slot loop at `jPkR lr` leaves the tower's claims aligned** (twin of `HalJ.jPk_tower_alS`). -/
theorem jPkR_tower_alS (H : HIn → Dig) (k : ℕ) (b g a : Fp2) (sl : List SlotProof) (t : Tr) (rs : List SlotRec)
    (acc : Acc) (t' : Tr)
    (h : slotsLoop H (jPkR lr tag ioIn ioOut co Rp k) b g a [] 0 sl {} t = .ok (rs, acc, t')) :
    ∀ y ∈ towerClaims (jPkR lr tag ioIn ioOut co Rp k) acc, ClaimAlJ 14 y.2 := by
  refine towerClaims_al _ acc ?_ ?_
  · refine slotsLoop_al H _ (SBInst.jPkR_logCols lr tag ioIn ioOut co Rp k) b g a ?_ sl [] 0 {} t rs acc t' h
      accAl_empty
    intro j hist dr df hdf
    rw [SBPar.jPkR_defineV1] at hdf
    obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut co Rp k
    rw [e] at hdf
    exact defineS_al (progW16_al Ly.cnA Ly.cnM ioIn ioOut) hdf
  · rw [ZK60.Lib.SegmentRun.JHonest.ClaimsRJ.jPkR_logupJ]
    exact logupSumW16_al 0 0

end Al

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `SBInst`'s (at the fixture `k = 3` the parameters at `lrV2` have
`logCols = 14` and are a covered set; failure control: `logCols ≠ 13`). No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := SBInst.nonVacuitySpec.Fixture
  premises x := SBInst.nonVacuitySpec.premises x
  honestAccepts x := SBInst.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := SBInst.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSP
