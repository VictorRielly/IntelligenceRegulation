/-
Profile J v2 (D109), the S bundle's integration dry run, part 4: **the dry run at the pinned tower rule** (the
coordinator's PIN ruling: every lane using `WinSWf.WfS cIn gO kr m2 wB lat` at S takes `kr = 7`, `m2 = 69`,
`wB = 551`, `lat = SWTwB.rsLat laterV2`, the values `SWTwS.rsS_tw` reads for the tower records' `hpar`).

* **`rsLat_pos`**, **`rsLat_le`**: every run length of `rsLat laterV2` is positive and at most `2^64` (decided on the
  concrete later geometry);
* **`hW_S`**, **`hW64_S`**: the step rule's `hW` / `hW64` at the pinned values, every `cIn`, `gO` (`WinSWf.hWf_S`,
  `WinSWf.hW64_S`);
* **`dry3_badSUV`**: `SWDry2.dry2_badSUV` with `kr m2 wB lat` pinned and `hW`, `hW64` discharged by `hW_S`, `hW64_S`. A
  definition whose type is the theorem; its binder list is the final theorem's punch list, two binders shorter than
  `dry2_badSUV`'s and with the tower rule fixed.

No new premise; no probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the pinned later runs are all positive (`rsLat_pos`); failure control:
the run list `[0]` has a non-positive run (so the positivity premise of `WinSWf.hWf_S` is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS hWf_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS)
open ZK60.Exec.Block (Cuts3 RootsO)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)

/-! ## 1. The pinned later runs -/

/-- Every run of the pinned later shape is positive. -/
theorem rsLat_pos : ∀ n ∈ rsLat laterV2, 0 < n := by decide

/-- Every run of the pinned later shape is at most `2^64`. -/
theorem rsLat_le : ∀ n ∈ rsLat laterV2, n ≤ 2 ^ 64 := by decide

/-- **`hW` at the pinned tower rule.** -/
theorem hW_S (cIn gO : ℕ) : ∀ k, 0 < WfS cIn gO 7 69 551 (rsLat laterV2) k :=
  hWf_S cIn gO 7 69 551 (rsLat laterV2) (by norm_num) (by norm_num) rsLat_pos

/-- **`hW64` at the pinned tower rule.** -/
theorem hW64_S (cIn gO : ℕ) : ∀ k, WfS cIn gO 7 69 551 (rsLat laterV2) k ≤ 2 ^ 64 :=
  WinSWf.hW64_S cIn gO 7 69 551 (rsLat laterV2) (by norm_num) (by norm_num) rsLat_le

/-! ## 2. The dry run at the pinned tower rule -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (nI : ℕ)
variable (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
variable (hR : ShieldU1Run R) {krD : ℕ} {μ ιD : Type} [Fintype μ] [DecidableEq μ] [Fintype ιD]
  (RD : JcRD Lq krD μ ιD) (RmB : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (qa : ℕ)

/-- **THE DRY RUN AT THE PINNED TOWER RULE**: `SWDry2.dry2_badSUV` at `kr = 7`, `m2 = 69`, `wB = 551`,
`lat = rsLat laterV2`, with `hW`, `hW64` discharged (`hW_S`, `hW64_S`). A definition whose type is the theorem. -/
noncomputable def dry3_badSUV :=
  SWDry2.dry2_badSUV Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A 7 69 551
    (rsLat laterV2) (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) nI kc hR RD RmB msX hL2 e2 qa

end Final

/-! ## Non-vacuity -/

/-- Premise: every run of the list is positive (`WinSWf.hWf_S`'s premise). Honest: the pinned later shape. Failure
control: `[0]`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises l := ∀ n ∈ l, 0 < n
  honestAccepts l := ∀ n ∈ l, n ≤ 2 ^ 64

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨rsLat laterV2, rsLat_pos, rsLat_le⟩

theorem nonVacuity_fail : ¬ nonVacuitySpec.premises [0] := by
  intro h
  exact absurd (h 0 (by simp)) (by norm_num)

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3
