/-
D108, the S bundle's window system (the J7 instance lane): **O's last window fields at the final family, and the final
knowledge-soundness theorem with `OV` discharged**.

* **`ksJ7W`** / **`ksSUVJ7W`**: `BatOV.ksJ7V` with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`),
  `OV := ⟨he, hdis, hround, hstab, hℓ, bR, hRw, hRbud, hcovL⟩` at `HdisJ.wdB gSF (gBF .. gTL) (hiSJ ..)`:
  `BatWF.he_F`, `BatDisS.hdis_S`, `BatWF.hround_F`, `BatWF.hstab_F`, `BatWF.hℓ_F` (`ℓ = NRS`),
  `bR := RbudJ.bRJ 267 666`, `BatRwS.hRw_S`, `BatRwS.hRbud_S`, `BatCvF.hcovL_F` (at the final pass, every adversary).
  New binder in place of `OV`: `hTl`, block `k`'s `.later` window `BatGTL.wLS` is `WinOK` at
  `capB .later · uJ` with heads bound `SolLatHeadsS.itemCap` (the later cover's round, stability and coverage facts
  at its state `csL` and skeleton `skL`; owned by the census/position lane with `csL`, `skL`, `hskL`, `hpotL`).

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatCvF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatCvF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatDisS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVF

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB εJB hbud_NC hbT_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (budNC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ runCen_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTT (J7FixedStmtVerifyDataTT)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (JcBrHG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunLG (jrunClosedGQG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunSG (jrunClosedGQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)

section Final

open ZK60.Exec ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (budB uJ)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM, O's WINDOW FIELDS DISCHARGED** (module header). -/
noncomputable def ksJ7W :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    (hskL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (k : Fin blocks),
      skL qa A h1 hqa hA0 k = skL qa A h1 hqa hA0 ⟨0, by decide⟩)
    (hpotL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa),
      ((skL qa A h1 hqa hA0 ⟨0, by decide⟩).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (budB .later : ℝ≥0∞) * uJ)
    (hTl : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (k : Fin blocks),
      WinOK (BatOkS.fSF Lq hL20 R cfg hdom h64 sJ0) (BatOkS.stpSF Lq R cfg)
        (BatGTL.wLS Lq R cfg sJ0 o0 (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) k)
        ((ConstJ.capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap ())
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  BatOV.ksJ7V Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio csL skL hskL hpotL
    (fun qa A h1 hqa hA0 =>
      { he := BatWF.he_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
          (skL qa A h1 hqa hA0) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) hU hVV hnI
        hdis := BatDisS.hdis_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
        hround := BatWF.hround_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) hU
          hVV hnI
        hstab := BatWF.hstab_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) hU
          hVV hnI
        hℓ := BatWF.hℓ_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) hU
          hVV hnI
        bR := RbudJ.bRJ 267 666
        hRw := BatRwS.hRw_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) _ _ _ _
        hRbud := BatRwS.hRbud_S (Wd := _)
        hcovL := BatCvF.hcovL_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
          (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) _ _ _ _ _ _ _ _
          (hTl qa A h1 hqa hA0) hU hVV hnI h0 _ })
    hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM, O's WINDOW FIELDS DISCHARGED** (the statement of `ksJ7W`). -/
theorem ksSUVJ7W : type_of% @ksJ7W := @ksJ7W

/-! ## Non-vacuity -/

/-- `BatCvF`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatCvF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatCvF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVF
