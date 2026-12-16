/-
D108, the S bundle's window system (the J7 instance lane): **the final knowledge-soundness theorem at SUV at the
PER-KIND block family, with O discharged** (the ruling on FINDING red-sH2, option (a); `BatOVF.ksJ7W`'s twin at the
reduction lane's `RedK11.ks11`).

* **`ksJ7WK`** / **`ksSUVJ7WK`**: `RedK11.ks11` with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`),
  `OR := BatOV.J7OthV.toR .. OV hroot hTwL hTwF` at the per-kind family `gB := RedK11.gBKS A`
  (`BatGTG.gBK .. RedGk.sHKS`, `hkw` by `rfl`):
  - `OV := ⟨he, hdis, hround, hstab, hℓ, bR, hRw, hRbud, hcovL⟩` = `BatWFG.he_FG`, `BatDRG.hdis_SG`,
    `BatWFG.hround_FG`, `BatWFG.hstab_FG`, `BatWFG.hℓ_FG` (`ℓ = NRS`), `RbudJ.bRJ 267 666`, `BatDRG.hRw_SG`,
    `BatRwS.hRbud_S`, `BatCvG.hcovL_FG` (at the final pass, every adversary);
  - `hroot`, `hTwL`, `hTwF` = `BatTfG.hroot_SG`, `hTwL_SG`, `hTwF_SG`.
  The binder `OR` of `ks11` is gone; new binders in its place: the census lane's `.later` facts `hskL` (one skeleton
  for every block), `hpotL` (its potential within `budB .later · uJ`) and `hTl` (block `k`'s `.later` window
  `BatGTL.wLS csL skL` is `WinOK` at `capB .later · uJ`, heads bound `SolLatHeadsS.itemCap`), the same three as in
  `BatOV.ksJ7V` / `BatOVF.ksJ7W`.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedK11`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK11
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOVF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTfG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatCvG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatDRG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVK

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
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT THE PER-KIND BLOCK FAMILY, O DISCHARGED** (module header). -/
noncomputable def ksJ7WK :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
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
    (hB hBi : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  RedK11.ks11 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio csL skL
    (fun qa A h1 hqa hA0 => BatOV.J7OthV.toR JRootT.run JRootT.tower 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent")
      { he := BatWFG.he_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) hU hVV hnI
        hdis := BatDRG.hdis_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20)
        hround := BatWFG.hround_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) hU hVV hnI
        hstab := BatWFG.hstab_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) hU hVV hnI
        hℓ := BatWFG.hℓ_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (hTl qa A h1 hqa hA0) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) hU hVV hnI
        bR := RbudJ.bRJ 267 666
        hRw := BatDRG.hRw_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) _ _ _ _
        hRbud := BatRwS.hRbud_S (Wd := _)
        hcovL := BatCvG.hcovL_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
          (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) (FarDepSJ.hhf_of_pinS cfg.hw hp hL20) _ _ _ _ _ _ _ _ (hTl qa A h1 hqa hA0) hU hVV hnI h0 _ }
      (BatTfG.hroot_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)
        (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) _)
      (fun G _ _ => BatTfG.hTwL_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)
        (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) (hskL qa A h1 hqa hA0) (hpotL qa A h1 hqa hA0) _ G _)
      (fun G _ _ => BatTfG.hTwF_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)
        (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) _ G _))
    hB hBi hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT THE PER-KIND BLOCK FAMILY, O DISCHARGED** (the statement of
`ksJ7WK`). -/
theorem ksSUVJ7WK : type_of% @ksJ7WK := @ksJ7WK

/-! ## Non-vacuity -/

/-- `RedK11`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedK11.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedK11.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVK
