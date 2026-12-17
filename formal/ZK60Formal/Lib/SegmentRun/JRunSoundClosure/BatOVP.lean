/-
D108, the S bundle's window system (the J7 instance lane): **the final knowledge-soundness theorem at SUV at the
PER-KIND block family, with O and the run-prefix fields `hB`, `hBi` discharged** (the ruling on FINDING red-sH2,
option (a)).

* **`ksJ7WP`** / **`ksSUVJ7WP`**: `BatOVK.ksJ7WK` with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`), at
  `gB := RedK11.gBKS A` (`BatGTG.gBK .. RedGk.sHKS`, `hkw` by `rfl`), `gT := BatHcG.gTLG .. csL skL (gBKS A)`:
  `hB := BatPsG.hB_EG ..`, `hBi := BatPsG.hBi_EG ..` (bind producer identity `BatPsG.hhdB_LG`, `rfl`; the public
  pins `SBHs2.d0F_hd0 b0`, `h0`). The binders `hB`, `hBi` are gone; none is added.
  Remaining binders: the public premises; the census lane's `.later` items `csL`, `skL`, `hskL`, `hpotL`, `hTl`; the
  five window fields `hcLaterF hcMF hcScF hcRelF hcLkF`.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatPsG`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOVK
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPsG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVP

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
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT THE PER-KIND BLOCK FAMILY, O, `hB`, `hBi` DISCHARGED** (module
header). -/
noncomputable def ksJ7WP :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    hskL hpotL hTl
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  BatOVK.ksJ7WK Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio csL skL hskL hpotL hTl
    (fun qa A h1 hqa hA0 G k j hj => BatPsG.hB_EG Lq hL20 cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR
      (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl)
      (BatPsG.hhdB_LG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))
      (SBHs2.d0F_hd0 b0) h0 G k j hj)
    (fun qa A h1 hqa hA0 G k j hj => BatPsG.hBi_EG Lq hL20 cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR
      (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))
      (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl)
      (BatPsG.hhdB_LG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)
        (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))
      G k j hj)
    hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT THE PER-KIND BLOCK FAMILY, O, `hB`, `hBi` DISCHARGED** (the statement
of `ksJ7WP`). -/
theorem ksSUVJ7WP : type_of% @ksJ7WP := @ksJ7WP

/-! ## Non-vacuity -/

/-- `BatPsG`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatPsG.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatPsG.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOVP
