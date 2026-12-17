/-
Profile J v2 (D109), the reduction lane: **the final knowledge-soundness theorem at SUV with the census slot
discharged and the window and position lanes' deliveries plugged in** (`ks10`, `ksSUV10`).

* **`hhdB_L`**: the bind producer identity at the window lane's tower family `BatGTL.gTL`:
  `(gTL … k .bind).heads () = SolPosBindS.bindHeads … k` (`rfl`), the position lane's `hhd` for its bind fields;
* **`ks10`** / **`ksSUV10`**: `RedCh9.ks9h` (census slot discharged by `SBCqS.cenSU_coS_kc`) at `d0 := SBHs2.d0F b0`
  (`hd0 := SBHs2.d0F_hd0 b0`), with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`):
  - `gT := BatGTL.gTL …`, `O := BatOth.J7OthR.toQ … (OR qa A ..) … (BatHcO.hcFirst_O …)`, `hcR` … `hcP` by `rfl`
    (exactly the window lane's `BatKs.ksJ7` plug-ins);
  - `hB := SolPosBindParseJ.hB_E … hhdB_L …`, `hBi := SolPosBindParseJ.hBi_E … hhdB_L …` (the position lane's bind
    fields at the extended pass `vOCSE`, the consumer the chain reads), `hBT := BatGTL.hBT_L …` (the position lane's
    `SolLatHeadsS.hBT_E` at `gTL`).
  A definition whose type is the theorem; its binder list is the punch list: the public premises, `h0`, the window
  lane's `csL`, `skL` (the block `.later` windows' state and skeleton) and `OR` (O's remaining window fields), and the
  census lane's five window fields `hcLaterF hcMF hcScF hcRelF hcLkF`.

No premise carries a conclusion. No new probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedCh9`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedCh9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatKs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosBindParseJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedK10

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT)

/-! ## 1. The bind producer identity at the window lane's tower family -/

section Bind

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)

/-- **The bind producer identity at `gTL`** (the position lane's `hhd` for `hB_E` / `hBi_E`). -/
theorem hhdB_L (k : Fin blocks) :
    (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .bind).heads ()
      = SolPosBindS.bindHeads Lq cfg sJ0 k := rfl

end Bind

/-! ## 2. The final knowledge-soundness theorem -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, CENSUS SLOT DISCHARGED, WINDOW AND POSITION DELIVERIES PLUGGED
IN** (module header). -/
noncomputable def ks10 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    (OR : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  RedCh9.ks9h Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 (SBHs2.d0F b0) o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB (SBHs2.d0F_hd0 b0) hPV hVV hEF hPv hnI h0 hio
    (fun qa A h1 hqa hA0 => BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0))
    (fun qa A h1 hqa hA0 => BatOth.J7OthR.toQ JRootT.run JRootT.tower 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") (OR qa A h1 hqa hA0)
      JRootT.anchor JRootT.plan (by decide) (by decide) (by decide) (by decide) (by decide)
      (CBFor2.chsW_hwin _)
      (BatHcO.hcFirst_O Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 A hR nI
        (BatGTL.wLS Lq R cfg sJ0 o0 (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)) h0))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun qa A h1 hqa hA0 G k j hj => SolPosBindParseJ.hB_E Lq hL20 cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0
      A hR (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
        (skL qa A h1 hqa hA0))
      (hhdB_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
        (skL qa A h1 hqa hA0))
      (SBHs2.d0F_hd0 b0) h0 G k j hj)
    (fun qa A h1 hqa hA0 G k j hj => SolPosBindParseJ.hBi_E Lq hL20 cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0
      A hR (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
        (skL qa A h1 hqa hA0))
      (hhdB_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
        (skL qa A h1 hqa hA0))
      G k j hj)
    (fun qa A h1 hqa hA0 => BatGTL.hBT_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0))
    hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111, CENSUS SLOT DISCHARGED, WINDOW AND POSITION DELIVERIES
PLUGGED IN** (the statement of `ks10`). -/
theorem ksSUV10 : type_of% @ks10 := @ks10

/-! ## Non-vacuity -/

/-- `RedCh9`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedCh9.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedCh9.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedK10
