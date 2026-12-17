/-
Profile J v2 (D109), the reduction lane: **the final knowledge-soundness theorem at SUV at the PER-KIND block family**
(the ruling on FINDING red-sH2, option (a); `ks11`, `ksSUV11`).

* **`gBKS A`**: the per-kind block family `BatGTG.gBK … (RedGk.sHKS cfg sJ0)` at `d0 := SBHs2.d0F b0` (`M` at
  `SBShF.sHM`, `Lk` at `SBShF.sHL`, every other kind at `RedHk.sHS`);
* **`ks11`** / **`ksSUV11`**: `RedG9k.ks9k` (M side slot, census slot discharged, per-kind family) at
  `d0 := SBHs2.d0F b0` (`hd0 := SBHs2.d0F_hd0 b0`), with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`):
  - `gT := BatHcG.gTLG … csL skL (gBKS A)` (the tower windows at the per-kind family's own fixed point);
  - `O := BatOth.J7OthR.toQ … (OR qa A ..) … (BatHcG.hcFirst_OG … (gBKS A) sHKS rfl h0)`, `hcR` … `hcP` by `rfl`
    (the window lane's plug-ins, at the per-kind family);
  - `hBT := BatHcG.hBT_LG …` (the position lane's tower-kind heads at `gBKS A`).
  A definition whose type is the theorem; its binder list is the punch list: the public premises, `h0`, the window
  lane's `csL`, `skL`, `OR`, the position lane's bind fields `hB`, `hBi` at the per-kind family, and the five window
  fields `hcLaterF hcMF hcScF hcRelF hcLkF` (the `M` / `Lk` fields at their own head starts).

No premise carries a conclusion. No new probability bound: `RedCm`'s per-adversary bound
`(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111 qa`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedG9k`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedG9k
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK10
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedK11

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

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

/-- **The per-kind block family at `d0 := d0F b0`** (the ruling's family: `M` at `sHM`, `Lk` at `sHL`, every other
kind at `sHS`). -/
noncomputable def gBKS (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (A : AdvS Hdr Lq) :=
  BatGTG.gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR (RedGk.sHKS cfg sJ0)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV AT THE PER-KIND BLOCK FAMILY** (module header). -/
noncomputable def ks11 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    (OR : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  RedG9k.ks9k Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 (SBHs2.d0F b0) o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB (SBHs2.d0F_hd0 b0) hPV hVV hEF hPv hnI h0 hio
    (fun qa A h1 hqa hA0 => BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))
    (fun qa A h1 hqa hA0 => BatOth.J7OthR.toQ JRootT.run JRootT.tower 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") (OR qa A h1 hqa hA0)
      JRootT.anchor JRootT.plan (by decide) (by decide) (by decide) (by decide) (by decide)
      (CBFor2.chsW_hwin _)
      (BatHcG.hcFirst_OG Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 A hR nI
        (BatGTL.wLS Lq R cfg sJ0 o0 (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0))
        (gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A) (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl) h0))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hB hBi
    (fun qa A h1 hqa hA0 => BatHcG.hBT_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)
      (RedGk.sHKS cfg sJ0) (fun _ _ _ => rfl))
    hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111, AT THE PER-KIND BLOCK FAMILY** (the statement of `ks11`). -/
theorem ksSUV11 : type_of% @ks11 := @ks11

/-! ## Non-vacuity -/

/-- `RedG9k`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedG9k.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedG9k.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedK11
