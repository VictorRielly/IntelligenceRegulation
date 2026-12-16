/-
D108, the S bundle's window system (the J7 instance lane): **the window lane's items plugged into the final
knowledge-soundness theorem** (`RedG9.ks9` at `d0 := SBHs2.d0F b0`).

* **`ksJ7`**: `RedG9.ks9` with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`):
  - `gT := BatGTL.gTL …` (the tower windows, the block `.later` windows at the position lane's later reader);
  - `O := BatOth.J7OthR.toQ .run .tower 0 1 40989 lbl (OR qa A ..) .anchor .plan … (CBFor2.chsW_hwin _)
    (BatHcO.hcFirst_O …)`: the roots, their separations (`decide`), the rung data, `hwin` and `hcFirst` supplied;
  - `hcR`, `hcT`, `hcA`, `hcP` by `rfl`.
  A definition whose type is the theorem; its binder list is the punch list. New binders: `csL`, `skL` (the block
  `.later` windows' state and skeleton, the census lane's later cover at S) and `OR` (O's sixteen remaining window
  fields, `BatOth.J7OthR` at S's objects). The position lane's `hB hBi hBT`, the census lane's `co hcLaterF …` and
  the public pins stay binders as in `ks9`.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedG9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOth
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatKs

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

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM WITH THE WINDOW LANE'S ITEMS PLUGGED IN** (module header). -/
noncomputable def ksJ7 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    (OR : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  RedG9.ks9 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 (SBHs2.d0F b0) o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (fun qa A h1 hqa hA0 => BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0))
    (fun qa A h1 hqa hA0 => BatOth.J7OthR.toQ JRootT.run JRootT.tower 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") (OR qa A h1 hqa hA0)
      JRootT.anchor JRootT.plan (by decide) (by decide) (by decide) (by decide) (by decide)
      (CBFor2.chsW_hwin _)
      (BatHcO.hcFirst_O Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 A hR nI
        (BatGTL.wLS Lq R cfg sJ0 o0 (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0)) h0))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM, WINDOW LANE PLUGGED IN** (the statement of `ksJ7`). -/
theorem ksSUVJ7 : type_of% @ksJ7 := @ksJ7

/-! ## Non-vacuity -/

/-- `BatGT`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatKs
