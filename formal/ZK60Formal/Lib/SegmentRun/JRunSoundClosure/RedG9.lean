/-
Profile J v2 (D109), the reduction lane: **the final theorem at SUV with the position lane's deliveries plugged in
(`dry9_badSUV`, `soundSUV9`) and its knowledge-soundness twin (`ks9`, `ksSUV9`)**.

* **`hSE`** / **`hSiE`**: the stage-window fields `hS` / `hSi` of `SWFnA.dry5g_badSUV` at the window family
  `RedGs.gSF` (the stage heads at the adversary's output bound to the extended pass `vOCSE`, a prefix of the run heads
  of that pass, with at most `NRS` items), from the position lane's `SolPosStageS.hS` / `hSi` (every output) and
  `OC.run_bind`. `vOCSE2`'s output is `vOCSE`'s (`RDSe2.vOCSE2_run`), so this is the same fact the position lane
  states at the final pass (`SolPosStageS.hS_final` / `hSi_final`).
* **`dry9_badSUV`**: `RedG6.dry7g_badSUV` at `Zh := RedHk.ZhS cfg`, `sH := RedHk.sHS cfg sJ0`,
  `eI := RedHk.eIS cfg sJ0`, `hok := RedHk.hokS …` (as `RedD8.dry8_badSUV`), `hS := hSE`, `hSi := hSiE`, and
  `hposN`, `hFn` from the position lane's `SolPosFinalS.posFn_closed … hd0` (its `.1`, `.2`): every block premise of
  `SWFnB.posFn_SD2` discharged at S's actual objects (`SolPosAtS.blocksS`), for every adversary.
* **`ks9`** / **`ksSUV9`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) FinD111.εJ_d111` from
  `dry9_badSUV` at every adversary (`FinD111.ksSUV_of`), every remaining lane item a family over `(qa, A)` with
  `1 ≤ qa < 2^100` and `A.Bounded qa`: `gT O hcR hcT hcA hcP` (the window lane), `hB hBi hBT` (the position lane),
  `co hcLaterF hcMF hcScF hcRelF hcLkF` (the census lane). Definitions whose types are the theorems; their binder
  lists are the punch list.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SolPosFinalS`'s (every public position premise at the actual deployed
configuration, an admitted token; failure controls: an out-of-vocabulary token, a fallback claim of length 110).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedG6
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinD111
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosFinalS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosStageS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedG9

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE)

/-! ## 1. The stage-window fields at the extended pass -/

section Stage

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ)

/-- **`hS` AT THE EXTENDED PASS**: the stage heads at the adversary's output bound to `vOCSE` are a prefix of that
pass's run heads (the position lane's `SolPosStageS.hS` at that output). -/
theorem hSE (G : QB Lq → Dig) (s : JStW4) :
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s).heads ()
      (((aProj s0 A).bind (vOCSE cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((vOCSE cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS ((aProj s0 A).run G)).run G) := by
  rw [OC.run_bind]
  exact SolPosStageS.hS Lq cfg hL20 hdom U hbij sJ0 d0 o0 s0 A nI _ s

/-- **`hSi` AT THE EXTENDED PASS**: those heads carry at most `NRS` items (the position lane's `SolPosStageS.hSi`). -/
theorem hSiE (G : QB Lq → Dig) (s : JStW4) :
    (((RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s).heads ()
      (((aProj s0 A).bind (vOCSE cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS)).run G)).flatMap
        (SolPosListS.stepsS Lq cfg).items).length ≤ NRS :=
  SolPosStageS.hSi Lq cfg hL20 hdom U hbij sJ0 d0 o0 s0 A nI _ s

end Stage

/-! ## 2. The final theorem with the deliveries plugged in -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH THE POSITION LANE'S DELIVERIES PLUGGED IN**: `RedG6.dry7g_badSUV` at `Zh := ZhS`, `sH := sHS`,
`eI := eIS`, `hok := hokS`, `hS := hSE`, `hSi := hSiE`, `hposN`, `hFn` from `SolPosFinalS.posFn_closed … hd0`. A
definition whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry9_badSUV (A : AdvS Hdr Lq) (qa : ℕ) :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) hPV hVV hEF hPv hnI
    gT O hcR hcT hcA hcP hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF (h0 : o0.1.1 = []) hio =>
  RedG6.dry7g_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ
    tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0) (RedHk.eIS cfg sJ0) gT O hcR hcT
    hcA hcP
    (fun G s => hSE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    (fun G s => hSiE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    hB hBi hBT
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).1
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).2
    co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (fun k G => RedHk.hokS Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 RDLn.NRS cfg.P₀.blockKey RDLn.NRS
      ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom s0 A hL20 hL64 hd0 h0 k G)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV KNOWLEDGE-SOUNDNESS TWIN OVER `dry9_badSUV`**: every remaining lane item a family over `(qa, A)`. -/
noncomputable def ks9 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (gT O : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcR hcT hcA hcP : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  FinD111.ksSUV_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (fun qa A h1 hqa hA0 =>
      dry9_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR A qa hdom hWeights hIn hOut dBase
        rJ tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (gT qa A h1 hqa hA0) (O qa A h1 hqa hA0)
        (hcR qa A h1 hqa hA0) (hcT qa A h1 hqa hA0) (hcA qa A h1 hqa hA0) (hcP qa A h1 hqa hA0)
        (hB qa A h1 hqa hA0) (hBi qa A h1 hqa hA0) (hBT qa A h1 hqa hA0) (co qa A h1 hqa hA0)
        (hcLaterF qa A h1 hqa hA0) (hcMF qa A h1 hqa hA0) (hcScF qa A h1 hqa hA0) (hcRelF qa A h1 hqa hA0)
        (hcLkF qa A h1 hqa hA0) h0 hio)

end Final

/-- **THE FINAL THEOREM AT SUV, POSITION DELIVERIES PLUGGED IN** (the statement of `dry9_badSUV`). -/
theorem soundSUV9 : type_of% @dry9_badSUV := @dry9_badSUV

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111, POSITION DELIVERIES PLUGGED IN** (the statement of `ks9`). -/
theorem ksSUV9 : type_of% @ks9 := @ks9

/-! ## Non-vacuity -/

/-- `SolPosFinalS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SolPosFinalS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SolPosFinalS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedG9
