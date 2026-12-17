/-
Profile J v2 (D109), the reduction lane: **the final theorem at SUV with the header data, the output guard and the
position facts supplied (`dry8_badSUV`, `soundSUV8`) and its knowledge-soundness twin (`ks8`, `ksSUV8`)**.

* **`dry8_badSUV`**: `RedD7.dry7_badSUV` at `Zh := RedHk.ZhS cfg`, `sH := RedHk.sHS cfg sJ0`, `eI := RedHk.eIS cfg sJ0`,
  `hok := RedHk.hokS …` (public premises `hL20`, `hL64`, `hd0`, `h0`), and `hposN`, `hFn` from the J7c lane's
  `SWPosD.posFn_SD … hd0 hBlkS` (its `.1`, `.2`): the binder `hBlkS` replaces `hposN`, `hFn`.
* **`ks8`** / **`ksSUV8`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) FinD111.εJ_d111` from
  `dry8_badSUV` at every adversary (`FinD111.ksSUV_of`), every remaining lane item a family over `(qa, A)` with
  `1 ≤ qa < 2^100` and `A.Bounded qa`: `gT O hcR hcT hcA hcP` (J7), `hS hSi hB hBi hBT hBlkS hcLaterF hcMF hcScF hcRelF
  hcLkF` (J7c), `co` (J7b). Definitions whose types are the theorems; their binder lists are the punch list.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedHk`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedD7
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinD111
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosD
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedD8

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
/-- **THE DRY RUN WITH THE HEADER DATA, THE GUARD AND THE POSITION FACTS SUPPLIED**: `RedD7.dry7_badSUV` at
`Zh := ZhS`, `sH := sHS`, `eI := eIS`, `hok := hokS`, `hposN`, `hFn` from `SWPosD.posFn_SD … hd0 hBlkS`. A definition
whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry8_badSUV (A : AdvS Hdr Lq) (qa : ℕ) :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) hPV hVV hEF hPv hnI
    gT O hcR hcT hcA hcP hS hSi hB hBi hBT hBlkS co hcLaterF hcMF hcScF hcRelF hcLkF (h0 : o0.1.1 = []) hio =>
  RedD7.dry7_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ tJ
    rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0) (RedHk.eIS cfg sJ0) gT O hcR hcT
    hcA hcP hS hSi hB hBi hBT
    (SWPosD.posFn_SD Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A hd0 hBlkS).1
    (SWPosD.posFn_SD Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A hd0 hBlkS).2
    co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (fun k G => RedHk.hokS Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 RDLn.NRS cfg.P₀.blockKey RDLn.NRS
      ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom s0 A hL20 hL64 hd0 h0 k G)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV KNOWLEDGE-SOUNDNESS TWIN OVER `dry8_badSUV`**: every remaining lane item a family over `(qa, A)`. -/
noncomputable def ks8 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (gT O : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcR hcT hcA hcP : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hS hSi hB hBi hBT hBlkS : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  FinD111.ksSUV_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (fun qa A h1 hqa hA0 =>
      dry8_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR A qa hdom hWeights hIn hOut dBase
        rJ tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (gT qa A h1 hqa hA0) (O qa A h1 hqa hA0)
        (hcR qa A h1 hqa hA0) (hcT qa A h1 hqa hA0) (hcA qa A h1 hqa hA0) (hcP qa A h1 hqa hA0)
        (hS qa A h1 hqa hA0) (hSi qa A h1 hqa hA0) (hB qa A h1 hqa hA0) (hBi qa A h1 hqa hA0)
        (hBT qa A h1 hqa hA0) (hBlkS qa A h1 hqa hA0) (co qa A h1 hqa hA0) (hcLaterF qa A h1 hqa hA0)
        (hcMF qa A h1 hqa hA0) (hcScF qa A h1 hqa hA0) (hcRelF qa A h1 hqa hA0) (hcLkF qa A h1 hqa hA0) h0 hio)

end Final

/-- **THE FINAL THEOREM AT SUV, HEADER DATA AND GUARD PINNED** (the statement of `dry8_badSUV`). -/
theorem soundSUV8 : type_of% @dry8_badSUV := @dry8_badSUV

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111** (the statement of `ks8`). -/
theorem ksSUV8 : type_of% @ks8 := @ks8

/-! ## Non-vacuity -/

/-- `RedHk`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedHk.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedHk.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedD8
