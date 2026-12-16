/-
Profile J v2 (D109), the reduction lane, the ruling on FINDING red-sH2 (option (a)) and the accepted classification
(item 13): **the final theorem at SUV and its knowledge-soundness twin at the PER-KIND block family**
`BatGTG.gBK … (RedGk.sHKS cfg sJ0)` (`M` at `SBShF.sHM`, `Lk` at `SBShF.sHL`, every other kind at `RedHk.sHS`).

* **`dry9k_badSUV`** / **`soundSUV9k`**: `RedCh9.dry9h_badSUV`'s twin over `RedGk.dry7k_badSUV` at `gB := gBK …
  sHKS`, `sHK := sHKS`, `hkw := rfl`, `hsIO := rfl`; as before `hS := RedG9.hSE`, `hSi := RedG9.hSiE`, `hposN`, `hFn`
  from `SolPosFinalS.posFn_closed … hd0`, and the IO window's guard `hok := RedHk.hokS` (the IO kind keeps `sHS`);
* **`ks9k`** / **`ksSUV9k`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) FinD111.εJ_d111`
  from `dry9k_badSUV` at every adversary through `RedXm.ksSUV_ofM` (the M side slot's allowance `sQ4`, `sF4`), every
  remaining lane item a family over `(qa, A)` with `1 ≤ qa < 2^100` and `A.Bounded qa`: `gT O hcR hcT hcA hcP` (the
  window lane), `hB hBi hBT` (the position lane, now at `gBK`), `hcLaterF hcMF hcScF hcRelF hcLkF` (the census lane; the
  `M` / `Lk` fields at their own head starts). Definitions whose types are the theorems; their binder lists are the
  punch list.

No premise carries a conclusion. No new probability bound: `RedCm`'s per-adversary bound
`(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111 qa`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SolPosFinalS`'s (via `RedG9`: every public position premise at the actual
deployed configuration, an admitted token; failure controls: an out-of-vocabulary token, a fallback claim of length
110).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedGk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedG9k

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

section Final9

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL DRY RUN AT THE PER-KIND BLOCK FAMILY**: `RedGk.dry7k_badSUV` at `gB := BatGTG.gBK … sHKS`
(`hkw`, `hsIO` by `rfl`), the stage fields `hSE` / `hSiE`, the position lane's `hposN` / `hFn`, the IO guard
`RedHk.hokS`. A definition whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry9k_badSUV (A : AdvS Hdr Lq) (qa : ℕ) :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) hPV hVV hEF hPv hnI
    gT O hcR hcT hcA hcP hB hBi hBT hcLaterF hcMF hcScF hcRelF hcLkF (h0 : o0.1.1 = []) hio =>
  RedGk.dry7k_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ
    tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI
    (BatGTG.gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedGk.sHKS cfg sJ0)) (RedGk.sHKS cfg sJ0)
    (fun _ _ _ => rfl) rfl gT O hcR hcT hcA hcP
    (fun G s => RedG9.hSE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    (fun G s => RedG9.hSiE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    hB hBi hBT
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).1
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).2
    hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (fun k G => RedHk.hokS Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 RDLn.NRS cfg.P₀.blockKey RDLn.NRS
      ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom s0 A hL20 hL64 hd0 h0 k G)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV KNOWLEDGE-SOUNDNESS TWIN AT THE PER-KIND BLOCK FAMILY** (`RedXm.ksSUV_ofM` over `dry9k_badSUV`). -/
noncomputable def ks9k :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (gT O : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcR hcT hcA hcP : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  RedXm.ksSUV_ofM Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (fun qa A h1 hqa hA0 =>
      dry9k_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR A qa hdom hWeights hIn hOut dBase
        rJ tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (gT qa A h1 hqa hA0) (O qa A h1 hqa hA0)
        (hcR qa A h1 hqa hA0) (hcT qa A h1 hqa hA0) (hcA qa A h1 hqa hA0) (hcP qa A h1 hqa hA0)
        (hB qa A h1 hqa hA0) (hBi qa A h1 hqa hA0) (hBT qa A h1 hqa hA0)
        (hcLaterF qa A h1 hqa hA0) (hcMF qa A h1 hqa hA0) (hcScF qa A h1 hqa hA0) (hcRelF qa A h1 hqa hA0)
        (hcLkF qa A h1 hqa hA0) h0 hio)

end Final9

/-- **THE FINAL THEOREM AT SUV AT THE PER-KIND BLOCK FAMILY** (the statement of `dry9k_badSUV`). -/
theorem soundSUV9k : type_of% @dry9k_badSUV := @dry9k_badSUV

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111, AT THE PER-KIND BLOCK FAMILY** (the statement of `ks9k`). -/
theorem ksSUV9k : type_of% @ks9k := @ks9k

/-! ## Non-vacuity -/

/-- `RedG9`'s (`SolPosFinalS`'s, module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedG9.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedG9.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedG9k
