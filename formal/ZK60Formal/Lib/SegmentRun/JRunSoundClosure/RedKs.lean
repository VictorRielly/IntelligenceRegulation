/-
Profile J v2 (D109), the reduction lane: **the SUV twin of `FinalSJ.jDeployedSU_knowledgeSound`** (ruling on FINDING
red-sc1, item 1): `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSUV …) εJ_d111`.

* **`ks7`** / **`ksSUV7`**: `FinD111.ksSUV_of` with its per-adversary bound supplied by `RedD7.soundSUV7` at every
  adversary `A` and budget `1 ≤ qa < 2^100`. The public premises (`hdom`, `hWeights`, `hIn`, `hOut`, `hd0`, `hPV`,
  `hVV`, `hEF`, `hPv`, `hnI`, `h0`, `hio`) and the free data (`sJ0`, `d0`, `o0`, `s0`, `nI`, `dBase`, `rJ`, `tJ`, `rB`,
  `tB`) are fixed once; **every other lane item is a family over the adversary**: a binder of the form
  `∀ (qa : ℕ) (A : AdvS Hdr Lq), 1 ≤ qa → qa < 2 ^ 100 → A.Bounded qa → <the item of soundSUV7 at qa, A>`
  (`Zh sH eI hok`: this lane; `gT O hcR hcT hcA hcP`: J7; `hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF
  hcLkF`: J7c; `co`: J7b). The item types are those of `soundSUV7` (read off by unification). A definition whose type
  is the theorem; its binder list is the punch list.

No premise carries a conclusion: the per-adversary bound is built here from `soundSUV7`, not assumed. The constant is
`εJ_d111` (`FinD111.d111_bound`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FinD111`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedD7
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinD111
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedKs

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
/-- **THE SUV TWIN OF `jDeployedSU_knowledgeSound`**: `FinD111.ksSUV_of` with the per-adversary bound from
`RedD7.dry7_badSUV` at every adversary; each lane item is a family over `(qa, A)` with `1 ≤ qa < 2^100` and
`A.Bounded qa`. A definition whose type is the theorem. -/
noncomputable def ks7 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (Zh : ∀ (qa : ℕ) (A : AdvS Hdr Lq), 1 ≤ qa → qa < 2 ^ 100 → A.Bounded qa → Fin blocks → JOut → List Link.Stp)
    (sH eI : ∀ (qa : ℕ) (A : AdvS Hdr Lq), 1 ≤ qa → qa < 2 ^ 100 → A.Bounded qa → Fin blocks → ℕ)
    (gT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (O : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcR hcT hcA hcP : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hS hSi hB hBi hBT hposN hFn : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hok : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  FinD111.ksSUV_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (fun qa A h1 hqa hA0 =>
      RedD7.dry7_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase
        rJ tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (Zh qa A h1 hqa hA0) (sH qa A h1 hqa hA0)
        (eI qa A h1 hqa hA0) (gT qa A h1 hqa hA0) (O qa A h1 hqa hA0) (hcR qa A h1 hqa hA0) (hcT qa A h1 hqa hA0)
        (hcA qa A h1 hqa hA0) (hcP qa A h1 hqa hA0) (hS qa A h1 hqa hA0) (hSi qa A h1 hqa hA0)
        (hB qa A h1 hqa hA0) (hBi qa A h1 hqa hA0) (hBT qa A h1 hqa hA0) (hposN qa A h1 hqa hA0)
        (hFn qa A h1 hqa hA0) (co qa A h1 hqa hA0) (hcLaterF qa A h1 hqa hA0) (hcMF qa A h1 hqa hA0)
        (hcScF qa A h1 hqa hA0) (hcRelF qa A h1 hqa hA0) (hcLkF qa A h1 hqa hA0) h0 hio (hok qa A h1 hqa hA0))

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111** (the statement of `ks7`): `KnowledgeSound (classifyModelP
R) (jDeployedShieldProtocolSUV …) FinD111.εJ_d111` from the public premises and the lanes' items for every adversary. -/
theorem ksSUV7 : type_of% @ks7 := @ks7

/-! ## Non-vacuity -/

/-- `FinD111`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinD111.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinD111.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedKs
