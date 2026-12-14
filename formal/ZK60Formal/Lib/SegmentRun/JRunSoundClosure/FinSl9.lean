/-
Profile J v2 (D109), the reduction lane: **the D63 top level at SUV with the delivered pieces plugged in**:
`ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV …) (jPublishedLeak R geom)
εcTarget εJ_d111 εsTarget εzkTarget` (`FinSeal.jDeployedSUV_productionReadyL` with three fields discharged).

* **`dom47S`**: the domain pin `hdom` gives the completeness lane's start-length premise (`86 ≠ 47`).
* **`sealSUV9`** / **`jDeployedSUV_productionReadyL9`**: the record with
  - `circuit`: `shieldU1_circuitIff` (discharged);
  - `complete`: DISCHARGED from the completeness lane's closed `SolCompClosedJ.jDeployedSV_complete` (public premises
    `hRValid`, `hPins`, and `dom47S hdom`; no freshness or site premise) through `FinSeal.completeSUV_of_SV`: SUV has
    SV's prover and verifier and the same accepted-output event, and every full input opening is a radius-768 one
    (`DeployedV2V.jDeployedSUV_opensIn_of`), so the transfer goes from SV to SUV;
  - `sound`: `RedG9.ks9` (the guarded route, with the position lane's `hposN`, `hFn`, `hS`, `hSi` plugged in; the
    window, position and census lanes' remaining items for every adversary, `εJ_d111`);
  - `binding`: DISCHARGED from the binding lane's `AstBindS.jDeployedSUV_binding` (no premise beyond the protocol's
    own parameters);
  - `zk`, `semantic`: from the privacy lane's v2 premise `W : DeployedV2Witness.JDeployedDagFSSaltWitnessS …`
    (`jDeployedS_zkL_and_sem_d63`, transferred by `FinSeal.zkSUV_of_S` / `semSUV_of_S`).
  A definition whose type is the theorem; its binder list is the punch list.

No premise carries a conclusion. No probability bound; the constants are the targets' and `εJ_d111`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the admitted run `admRunS`, the seal's completeness premises
(`R.Valid`, `JConfigPinsS`, the domain pin and `dom47S`'s conclusion) hold at the actual deployed configuration, and
the soundness target is below `1` at `0`; failure control: at `q = 2^100` the soundness target is at least `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSeal
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedG9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AstBindS
import ZK60Formal.Lib.SegmentRun.JHonest.SolCompClosedJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl9

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (jPublishedLeak)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111 (εJ_d111)

/-- **The domain pin gives the completeness lane's start-length premise** (`86 ≠ 47`). -/
theorem dom47S {domain : List UInt8}
    (hdom : domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) :
    (startMsg domain).length ≠ 47 := by
  rw [hdom, FarDepSJ.startLenDomS]
  decide

/-! ## The seal at SUV with the deliveries plugged in -/

section Seal

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R) (geom : ZK60.Lib.SegmentRun.JPrivacy.Leakage.JChunkGeom)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV SEAL WITH COMPLETENESS, BINDING AND THE POSITION FIELDS DISCHARGED**: `ProductionReadyL` at
`jDeployedShieldProtocolSUV` with soundness at `εJ_d111`. A definition whose type is the theorem; its binder list is
the punch list (public premises, the window / position / census lanes' soundness items for every adversary, the
privacy lane's v2 zero-knowledge premise). -/
noncomputable def sealSUV9 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio gT O hcR hcT hcA hcP hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (W : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    FinSeal.completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (SolCompClosedJ.jDeployedSV_complete Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins
        (dom47S hdom)),
    RedG9.ks9 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB hd0
      hPV hVV hEF hPv hnI h0 hio gT O hcR hcT hcA hcP hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF,
    AstBindS.jDeployedSUV_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB,
    FinSeal.zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).1,
    FinSeal.semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- **THE D63 TOP LEVEL AT SUV, COMPLETENESS / BINDING / POSITIONS DISCHARGED** (the statement of `sealSUV9`). -/
theorem jDeployedSUV_productionReadyL9 : type_of% @sealSUV9 := @sealSUV9

/-! ## Non-vacuity -/

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ (admRunS admRunS_valid)

/-- Premises: the admitted run and the failure control (the soundness target is at least `1` at `2^100`). Honest: the
seal's completeness premises at the actual deployed configuration, and the soundness target below `1` at `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS ∧ 1 ≤ εJ_d111 (2 ^ 100)
  honestAccepts R := R.Valid ∧ SampleSJ.JConfigPinsS R (jDeployedConfigS R)
    ∧ (jDeployedConfigS R).domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes
    ∧ (startMsg (jDeployedConfigS R).domain).length ≠ 47 ∧ εJ_d111 0 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, ⟨rfl, FinD111.one_le_εJ_d111_of_ge le_rfl⟩, admRunS_valid, CompleteSVJ.jConfigPinsS_adm,
    (jDeployedConfigS_dom admRunS).1, dom47S (jDeployedConfigS_dom admRunS).1, FinD111.εJ_d111_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl9
