/-
Profile J v2 (D109), the reduction lane: **the D63 top level at SUV at the PER-KIND block family** (the ruling on
FINDING red-sH2, option (a)): `ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV …)
(jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget`.

* **`sealSUV11`** / **`jDeployedSUV_productionReadyL11`**: `FinSl10.sealSUV10` with `sound := RedK11.ks11` (the M side
  slot, the census slot discharged, the per-kind family `RedK11.gBKS`); `circuit`, `complete`, `binding` discharged as
  in `FinSl10`; `zk`, `semantic` from the privacy lane's v2 premise `W`. A definition whose type is the theorem; its
  binder list is the punch list: the public premises, the window lane's `csL`, `skL`, `OR`, the position lane's `hB`,
  `hBi` at the per-kind family, the five window fields `hcLaterF hcMF hcScF hcRelF hcLkF`, and `W`.

The public premises are `FinSl10.sealSUV10`'s, satisfiable together at one run (`FinSl10.pubSatAdm`).

No premise carries a conclusion. No new probability bound; the constants are the targets' and `εJ_d111`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FinSl10`'s (every public premise at the admitted run `admRunS`; failure
control: at `q = 2^100` the soundness target is at least `1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl10
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK11
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl11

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

section Seal

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R) (geom : ZK60.Lib.SegmentRun.JPrivacy.Leakage.JChunkGeom)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV SEAL AT THE PER-KIND BLOCK FAMILY** (module header): `ProductionReadyL` at `jDeployedShieldProtocolSUV`
with soundness at `εJ_d111` from `RedK11.ks11`. A definition whose type is the theorem; its binder list is the punch
list. -/
noncomputable def sealSUV11 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio csL skL OR hB hBi hcLaterF hcMF hcScF hcRelF hcLkF
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (W : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    FinSeal.completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (SolCompClosedJ.jDeployedSV_complete Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins
        (FinSl9.dom47S hdom)),
    RedK11.ks11 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB
      hPV hVV hEF hPv hnI h0 hio csL skL OR hB hBi hcLaterF hcMF hcScF hcRelF hcLkF,
    AstBindS.jDeployedSUV_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB,
    FinSeal.zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).1,
    FinSeal.semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- **THE D63 TOP LEVEL AT SUV AT THE PER-KIND BLOCK FAMILY** (the statement of `sealSUV11`). -/
theorem jDeployedSUV_productionReadyL11 : type_of% @sealSUV11 := @sealSUV11

/-! ## Non-vacuity -/

/-- `FinSl10`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinSl10.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinSl10.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl11
