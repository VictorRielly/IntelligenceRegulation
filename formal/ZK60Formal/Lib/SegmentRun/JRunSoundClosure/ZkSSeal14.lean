/-
Profile J v2 (D109), route (b1), D110: **the D63 top level at SUV with the block facts provider discharged and the
privacy input the admissible-input witness**:
`ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV …) (jPublishedLeak R geom)
εcTarget εJ_d111 εsTarget εzkTarget`, the conclusion of `FinSl12.sealSUV12` (and of `SBFin13.sealSUV13`).

* **`sealSUV14`** / **`jDeployedSUV_productionReadyL14`**: the term of `FinSl12.sealSUV12` with `hF :=
  SBHfB.hF_all ..` (as in `SBFin13.sealSUV13`), and the zero-knowledge / semantic-hiding fields from
  `ZkSRemap.jDeployedS_zkL_and_sem_d63_b1Adm geom W` through `FinSeal.zkSUV_of_S` / `FinSeal.semSUV_of_S`, with
  `W : ZkSAWit.JDeployedB1WitnessSA ..` (the privacy witness on admissible inputs; the refused inputs go through the
  proved remap step). A definition whose type is the theorem; its binder list is the punch list: the public premises
  of `sealSUV13` and the admissible-input witness `W`.
* **`sealSUV14D`** / **`jDeployedSUV_productionReadyL14D`**: `sealSUV14` at `W := ZkSAsm.assembleS .. hPins hdom hp
  Dp`, so the only non-public binder is `Dp : ZkSAsm.DPartA ..` (piece [D]: the draw readers and the four
  decomposition fields `D1 D2 build hdecomp_some`).

No premise carries a conclusion. No new probability bound; the constants are `sealSUV12`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FinSl12`'s (every public premise at the sample run
`FinSl10.admRunS`; failure control: at `q = 2^100` the soundness target is at least `1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl12
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHfB
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSRemap
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSAsm
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ZkSSeal14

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
/-- **THE D63 TOP LEVEL AT SUV, BLOCK FACTS DISCHARGED, PRIVACY FROM THE ADMISSIBLE-INPUT WITNESS** (module header). -/
noncomputable def sealSUV14 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (W : ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit.JDeployedB1WitnessSA Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    FinSeal.completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (HonCompClosedJ.jDeployedSV_complete Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins
        (FinSl9.dom47S hdom)),
    RedK12.ks12 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB
      hPV hVV hEF hPv hnI h0 hio
      (SBHfB.hF_all Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 hR nI h0),
    PrvBindS.jDeployedSUV_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB,
    FinSeal.zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.ZkSRemap.jDeployedS_zkL_and_sem_d63_b1Adm geom W).1,
    FinSeal.semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.ZkSRemap.jDeployedS_zkL_and_sem_d63_b1Adm geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE D63 TOP LEVEL AT SUV WITH THE PRIVACY INPUT REDUCED TO PIECE [D]** (module header): `sealSUV14` at the
witness `ZkSAsm.assembleS .. hPins hdom hp Dp` (pieces [B] and [C] and the prover fields built from the public
premises; `Dp` the draw readers and the four decomposition fields). -/
noncomputable def sealSUV14D :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (Dp : ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm.DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm.bPartS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
        hPins hdom hp)) =>
  (sealSUV14 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR geom hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio hRValid hPins
    (ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm.assembleS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      hPins hdom hp Dp) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- **THE D63 TOP LEVEL AT SUV, BLOCK FACTS DISCHARGED, PRIVACY FROM THE ADMISSIBLE-INPUT WITNESS** (the statement
of `sealSUV14`). -/
theorem jDeployedSUV_productionReadyL14 : type_of% @sealSUV14 := @sealSUV14

/-- **THE D63 TOP LEVEL AT SUV WITH THE PRIVACY INPUT REDUCED TO PIECE [D]** (the statement of `sealSUV14D`). -/
theorem jDeployedSUV_productionReadyL14D : type_of% @sealSUV14D := @sealSUV14D

/-! ## Non-vacuity -/

/-- `FinSl12`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinSl12.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinSl12.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.ZkSSeal14
