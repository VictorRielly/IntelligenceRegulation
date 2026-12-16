/- The SUV assembly at the joint-exposure privacy witness, retaining the public and block-provider inputs. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl12
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1HidJoint
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK12
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolSealB1J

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
/-- The current SUV assembly at the joint-exposure witness. The public inputs and block-provider input are the current reduction's; the target bounds and leakage are unchanged. -/
noncomputable def sealSUV12_b1 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio hF
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (W : ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint.JDeployedB1WitnessSJ Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    FinSeal.completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (SolCompClosedJ.jDeployedSV_complete Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins
        (FinSl9.dom47S hdom)),
    RedK12.ks12 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB
      hPV hVV hEF hPv hnI h0 hio hF,
    AstBindS.jDeployedSUV_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB,
    FinSeal.zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J geom W).1,
    FinSeal.semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- The same production-readiness statement with the joint-exposure privacy witness as its privacy input. -/
theorem jDeployedSUV_productionReadyL12_b1 : type_of% @sealSUV12_b1 := @sealSUV12_b1

/-! ## Non-vacuity -/

/-- The admitted-run public-parameter fixture and its over-budget failure control. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinSl10.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinSl10.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolSealB1J
