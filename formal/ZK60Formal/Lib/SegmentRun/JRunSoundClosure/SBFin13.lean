/-
Profile J v2 (D109), lane J7b, item 6d: **the D63 top level at SUV with the block facts provider discharged**:
`ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV …) (jPublishedLeak R geom)
εcTarget εJ_d111 εsTarget εzkTarget`.

* **`sealSUV13`** / **`jDeployedSUV_productionReadyL13`**: `FinSl12.sealSUV12` (unedited) with its input `hF` (the block
  facts provider `SBKlP.BlkFactsSG` at the block reader `SBKr` and the per-kind family `RedK11.gBKS`) supplied by
  `SBHfB.hF_all`. A definition whose type is the theorem; its binder list is the punch list: the public premises of
  `sealSUV12` (`hRValid`, `hPins` included) and the privacy lane's v2 premise `W`.

No premise carries a conclusion. No new probability bound; the constants are `sealSUV12`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FinSl12`'s (every public premise at the sample run
`FinSl10.admRunS`; failure control: at `q = 2^100` the soundness target is at least `1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl12
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHfB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFin13

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)

section Seal

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R) (geom : ZK60.Lib.SegmentRun.JPrivacy.Leakage.JChunkGeom)

set_option linter.defProp false in
/-- **THE D63 TOP LEVEL AT SUV WITH THE BLOCK FACTS PROVIDER DISCHARGED** (module header): `FinSl12.sealSUV12` with
`hF := SBHfB.hF_all ..`. -/
noncomputable def sealSUV13 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio hRValid hPins W =>
  FinSl12.sealSUV12 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR geom hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio
    (SBHfB.hF_all Lq hL20 R cfg hp hdom hL64 h64 U hU hbij hK sJ0 b0 o0 s0 hR nI h0) hRValid hPins W

end Seal

/-- **THE D63 TOP LEVEL AT SUV WITH THE BLOCK FACTS PROVIDER DISCHARGED** (the statement of `sealSUV13`). -/
theorem jDeployedSUV_productionReadyL13 : type_of% @sealSUV13 := @sealSUV13

/-! ## Non-vacuity -/

/-- `FinSl12`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinSl12.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinSl12.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFin13
