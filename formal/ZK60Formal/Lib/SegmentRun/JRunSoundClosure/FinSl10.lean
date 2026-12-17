/-
Profile J v2 (D109), the reduction lane: **the D63 top level at SUV with the census slot discharged and the window and
position lanes' deliveries plugged in**: `ProductionReadyL (classifyModelP R) (classifyArithP R)
(jDeployedShieldProtocolSUV …) (jPublishedLeak R geom) εcTarget εJ_d111 εsTarget εzkTarget`.

* **`sealSUV10`** / **`jDeployedSUV_productionReadyL10`**: `FinSl9.sealSUV9` with `sound := RedK10.ks10` (census slot
  from `SBCqS.cenSU_coS_kc`; `gT`, `O`, `hcR` … `hcP` from the window lane; `hB`, `hBi`, `hBT` from the position lane;
  `hd0` at `d0 := SBHs2.d0F b0`); `circuit`, `complete`, `binding` discharged as in `FinSl9`; `zk`, `semantic` from the
  privacy lane's v2 premise `W`. A definition whose type is the theorem; its binder list is the punch list: the
  public premises, the window lane's `OR`, `csL`, `skL`, the five window fields `hcLaterF hcMF hcScF hcRelF hcLkF`,
  and `W`.
* **`pubSatAdm`**: EVERY PUBLIC PREMISE of `sealSUV10` holds together at ONE run: `Lq = 2^20`, `R := admRunS`,
  `cfg := jDeployedConfigS admRunS` (the sizes, `hR`, `hRValid`, `hWeights`, `hIn`, `hOut`, `hPins`, `hp`, `hdom`,
  `hPV`, `hVV`, `hEF`, `hPv`, `hio`, `h0` at every core, `hnI`, the field `K` (`RedFx.kSatS`)).

No premise carries a conclusion. No new probability bound; the constants are the targets' and `εJ_d111`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the admitted run `admRunS`, every public premise of the seal holds
(`pubSatAdm`) and the soundness target is below `1` at `0`; failure control: at `q = 2^100` the soundness target is at
least `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSl9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK10
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedFx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl10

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
/-- **THE SUV SEAL, CENSUS SLOT DISCHARGED, WINDOW AND POSITION DELIVERIES PLUGGED IN** (module header):
`ProductionReadyL` at `jDeployedShieldProtocolSUV` with soundness at `εJ_d111` from `RedK10.ks10`. A definition whose
type is the theorem; its binder list is the punch list. -/
noncomputable def sealSUV10 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio csL skL OR hcLaterF hcMF hcScF hcRelF hcLkF
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg)
    (W : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    FinSeal.completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (SolCompClosedJ.jDeployedSV_complete Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins
        (FinSl9.dom47S hdom)),
    RedK10.ks10 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB
      hPV hVV hEF hPv hnI h0 hio csL skL OR hcLaterF hcMF hcScF hcRelF hcLkF,
    AstBindS.jDeployedSUV_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB,
    FinSeal.zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).1,
    FinSeal.semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- **THE D63 TOP LEVEL AT SUV, CENSUS SLOT DISCHARGED, WINDOW AND POSITION DELIVERIES PLUGGED IN** (the
statement of `sealSUV10`). -/
theorem jDeployedSUV_productionReadyL10 : type_of% @sealSUV10 := @sealSUV10

/-! ## Every public premise at one run -/

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom jDeployedConfigS_embFold)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ (admRunS admRunS_valid admRunS_shieldU1 admRunS_inValid admRunS_outValid
  admRunS_weightsValid admRunS_V)

/-- **EVERY PUBLIC PREMISE OF `sealSUV10` HOLDS TOGETHER AT ONE RUN**: `Lq = 2^20`, `R := admRunS`,
`cfg := jDeployedConfigS admRunS`; the sizes, `hR`, `hRValid`, `hWeights`, `hIn`, `hOut`, `hPins`, `hp`, `hdom`,
`hPV`, `hVV`, `hEF`, `hPv`, `hio`, `h0` (at every core), `hnI`, the field (`RedFx.kSatS`). -/
theorem pubSatAdm :
    (2 ^ 20 ≤ 2 ^ 20 ∧ (2 ^ 20 : ℕ) < 2 ^ 64 ∧ 64 ≤ 2 ^ 20)
      ∧ ShieldU1Run admRunS ∧ admRunS.Valid ∧ (∀ b ∈ admRunS.blks, b.pub.Valid) ∧ admRunS.inp.Valid
      ∧ admRunS.out.Valid
      ∧ SampleSJ.JConfigPinsS admRunS (jDeployedConfigS admRunS)
      ∧ JHdrPinS (jDeployedConfigS admRunS).hw
      ∧ (jDeployedConfigS admRunS).domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes
      ∧ ((jDeployedConfigS admRunS).P₀.statement.inp.Valid
        ∧ (jDeployedConfigS admRunS).P₀.statement.inp.V = 131072
        ∧ (jDeployedConfigS admRunS).P₀.embeddingFold = embFoldL (jDeployedConfigS admRunS).P₀.statement.inp
        ∧ (jDeployedConfigS admRunS).P₀.statement.out.Valid)
      ∧ (32 ≤ (jDeployedConfigS admRunS).P₀.ioIn ∧ 32 ≤ (jDeployedConfigS admRunS).P₀.ioOut)
      ∧ (∀ c : ZK60.Exec.Block.Core, ∃ o0 : JOut, o0.2 = c ∧ o0.1.1 = [])
      ∧ (∃ nI : ℕ, nI ≤ 32)
      ∧ (∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra GF K) (U : K),
          U ^ 2 = algebraMap GF K 7 ∧ Function.Bijective (ZK60.Hiding.fp2 (F := GF) U) ∧ Fintype.card K = gP ^ 2) :=
  ⟨⟨le_rfl, by norm_num, by norm_num⟩, admRunS_shieldU1, admRunS_valid, admRunS_weightsValid, admRunS_inValid,
    admRunS_outValid, CompleteSVJ.jConfigPinsS_adm, (SWSdP.hpS_deployed admRunS (2 ^ 20) le_rfl).1,
    (jDeployedConfigS_dom (R := admRunS)).1,
    ⟨admRunS_inValid, admRunS_V, jDeployedConfigS_embFold (R := admRunS), admRunS_outValid⟩,
    SBIc.ioSatS admRunS, fun c => ⟨(([], none), c), rfl, rfl⟩, ⟨0, by norm_num⟩, RedFx.kSatS⟩

/-! ## Non-vacuity -/

/-- Premises: the admitted run and the failure control (the soundness target is at least `1` at `2^100`). Honest: every
public premise of the seal at the actual deployed configuration (`pubSatAdm`'s conjunction), and the soundness target
below `1` at `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS ∧ 1 ≤ εJ_d111 (2 ^ 100)
  honestAccepts R := ShieldU1Run R ∧ R.Valid ∧ (∀ b ∈ R.blks, b.pub.Valid) ∧ R.inp.Valid ∧ R.out.Valid
    ∧ SampleSJ.JConfigPinsS R (jDeployedConfigS R) ∧ JHdrPinS (jDeployedConfigS R).hw
    ∧ (jDeployedConfigS R).domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes
    ∧ (32 ≤ (jDeployedConfigS R).P₀.ioIn ∧ 32 ≤ (jDeployedConfigS R).P₀.ioOut) ∧ εJ_d111 0 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, ⟨rfl, FinD111.one_le_εJ_d111_of_ge le_rfl⟩, pubSatAdm.2.1, pubSatAdm.2.2.1, pubSatAdm.2.2.2.1,
    pubSatAdm.2.2.2.2.1, pubSatAdm.2.2.2.2.2.1, pubSatAdm.2.2.2.2.2.2.1, pubSatAdm.2.2.2.2.2.2.2.1,
    pubSatAdm.2.2.2.2.2.2.2.2.1, pubSatAdm.2.2.2.2.2.2.2.2.2.2.1, FinD111.εJ_d111_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinSl10
