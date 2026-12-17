/-
Profile J v2 (D109), the reduction lane: **the D63 top level at SUV, drafted** (ruling on FINDING red-sc1, item 3):
`ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocolSUV …) (jPublishedLeak R geom)
εcTarget εJ_d111 εsTarget εzkTarget`, on the template of `JDeployedSeal.jDeployed_productionReadyL_sealed`.

* **Transfers to SUV** (SUV is SV with the radius-768 input opening; its prover, statement, receipt, leakage and output
  opening are S's):
  - **`completeSUV_of_SV`**: `Complete` at SV gives `Complete` at SUV (every full opening is a radius-768 opening,
    `DeployedV2V.jDeployedSUV_opensIn_of`);
  - **`zkSUV_of_S`**, **`semSUV_of_S`**: `ZeroKnowledgeL` / `SemanticHidingL` read only the prover (and the
    statement and receipt types), so they pass from S to SUV (`DeployedV2V.jDeployedSUV_prove`).
* **`sealSUV8`** / **`jDeployedSUV_productionReadyL`**: the record with
  - `circuit`: `shieldU1_circuitIff` (discharged);
  - `complete`: `completeSUV_of_SV` of the completeness lane's `CompleteSVJ.jDeployedSV_completeJ` (premises: public
    `hRValid`, `hPins`; the privacy lane's squeeze freshness `hFresh`);
  - `sound`: `RedD8.ks8` (the lanes' items for every adversary, `εJ_d111`);
  - `binding`: the named parameter `hbind : Binding … SUV εsTarget` (v1's `jDeployed_binding` does NOT transfer:
    `Binding` reads `opensIn`, and SUV's is the radius-768 opening over the salted leaf, not v1's full unsalted plane
    opening; the output clause is unchanged, `HidOut = Unit`);
  - `zk`, `semantic`: from the privacy lane's v2 premise `W : DeployedV2Witness.JDeployedDagFSSaltWitnessS …`
    (`jDeployedS_zkL_and_sem_d63`, transferred).
  A definition whose type is the theorem; its binder list is the punch list.

No premise carries a conclusion except the named seal parameter `hbind` (the coordinator's ruling, item 3: binding at
SUV is a named parameter). No probability bound; the constants are the targets' and `εJ_d111`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the four targets are below `1` at `q = 0` and the soundness target is
the D111 one (`εJ_d111 0 < 1`, its gap to `εsTarget`); failure control: at `q = 2^100` the soundness target is at
least `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedD8
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Witness
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSeal
import ZK60Formal.Lib.SegmentRun.JHonest.CompleteSVJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinSeal

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSV jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (jPublishedLeak)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111 (εJ_d111)

/-! ## 1. Transfers to SUV -/

section Transfer

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain) (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **`Complete` at SV gives `Complete` at SUV**: the same prover, verifier, public output and output opening; a full
input opening is a radius-768 one. -/
theorem completeSUV_of_SV {εc : ℝ≥0∞}
    (h : Complete (classifyModelP R) (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      εc) :
    Complete (classifyModelP R) (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εc := by
  intro W x hx
  refine le_trans (h W x hx) ?_
  unfold prHC
  refine MeasureTheory.measure_mono ?_
  rintro ⟨H, c⟩ ⟨h1, h2, ⟨r, h3⟩, h4⟩
  exact ⟨h1, h2, ⟨r, ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V.jDeployedSUV_opensIn_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB H _ x r
    h3⟩, h4⟩

/-- **`ZeroKnowledgeL` passes from S to SUV** (it reads only the prover). -/
theorem zkSUV_of_S {L : Type} (Λ : (classifyModelP R).Input → L) {εzk : ℕ → ℕ → ℝ≥0∞}
    (h : ZeroKnowledgeL (classifyModelP R)
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Λ εzk) :
    ZeroKnowledgeL (classifyModelP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Λ εzk := by
  obtain ⟨Sim, hS⟩ := h
  refine ⟨SimulatorL.mk (State := Sim.State) (SCoins := Sim.SCoins) (fin := Sim.fin) (ne := Sim.ne) (inh := Sim.inh)
    Sim.init Sim.step, fun W q R' Dist hq hR' hD => ?_⟩
  have e : realProb (classifyModelP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) W (q + R') Dist
      = realProb (classifyModelP R)
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) W (q + R') Dist := by
    unfold realProb
    rw [ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V.jDeployedSUV_prove]
    rfl
  rw [e]
  exact hS W q R' Dist hq hR' hD

/-- **`SemanticHidingL` passes from S to SUV** (it reads only the prover). -/
theorem semSUV_of_S {L : Type} (Λ : (classifyModelP R).Input → L) {ε : ℕ → ℝ≥0∞}
    (h : SemanticHidingL (classifyModelP R)
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Λ ε) :
    SemanticHidingL (classifyModelP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) Λ ε := by
  intro W μ β g q A hq hA
  have h' := h W μ β g q A hq hA
  rw [ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V.jDeployedSUV_prove]
  exact h'

end Transfer

/-! ## 2. The seal at SUV -/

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
/-- **THE SUV SEAL, DRAFTED**: `ProductionReadyL` at `jDeployedShieldProtocolSUV` with soundness at `εJ_d111`. A
definition whose type is the theorem; its binder list is the punch list (the lanes' soundness items for every
adversary, the completeness lane's public pins and the privacy lane's squeeze freshness, the binding parameter, the
privacy lane's v2 zero-knowledge premise). -/
noncomputable def sealSUV8 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio gT O hcR hcT hcA hcP hS hSi hB hBi hBT hBlkS co hcLaterF hcMF hcScF
    hcRelF hcLkF (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg) hFresh
    (hbind : Binding (classifyModelP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget)
    (W : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut
      cfg dBase rJ tJ rB tB) =>
  (⟨shieldU1_circuitIff R hR hIn hOut hWeights,
    completeSUV_of_SV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (CompleteSVJ.jDeployedSV_completeJ Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid hPins hFresh),
    RedD8.ks8 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR hdom hWeights hIn hOut dBase rJ tJ rB tB hd0
      hPV hVV hEF hPv hnI h0 hio gT O hcR hcT hcA hcP hS hSi hB hBi hBT hBlkS co hcLaterF hcMF hcScF hcRelF hcLkF,
    hbind,
    zkSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).1,
    semSUV_of_S Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (jPublishedLeak R geom)
      (ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness.jDeployedS_zkL_and_sem_d63 geom W).2⟩ :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)

end Seal

/-- **THE D63 TOP LEVEL AT SUV (DRAFT)** (the statement of `sealSUV8`). -/
theorem jDeployedSUV_productionReadyL : type_of% @sealSUV8 := @sealSUV8

/-! ## Non-vacuity -/

/-- Premises: `q = 0` and the failure control (the soundness target is at least `1` at `2^100`). Honest: the four
targets are below `1` at `0`, the soundness target is D111's and it is above `εsTarget 0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0 ∧ 1 ≤ εJ_d111 (2 ^ 100)
  honestAccepts q := εcTarget < 1 ∧ εJ_d111 q < 1 ∧ εsTarget q < 1 ∧ εzkTarget q 1 < 1
    ∧ ¬ (εJ_d111 q ≤ εsTarget q)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), ⟨rfl, FinD111.one_le_εJ_d111_of_ge le_rfl⟩, ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal.jDeployed_targets_lt_one.1,
    FinD111.εJ_d111_lt_one, ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal.jDeployed_targets_lt_one.2.2.1, ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal.jDeployed_targets_lt_one.2.2.2,
    FinD111.d111_vs_target_gap.1⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinSeal
