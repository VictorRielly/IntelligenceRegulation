/-
Order b1 (d) of the J8 lane record (FINDING 12 ruling (a)): **the honest-acceptance input `hAcc` of
`RefusalFrameRJ.release_refusal_coverRC`, at S's actual objects.**

At S (`SampleSJ`: the instance `dInstS`, the public run data `cfg.runDataAt (liftH G) (dStmtS ..)`, the sample
`dSampleS`, the start transcript `dT0R`, rule `lrV2`), every completed run of the corrected producer from S's start
is accepted by the leaf-rule receipt verifier `verifyReceiptR lrV2` at `shieldPublicR lrV2`:

* **`hAcc_S`**: for every readiness family `L` (the corrected drive does not read it) and every start `st0` of
  `startOfRC lrV2` at S, the `hAcc` premise holds; its only premise is the configuration pins `JConfigPinsS R cfg`
  (DATA facts from `InstalledPremises.fromAdmissible_tables`, the entry / layout / statement checks from the pins,
  through `SampleSJ.installedSampleOk_SS`), plus the run-shape facts of the protocol's own parameters;
* **`start_hAcc_S`**: S's start exists (`CensusReadyRJ.startOfRC_total` from the sampler fact
  `SampleSJ.dSampleS_jointCoins`, no premise) and meets `hAcc`;
* **`jConfigPinsS_jDeployed`**: the pins are SATISFIABLE: they hold at the concrete deployed configuration
  `DeployedV2Inst.jDeployedConfigS R` for every run statement with the installed vocabulary `R.inp.V = 131072`
  (e.g. `DeployedV2Inst.jZeroRun`).

Premise classification: `JConfigPinsS R cfg` is public configuration (CFG-1); `hR`, `hWeights`, `hIn`, `hOut`, `hv`
are the protocol's run-shape and admissibility parameters (the same as `jDeployedShieldProtocolS` takes). No premise
on the producer's output; no opening is checked through `checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the concrete deployed configuration at `jZeroRun` meets the pins;
failure control: its run data refuse a tampered block digest (`fx_tampered_blockDigest_rejected`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunTraceRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyRJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.HAccSJ

open ZK60 ZK60.Exec ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (LocalReadyR driveR verifyReceiptR shieldPublicR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jZeroRun jDeployedConfigS_entryFlags
  jDeployedConfigS_rowPins jDeployedConfigS_runDataPins fx_tampered_blockDigest_rejected)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (startOfRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. `hAcc` at S's objects -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`hAcc` at S**: every completed run of the corrected `lrV2` producer from a start of S is accepted by the
`lrV2` receipt verifier at S's public instance. -/
theorem hAcc_S (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) {Θ' : Type}
    (L : ∀ c, LocalReadyR lrV2 Θ' (shieldPlanRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)) c)
    (st0 : WireRun.RunState ProverTower.Committed)
    (hst0 : startOfRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) = some st0) :
    ∀ frames, (driveR lrV2 (shieldPlanRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)) L
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st0).publicView = .ok frames →
      verifyReceiptR lrV2 (dInstS Lq hL20 R cfg tok v G cs).H
        (shieldPublicR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs))) frames = some () := by
  obtain ⟨-, hA, hH, hT, hOA, hOH, hE, hStart, -, hInL, hOutL, hStmt, hLay⟩ :=
    installedSampleOk_SS Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs
  exact EmittedRunTraceRJ.emittedRun_acceptR lrV2 _ _ L _ _ st0 hA hH hT hOA hOH hE hStart ⟨hInL, hOutL⟩ hStmt
    hLay hst0

/-- **S's start exists and meets `hAcc`** (the start from the sampler fact `JointCoinsOk`, no premise). -/
theorem start_hAcc_S (hPins : JConfigPinsS R cfg) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) {Θ' : Type}
    (L : ∀ c, LocalReadyR lrV2 Θ' (shieldPlanRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)) c) :
    ∃ st0, startOfRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) = some st0 ∧
      ∀ frames, (driveR lrV2 (shieldPlanRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)) L
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st0).publicView = .ok frames →
        verifyReceiptR lrV2 (dInstS Lq hL20 R cfg tok v G cs).H
          (shieldPublicR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
            (cfg.runDataAt (liftH G) (dStmtS Lq hL20 R cfg tok v G cs))) frames = some () := by
  obtain ⟨st0, hst0, -⟩ := CensusReadyRJ.startOfRC_total lrV2 (dInstS Lq hL20 R cfg tok v G cs)
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
    (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs))
    (dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
  exact ⟨st0, hst0, hAcc_S Lq hL20 R hR hWeights hIn hOut cfg dBase hPins tok v hv G cs L st0 hst0⟩

end S

/-! ## 2. The pins are satisfiable -/

/-- **The configuration pins hold at the concrete deployed configuration** for every run statement with the
installed vocabulary. -/
theorem jConfigPinsS_jDeployed (R : ClassifyRunPublicP shieldS0) (hV : R.inp.V = 131072) :
    JConfigPinsS R (jDeployedConfigS R) := by
  obtain ⟨hKey, hInL, hOutL, hLoad, hLay⟩ := jDeployedConfigS_runDataPins R
  obtain ⟨hInRow, hIoIn, hIoOut, hOutRow, -⟩ := jDeployedConfigS_rowPins R
  exact ⟨jDeployedConfigS_entryFlags R, hKey, hInL, hOutL, hLoad, hLay, hV, ⟨hInRow, hIoIn⟩, ⟨hIoOut, hIoIn⟩,
    ⟨hIoOut, hOutRow⟩, rfl⟩

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a deployed configuration at `jZeroRun`; premise: it is the concrete
`jDeployedConfigS jZeroRun`; conclusion: it meets the pins `hAcc_S` takes, and (failure control) its run data refuse a
tampered block digest. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JDeployedConfigS Unit Dig Unit jZeroRun
  premises cfg := cfg = jDeployedConfigS jZeroRun
  honestAccepts cfg := JConfigPinsS jZeroRun cfg ∧ cfg.R₀.stageOk 0 zeroDig = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨jDeployedConfigS jZeroRun, rfl, jConfigPinsS_jDeployed jZeroRun rfl, fx_tampered_blockDigest_rejected⟩

end ZK60.Lib.SegmentRun.JHonest.HAccSJ
