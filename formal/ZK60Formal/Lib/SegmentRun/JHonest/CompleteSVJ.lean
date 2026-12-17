/-
Item 5 (assembly), part 3 of the J8 lane record (FINDING 12 ruling (a); the final completeness statement at SV):
**completeness of the verdict-checked v2 protocol `DeployedV2V.jDeployedShieldProtocolSV`**.

* `jDeployedSV_complete_of_nonrefusalJ`: `Complete` at SV from the v2 prover's non-refusal probability, through the
  SV honest acceptance `DeployedV2V.jDeployedSV_prove_ok_verifies` (which reads (iii), `jDeployedSV_verify_eq_of_le`,
  on the honest verdict `≤ 1`) and `jDeployedSV_prove` (the SV prover is the S prover);
* **`jDeployedSV_completeJ`**: `Complete (classifyModelP R) (jDeployedShieldProtocolSV ..) εcTarget` (refusal
  `≤ 2^-40`). Premises, classified:
  - PUBLIC: `hRValid : R.Valid`, the run shape `hR`, `hWeights`, `hIn`, `hOut` (section variables), the configuration
    pins `JConfigPinsS R cfg` (CFG-1);
  - PRIVACY LANE: `JDeployedSqueezeFreshSR` at every admissible input with the empty collision predicate (the
    `JDeployedSqueezeFreshSC` text over the v2 site contexts `SealedFreshRJ.deployedCtxSR`).
  No sample premise remains: every honest-sample fact is proved at S (`SealedCoverRJ.sealedPremisesRC_S`,
  `SampleSJ.installedSampleOk_SS`), the tower input is discharged (`TowerOkR.towerOkJK_holdsR`).
* **`jConfigPinsS_adm`**: the public premises are SATISFIED at a concrete instance: the privacy lane's configuration
  `DeployedV2Inst.jDeployedConfigS` at `AdmTokSJ.admRunS` (`admRunS_valid`, `admRunS_shieldU1`, ...), which admits the
  token `admTokS` (`admTokS_admissible`). The privacy-lane premise's satisfiability is the privacy lane's (see the lane
  record).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `admRunS` with `jDeployedConfigS admRunS` every public premise of
`jDeployedSV_completeJ` holds and the admissible set is nonempty (`admTokS`, verdict `0`); failure control: the
out-of-vocabulary token is not admissible.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshRJ
import ZK60Formal.Lib.SegmentRun.JHonest.AdmTokSJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2V
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.SegmentRun.JPrivacy.JProductionReadyBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2048

namespace ZK60.Lib.SegmentRun.JHonest.CompleteSVJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Circuit ZK60.Sound
open ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge (prHC_mono)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private prHC_compl_le' from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal

section Main

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- **`Complete` at SV from the v2 prover's non-refusal** (twin of
`WireVerifyHEndpointBridge.jDeployed_complete_of_nonrefusal`). -/
theorem jDeployedSV_complete_of_nonrefusalJ (hRValid : R.Valid) (εc : ℝ≥0∞)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εc ≤ prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
          G () x cs).2.isOk = true)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εc := by
  intro W x hadm
  cases W
  obtain ⟨v, hv⟩ := hadm
  refine (hNonRef x ⟨v, hv⟩).trans (prHC_mono fun G cs hok => ?_)
  let P := jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  let stmt := DeployedV2Complete.stmtS Lq hL20 R cfg rJ tJ rB tB G x cs v
  have hfst : (P.prove G () x cs).1 = some stmt := by
    have h := proveS_fst Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)
      x v hv G cs
    rw [jDeployedSV_prove]
    exact h
  cases hrc : (P.prove G () x cs).2 with
  | error e =>
    change (P.prove G () x cs).2.isOk = true at hok
    rw [hrc] at hok
    cases hok
  | ok fs =>
    have hpair : P.prove G () x cs = (some stmt, .ok fs) := Prod.ext hfst hrc
    obtain ⟨hver, hypub, _, hoIn, hoOut⟩ :=
      jDeployedSV_prove_ok_verifies Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid
        G x cs v hv fs hpair
    dsimp only
    rw [hpair]
    exact ⟨hver, hypub, hoIn, hoOut⟩

/-- **Completeness of the verdict-checked v2 protocol** (`Complete ... εcTarget`, refusal `≤ 2^-40`). Premises:
PUBLIC (`hRValid`, the run shape, `JConfigPinsS`) and the PRIVACY-LANE squeeze freshness on the v2 site contexts. -/
theorem jDeployedSV_completeJ (hRValid : R.Valid) (hPins : JConfigPinsS R cfg)
    (hFresh : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
        (fun _ _ _ _ _ => False)) :
    Complete (classifyModelP R)
      (jDeployedShieldProtocolSV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εcTarget := by
  refine jDeployedSV_complete_of_nonrefusalJ Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid εcTarget ?_
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := jDeployedS_nonrefusal_le_epsCTargetR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins
    tok v hv (hFresh tok v hv)
  rw [jDeployedSV_prove]
  have hCompl := prHC_compl_le' (fun G cs =>
    ((jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

/-- **How the privacy-lane premise is discharged** (twin of `InstalledCover28FreshSeal.squeezeFresh_of_oc`): if each
v2 site's context is computed by an oracle computation that never asks its own point, the premise holds with the
empty collision predicate. -/
theorem squeezeFreshSR_of_oc (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (A : (c : JRunInterface.Cursor) → (kind : Fin 7) → Fin (InstalledCover28.cursorSiteCounts c kind) →
      JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (QB Lq × Finset Dig)))
    (hrun : ∀ c kind idx cs G,
      deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs =
        (A c kind idx cs).run G)
    (hfresh : ∀ c kind idx cs G q B, (A c kind idx cs).run G = some (q, B) → q ∉ OC.queries G (A c kind idx cs)) :
    JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False) := by
  refine ⟨fun c kind idx cs => ?_⟩
  have h := reprogInvariant_of_oc (A c kind idx cs) (hfresh c kind idx cs)
  intro G q B d hn hc
  dsimp only at hc ⊢
  rw [hrun] at hc ⊢
  exact h G q B d hn hc

end Main

/-! ## The public premises at a concrete instance -/

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_entryFlags
  jDeployedConfigS_rowPins jDeployedConfigS_runDataPins jDeployedConfigS_embFold)
open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ

/-- **The configuration pins hold at the privacy lane's v2 configuration** for the admissible run statement. -/
theorem jConfigPinsS_adm : JConfigPinsS admRunS (jDeployedConfigS admRunS) where
  entryFlags := jDeployedConfigS_entryFlags admRunS
  keySome := (jDeployedConfigS_runDataPins admRunS).1
  inLayout := (jDeployedConfigS_runDataPins admRunS).2.1
  outLayout := (jDeployedConfigS_runDataPins admRunS).2.2.1
  load := (jDeployedConfigS_runDataPins admRunS).2.2.2.1
  layout := (jDeployedConfigS_runDataPins admRunS).2.2.2.2
  hV := admRunS_V
  hInRow := ⟨(jDeployedConfigS_rowPins admRunS).1, (jDeployedConfigS_rowPins admRunS).2.1⟩
  hIoOut := ⟨(jDeployedConfigS_rowPins admRunS).2.2.1, (jDeployedConfigS_rowPins admRunS).2.1⟩
  hOutRow := ⟨(jDeployedConfigS_rowPins admRunS).2.2.1, (jDeployedConfigS_rowPins admRunS).2.2.2.1⟩
  hEmbFold := jDeployedConfigS_embFold admRunS

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a run statement; premise: it is `admRunS`; conclusion: every public premise of
`jDeployedSV_completeJ` holds there at the privacy lane's configuration (validity, run shape, block / stage validity,
`JConfigPinsS`), its admissible set is nonempty (`admTokS`, verdict `0`), and (failure control) the out-of-vocabulary
token is not admissible. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ClassifyRunPublicP shieldS0
  premises R := R = admRunS
  honestAccepts R := R.Valid ∧ ShieldU1Run R ∧ R.inp.V = 131072 ∧
    JConfigPinsS R (jDeployedConfigS R) ∧ (classifyModelP R).admissible admTokS ∧
    classifySpecP R oobTokS = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨admRunS, rfl, admRunS_valid, admRunS_shieldU1, admRunS_V, jConfigPinsS_adm, ⟨0, admTokS_admissible⟩,
    oobTokS_refused⟩

end ZK60.Lib.SegmentRun.JHonest.CompleteSVJ
