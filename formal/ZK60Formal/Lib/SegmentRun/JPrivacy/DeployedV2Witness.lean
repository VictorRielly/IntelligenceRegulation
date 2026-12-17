/-
The zero-knowledge premise and conclusion at the deployed Profile J v2 protocol.

`JDeployedDagFSSaltWitnessS` is `JDeployedSaltDagWitness.JDeployedDagFSSaltWitness` (salt-aware, challenge-indexed,
relaxed chain freshness) with the protocol replaced by `DeployedV2.jDeployedShieldProtocolS`. Its upgrade to
`SaltAwareHiding.JVerdictNativeFSSaltWitness` and the D63 conclusion `jDeployedS_zkL_and_sem_d63` are the v1
proofs verbatim: the counting fields read only `FM`, `dagSpec` and the coin types, which v2 leaves unchanged; the
leakage is the same `jPublishedLeak R geom`.

`σ` (a coin re-parametrization) lets the decomposition read the coins through any bijection: the deployed run installs
the first rung's source pads by their base coordinate (`jInstallSourcePads`, the Rust pads are base-field words), so
the deployed receipt is a function of the Level-1 view (whose first-rung columns carry the full `shdP_K` pads) only
after shearing the tail coins by the folded imaginary part of those pads; any bijection keeps the coin law uniform
(`hπ`), so the conclusion is unchanged. The privacy lane record (section 9) has the construction plan.

The premise is not constructed here: `pOC`/`hrun`/`hbd`, `FM`/`hP`, `D1`, `D2`, `build`/`hdecomp_some` and `dagSpec`
remain (the privacy lane record, section 7).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Data JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.RelaxedChainSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity

open Classical in
/-- **The zero-knowledge premise at J v2**: `JDeployedDagFSSaltWitness` with the protocol
`jDeployedShieldProtocolS`. -/
structure JDeployedDagFSSaltWitnessS {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
  ord : JScheduleOrder
  pOC : Unit → (shieldS0.Tok → ℕ) → JFullSaltedCoins rJ tJ rB tB →
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)
  hrun : ∀ W H x c, (pOC W x c).run H =
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  FM : Unit → FSModel (QB Lq) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB)
    (Option (ClsStmt Hdr) × Except Unit JFrames)
  hk : ∀ W, (FM W).k = jZKShape.pts
  hP : ∀ W H x c,
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c =
      (FM W).prove H x c
  hnone_out : ∀ W v x, classifySpecP R x = none → ∀ c, (FM W).out x c v = (none, Except.error ())
  rJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointFirstRung
  tJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointTailChain
  rBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkFirstRung
  tBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkTailChain
  hJc : ∀ W v, (ChainAt.cons rJ tJ).Coins = (ChainAt.cons (rJv W v) (tJv W v)).Coins
  hBc : ∀ W v k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rBv W v k) (tBv W v k)).Coins
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  D1 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1Data (AdmissibleFor R verdict) jInstalledEpSpec ks (rJv W v) (tJv W v) (rBv W v) (tBv W v)
  D2 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (rJv W v) (tJv W v) (rBv W v) (tBv W v))
      (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s)
  /-- the coin re-parametrization the decomposition reads (`Equiv.refl` when the views read the coins as drawn; a
  shear of the tail coins when the first rung's source pads enter the run through their base coordinate) -/
  σ : (W : Unit) → (Fin (FM W).k → Dig) → JFullSaltedCoins rJ tJ rB tB ≃ JFullSaltedCoins rJ tJ rB tB
  build : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s))) × JTowerSaltCoins →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) (σ W v cs).1.1),
          fun s => (D2 W v verdict s).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) (σ W v cs).1.1)
            ((σ W v cs).1.2 s)),
         (σ W v cs).2)
  dagSpec : ∀ W x H, J194DagModelSpecR (FM W) (hk W) ord x H

section Upgrade

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0}
  {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid}
  {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Upgrade to the salt-aware verdict witness at v2** (the v1 upgrade's fields). -/
noncomputable def JDeployedDagFSSaltWitnessS.toVerdictSaltWitness
    (W : JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JVerdictNativeFSSaltWitness R
      (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) JTowerSaltCoins where
  hserved a b hab := congrArg (fun t => t.2.2.2) hab
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hP := W.hP
  E := jInstalledEpSpec
  L2 := shdP_L2Spec
  rJ := W.rJv
  restJ := W.tJv
  rB := W.rBv
  restB := W.tBv
  ks := W.ks
  qs := W.qs
  hc := W.hc
  π w v := (W.σ w v).trans (jSaltCoinsEquiv (W.hJc w v) (W.hBc w v))
  hπ w v := ZK60.Hiding.map_uniform_equiv ((W.σ w v).trans (jSaltCoinsEquiv (W.hJc w v) (W.hBc w v)))
  D1 := W.D1
  D2 := W.D2
  build := W.build
  hdecomp_some := W.hdecomp_some
  hnone w v x x' hx hx' c := by
    rw [W.hnone_out w v x hx c, W.hnone_out w v x' hx' c]
  K w := jProgBudgetK rJ tJ rB tB (W.FM w).k
  Kc w := jCollBudgetKc rJ tJ rB tB (W.FM w).k
  KU _ := jHidBudgetKU rJ tJ rB tB
  hK w x H z := jPointCountSpec_hK ((W.dagSpec w x H).toCausalFSSpecR.toPointCountSpec) z
  hKc w x H := jPointCountSpec_hKc ((W.dagSpec w x H).toCausalFSSpecR.toPointCountSpec)
  hU w q₂ x H v Z' hZ := jPointCountSpec_hU ((W.dagSpec w x H).toCausalFSSpecR.toPointCountSpec) q₂ v Z' hZ
  hrK w := jPointCountSpec_hrK rJ tJ rB tB (W.FM w).k
  hrKc w := jPointCountSpec_hrKc rJ tJ rB tB (W.FM w).k
  hrKU _ := jPointCountSpec_hrKU rJ tJ rB tB

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for the J v2 protocol**, leakage
`jPublishedLeak R geom`, from the v2 premise. -/
theorem jDeployedS_zkL_and_sem_d63 (geom : JChunkGeom)
    (W : JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  jVerdictNativeFSSalt_zkL_and_sem_d63 R geom
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (jDeployedS_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    W.toVerdictSaltWitness

end Upgrade

/-- **The interleaved-order v2 premise**: the v2 witness at `ord := jStageInterleavedOrder`. -/
structure JDeployedInterleavedDagSaltDataS {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
  W : JDeployedDagFSSaltWitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  hord : W.ord = jStageInterleavedOrder

/-! ## Non-vacuity -/

/-- The v2 protocol's leakage is the identity reading of `classifyLeakP` on a fixture input (the conclusion's
`LeaksAtMost` premise is discharged with no hypothesis). The fixture reuses the salt-dag module's fixed-challenge
fixture: a view at one fixed position does not determine an opening at another. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 2 → Bool
  premises x := toyOpenAt x (fun _ => false) 0 = toyOpenAt x (fun i => decide (i = 1)) 0
  honestAccepts x :=
    ¬ ∃ build : Bool → Bool, ∀ c : Fin 2 → Bool, toyOpenAt x c 1 = build (toyOpenAt x c 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨toyAllTrue, rfl, toyFixedChallenge_noFactor _⟩

end ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Witness
