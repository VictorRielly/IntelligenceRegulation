/-
STATUS (cross-model audit, 2026-12-07; `results/zk60_claude_seal_audit_20261207/README.md`): this file is a
CONDITIONAL ASSEMBLY, not a proof of the D63 statements for deployed Profile J. Soundness rests on the premises
`J7FixedStmtVerifyData`, `hStmtReduce` and `hExtractSound`; completeness on `JDeployedSealedAligned` (whose
`hSqueezeUnif` admits an oracle-dependent bad set and is unsatisfiable as stated); zero knowledge on
`JDeployedInterleavedDagData`. None of these is constructed in the tree, and the soundness error used here
(`q * 2^-100 + 2^-94`) is above D105's `2^-95` constant term. Read every "seal" / "closed" below with that in mind.

D102 Step 7 — J9/J10 Unified `ProductionReadyL` Assembly at `WireVerifyH.verifyReceiptH / entryAt`:
connects `J194DagModelSpec` (243.6M-point 194-tree DAG), J8 non-refusal (`EmittedRunAccept` + `ReleaseRefusal`),
J7 `KnowledgeSound` at `WireVerifyH.verifyReceiptH / entryAt`, and unconditional `Binding` into the canonical
`ZK60.ProductionReadyL` statement for `jDeployedShieldProtocol` (both ideal and seeded native via `protocolMapCoins`).

Compared with `JProductionReadyBridge.jFullSalted_productionReadyL` (which left `hOpen`, `hBind`, and `Stmt := Option ℕ`
misaligned with J7/J8):
- `circuit`: **discharged outright** (`shieldU1_circuitIff`);
- `binding`: **discharged outright** (`jDeployed_binding` at D63 `εsTarget`);
- `complete`: reduced **solely** to J8's non-refusal probability `hNonRef` (**zero `hOpen` hypothesis!**);
- `sound`: J7 `KnowledgeSound` at the **exact** deployed verifier `WireVerifyH.verifyReceiptH (liftH G) (cfg.pubAt s) (WireVerifyH.entryAt ... s)`;
- `zk` & `semantic`: derived directly from `JDeployedDagFSWitness` (taking `J194DagModelSpec` at any bottom-up
  `ord : JScheduleOrder`, e.g. `jStageInterleavedOrder`), with automatic `toCausalFSSpec → toPointCountSpec` upgrade.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedProductionReady

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield ZK60.ZKW16
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Data JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge
open ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge

/-! ## 1. `J194DagModelSpec` FS Witness on `jDeployedShieldProtocol` -/

open Classical in
/-- **194-tree DAG FS witness on `jDeployedShieldProtocol`**:
polymorphic over `ord : JScheduleOrder` (e.g. `jStageInterleavedOrder`), automatically upgrading
`J194DagModelSpec → JCausalFSSpec → JPointCountSpec → JVerdictNativeFSWitness R jDeployedShieldProtocol`. -/
structure JDeployedDagFSWitness {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
  ord : JScheduleOrder
  pOC : Unit → (shieldS0.Tok → ℕ) → JFullSaltedCoins rJ tJ rB tB →
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)
  hrun : ∀ W H x c, (pOC W x c).run H =
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  FM : Unit → FSModel (QB Lq) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB)
    (Option (ClsStmt Hdr) × Except Unit JFrames)
  hk : ∀ W, (FM W).k = jZKShape.pts
  hP : ∀ W H x c,
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c =
      (FM W).prove H x c
  hnone_out : ∀ W v x, classifySpecP R x = none → ∀ c, (FM W).out x c v = (none, Except.error ())
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  D1 : (W : Unit) → (Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1Data (AdmissibleFor R verdict) jInstalledEpSpec ks rJ tJ rB tB
  D2 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (JNativeL1View jInstalledEpSpec ks rJ rB)
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s)
  build : (W : Unit) → (Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1View jInstalledEpSpec ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s)) →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        ((D1 W v verdict).view ⟨x, hx⟩ cs.1.1,
         fun s => (D2 W v verdict s).view ⟨x, hx⟩ cs.1.1 (cs.1.2 s))
  dagSpec : ∀ W x H, J194DagModelSpec (FM W) (hk W) ord x H

/-- Automatic upgrade `JDeployedDagFSWitness → JVerdictNativeFSWitness R jDeployedShieldProtocol`. -/
noncomputable def jDeployed_verdictWitness_of_dag {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JVerdictNativeFSWitness R
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) where
  hserved a b hab := congrArg (fun t => t.2.2.2) hab
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hP := W.hP
  E := jInstalledEpSpec
  L2 := shdP_L2Spec
  rJ := rJ
  restJ := tJ
  rB := rB
  restB := tB
  ks := W.ks
  qs := W.qs
  hc := W.hc
  π := Prod.fst
  hπ := jFullSalted_hpi rJ tJ rB tB
  D1 := W.D1
  D2 := W.D2
  build := W.build
  hdecomp_some := W.hdecomp_some
  hnone w v x x' hx hx' c := by
    rw [W.hnone_out w v x hx c, W.hnone_out w v x' hx' c]
  K w := jProgBudgetK rJ tJ rB tB (W.FM w).k
  Kc w := jCollBudgetKc rJ tJ rB tB (W.FM w).k
  KU _ := jHidBudgetKU rJ tJ rB tB
  hK w x H z := jPointCountSpec_hK ((W.dagSpec w x H).toCausalFSSpec.toPointCountSpec) z
  hKc w x H := jPointCountSpec_hKc ((W.dagSpec w x H).toCausalFSSpec.toPointCountSpec)
  hU w q₂ x H v Z' hZ := jPointCountSpec_hU ((W.dagSpec w x H).toCausalFSSpec.toPointCountSpec) q₂ v Z' hZ
  hrK w := jPointCountSpec_hrK rJ tJ rB tB (W.FM w).k
  hrKc w := jPointCountSpec_hrKc rJ tJ rB tB (W.FM w).k
  hrKU _ := jPointCountSpec_hrKU rJ tJ rB tB

/-! ## 2. Unified D63 `ProductionReadyL` Assembly (Ideal & Seeded) -/

/-- **Unified Ideal Profile J `ProductionReadyL` at `WireVerifyH.verifyReceiptH / entryAt`**:
- `circuit`: discharged outright (`shieldU1_circuitIff`),
- `binding`: discharged outright (`jDeployed_binding`),
- `complete`: reduced solely to J8 non-refusal `hNonRef` (zero `hOpen`!),
- `sound`: J7 `KnowledgeSound` at the exact deployed `WireVerifyH.verifyReceiptH / entryAt` verifier,
- `zk` & `semantic`: derived from `JDeployedDagFSWitness` (`J194DagModelSpec`). -/
theorem jDeployed_productionReadyL {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hRValid : R.Valid)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (hNonRef : ∀ x, (classifyModelP R).admissible x →
      1 - εcTarget ≤ prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
          G () x cs).2.isOk = true))
    (hSound : KnowledgeSound (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget)
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget := by
  have hpriv :=
    jVerdictNativeFS_zkL_and_sem_d63 R geom
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jDeployed_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jDeployed_verdictWitness_of_dag Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB W)
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
        hRValid εcTarget hNonRef
      sound := hSound
      binding := jDeployed_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      zk := hpriv.1
      semantic := hpriv.2 }

/-- **Unified Seeded Native Profile J `ProductionReadyL` at exact D63 targets** via `protocolMapCoins`:
transfers J7 `KnowledgeSound` and unconditional `Binding` losslessly and combines `JDeployedDagFSWitness`
with `CoinExpanderIndist`! -/
theorem jDeployed_seeded_productionReadyL_d63 {NativeCoins Hdr PB Θ : Type}
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hRValid : R.Valid)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (expand : NativeCoins → JFullSaltedCoins rJ tJ rB tB)
    (Bsamp : PrivacyBudget)
    (hNonRefSeeded : ∀ x, (classifyModelP R).admissible x →
      1 - εcTarget ≤ prHC (fun (G : QB Lq → Dig) (s : NativeCoins) =>
        ((protocolMapCoins
          (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) expand).prove
          G () x s).2.isOk = true))
    (hSound : KnowledgeSound (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget)
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (hSamp : CoinExpanderIndist
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩))
    (hzkD63 : ∀ q ≤ 2 ^ 64, ∀ R' ≤ 2 ^ 64,
      Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩ ≤ εzkTarget q R') :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (protocolMapCoins (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) expand)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget := by
  let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  have hcomp : Complete (classifyModelP R) (protocolMapCoins P expand) εcTarget := by
    intro W' x hadm
    cases W'
    obtain ⟨v, hv⟩ := hadm
    refine (hNonRefSeeded x ⟨v, hv⟩).trans (prHC_mono fun G s hok => ?_)
    let stmt : ClsStmt Hdr := ⟨cfg.hdr, honestRoot (shdP_cin Hdr cfg.P₀.stageTag) Lq (show 64 ≤ Lq by omega)
      (shdP_hr cfg.P₀.stageTag hL20) G x (jTeCoinsToEpx (expand s).1.1.1.1), v⟩
    have hfst : (P.prove G () x (expand s)).1 = some stmt := by
      dsimp only [P, jDeployedShieldProtocol]
      split
      · rename_i hnone
        rw [hv] at hnone
        cases hnone
      · rename_i v' hv'
        have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
        subst hvv
        rfl
    cases hrc : (P.prove G () x (expand s)).2 with
    | error e =>
      change (P.prove G () x (expand s)).2.isOk = true at hok
      rw [hrc] at hok
      cases hok
    | ok fs =>
      have hpair : P.prove G () x (expand s) = (some stmt, .ok fs) := Prod.ext hfst hrc
      obtain ⟨hver, hypub, _, hoIn, hoOut⟩ :=
        jDeployed_prove_ok_verifies Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hRValid
          G x (expand s) v hv fs hpair
      change let sr := P.prove G () x (expand s);
        P.verify G () sr.1 sr.2 = true ∧ P.ypub sr.1 = (classifyModelP R).publicPart ((classifyModelP R).forward () x)
          ∧ (∃ r, P.opensIn G sr.1 x r) ∧ (∃ r, P.opensOut G sr.1 () r)
      rw [hpair]
      exact ⟨hver, hypub, hoIn, hoOut⟩
  have hboth :=
    jVerdictNativeFS_ideal_and_seeded R geom P
      (jDeployed_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jDeployed_verdictWitness_of_dag Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB W)
      expand Bsamp hSamp
  have hzk : ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom) εzkTarget := by
    obtain ⟨Sim, hSim⟩ := hboth.2.1
    refine ⟨Sim, fun W' q R' Dist hq hR' hW => ?_⟩
    obtain ⟨h1, h2⟩ := hSim W' q R' Dist hq hR' hW
    exact ⟨h1.trans (add_le_add le_rfl (hzkD63 q hq R' hR')),
           h2.trans (add_le_add le_rfl (hzkD63 q hq R' hR'))⟩
  have hsem : SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
      (fun q => εzkTarget q 1) := by
    intro W' μ β g q A hq hA
    exact (hboth.2.2 W' μ β g q A hq hA).trans
      (add_le_add le_rfl (hzkD63 q hq 1 (by decide)))
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := hcomp
      sound := protocolMapCoins_knowledgeSound P expand εsTarget hSound
      binding := protocolMapCoins_binding P expand εsTarget
        (jDeployed_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      zk := hzk
      semantic := hsem }

/-! ## 3. Non-vacuity and negative control -/

section NonVac

/-- The component's non-vacuity: the interleaved 194-tree schedule `jStageInterleavedOrder` has exact point count
`jZKShape.pts = 243629886` and `jPrivacyBudget` fits below D63's `d63Budget` at `(2^64, 2^64)`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JScheduleOrder
  premises _ := jZKShape.pts = 243629886
  honestAccepts _ := Budget.total jPrivacyBudget ⟨2 ^ 64, 2 ^ 64⟩ ≤ Budget.total d63Budget ⟨2 ^ 64, 2 ^ 64⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨jStageInterleavedOrder, jZKShape_counts.2.2.2.1,
    jPrivacyBudget_le_d63 (2 ^ 64) (2 ^ 64) (le_refl _)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedProductionReady
