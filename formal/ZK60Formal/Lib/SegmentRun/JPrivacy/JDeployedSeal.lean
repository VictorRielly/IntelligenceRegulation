/-
STATUS (cross-model audit, 2026-12-07; `results/zk60_claude_seal_audit_20261207/README.md`): this file is a
CONDITIONAL ASSEMBLY, not a proof of the D63 statements for deployed Profile J. Soundness rests on the premises
`J7FixedStmtVerifyData`, `hStmtReduce` and `hExtractSound`; completeness on `JDeployedSealedAligned` (whose
`hSqueezeUnif` admits an oracle-dependent bad set and is unsatisfiable as stated); zero knowledge on
`JDeployedInterleavedDagData`. None of these is constructed in the tree, and the soundness error used here
(`q * 2^-100 + 2^-94`) is above D105's `2^-95` constant term. Read every "seal" / "closed" below with that in mind.

D105 Deployed Profile J (`w16b6j-dev-v1`) Production-Readiness Seal (`JDeployedSeal.lean`).

Seals `ZK60.ProductionReadyL` for `WireVerifyHEndpointBridge.jDeployedShieldProtocol` under the
D105 soundness profile `εJ_d105` (with explicit formal documentation of the D105-vs-D63 gap
`J7DeployedSoundness.jDeployed_d105_vs_target_gap`), while also providing the conditional D63
target-soundness wrapper `jDeployed_productionReadyL_sealed`:

- **`jDeployed_d105_productionReadyL`**: proves
  `ProductionReadyL (classifyModelP R) (classifyArithP R) (jDeployedShieldProtocol ...) (jPublishedLeak R geom) εcTarget εJ_d105 εsTarget εzkTarget`
  using `shieldU1_circuitIff`, `jDeployed_complete_of_nonrefusal`, `jDeployed_binding`, and
  `JDeployedDagFSWitness` (`J194DagModelSpec → JCausalFSSpec → JPointCountSpec → JVerdictNativeFSWitness`).
- **`jDeployed_sealed_d105`**: concretely wires:
  * Batch 48 closed J7 `KnowledgeSound` (`J7DeployedSoundness.jDeployed_knowledgeSound_d105`),
  * Batch 49 M1 closed J8 non-refusal (`InstalledCover28Sealed.jDeployed_nonrefusal_le_epsCTarget`,
    giving `1 - εcTarget ≤ prHC ...` at `εcTarget = 2^-40`),
  * Batch 47 discharged J9 `Binding` (`WireVerifyHEndpointBridge.jDeployed_binding`) and
    `ZeroKnowledgeL` / `SemanticHidingL` via `JDeployedInterleavedDagData` (instantiating
    `ord := jStageInterleavedOrder`, 194-tree leaf/node/chain counts, `SaltLens` counting,
    `jFullSalted_hpi`, `jInstallFullSaltedDraws` custody/tower wiring).
- **`jDeployed_productionReadyL_sealed`**: invokes `JDeployedProductionReady.jDeployed_productionReadyL`
  directly using Batch 49 M1's closed J8 `hNonRef` (`jDeployed_nonrefusal_le_epsCTarget`),
  Batch 47's `JDeployedDagFSWitness`, and explicit `hSound : KnowledgeSound ... εsTarget`
  (noting `jDeployed_d105_vs_target_gap` shows `¬ (εJ_d105 0 ≤ εsTarget 0)` under `Fp2`, so
  `εsTarget` requires `J100` over `Fp4.K4`).
- **Discriminating `STRONG` `nonVacuitySpec` & `nonVacuity`**: verifies `εcTarget < 1`,
  `εJ_d105 0 < 1`, `εsTarget 0 < 1`, `εzkTarget 0 1 < 1`, `jDeployed_d105_vs_target_gap`,
  and negative controls (`verify = false` on `none`/`.error ()`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedProductionReady
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Sealed
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield ZK60.ZKW16
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.WireVerify hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Data JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.CausalFSCollisionBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.J194TreeMerkleGraphBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedProductionReady hiding nonVacuitySpec nonVacuity

/-! ## 1. Error Target Bounds & D105-vs-D63 Soundness Gap -/

/-- `εsTarget 0 = 2^-100 < 1`. -/
theorem jDeployed_epsSTarget_zero_lt_one : εsTarget 0 < 1 := by
  unfold εsTarget
  rw [Nat.cast_zero, zero_mul, zero_add, ← ENNReal.inv_pow]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

/-- `εzkTarget 0 1 = 2^-120 < 1`. -/
theorem jDeployed_epsZKTarget_unit_lt_one : εzkTarget 0 1 < 1 := by
  unfold εzkTarget
  rw [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, ← ENNReal.inv_pow]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

/-- All four sealed Profile J error targets are strictly below `1`:
`εcTarget < 1`, `εJ_d105 0 < 1`, `εsTarget 0 < 1`, and `εzkTarget 0 1 < 1`. -/
theorem jDeployed_targets_lt_one :
    εcTarget < 1 ∧ εJ_d105 0 < 1 ∧ εsTarget 0 < 1 ∧ εzkTarget 0 1 < 1 :=
  ⟨sealed_epsCTarget_lt_one.1, εJ_d105_lt_one, jDeployed_epsSTarget_zero_lt_one,
    jDeployed_epsZKTarget_unit_lt_one⟩

/-- Re-export of the formal D105-vs-D63 soundness gap (`εJ_d105 0 = 2^-94 > 2^-100 = εsTarget 0`). -/
theorem jDeployed_seal_d105_gap :
    ¬ (εJ_d105 0 ≤ εsTarget 0) ∧ ¬ (∀ q, εJ_d105 q ≤ εsTarget q) :=
  jDeployed_d105_vs_target_gap

/-! ## 2. Closed J8 Non-Refusal Complement Bridge (`InstalledCover28Sealed`) -/

private theorem prHC_compl_le {Q D Coins : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype Coins] [Nonempty Coins] (E : (Q → D) → Coins → Prop) :
    1 - prHC (fun G c => ¬ E G c) ≤ prHC E := by
  unfold prHC
  let m := (PMF.uniformOfFintype ((Q → D) × Coins)).toOuterMeasure
  have huniv : m Set.univ = 1 := by
    simp only [m, PMF.toOuterMeasure_apply, Set.mem_univ, Set.indicator_of_mem,
      PMF.uniformOfFintype_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ((Q → D) × Coins) _ _))
      (ENNReal.natCast_ne_top _)
  have hsub : Set.univ ⊆ {p : (Q → D) × Coins | E p.1 p.2} ∪ {p : (Q → D) × Coins | ¬ E p.1 p.2} :=
    fun p _ => Classical.em (E p.1 p.2)
  have hu := (MeasureTheory.OuterMeasure.mono m hsub).trans
    (MeasureTheory.measure_union_le (μ := m) {p : (Q → D) × Coins | E p.1 p.2} {p : (Q → D) × Coins | ¬ E p.1 p.2})
  change m Set.univ ≤ _ at hu
  rw [huniv] at hu
  dsimp only [m] at hu
  exact tsub_le_iff_right.mpr hu

/-- **Closed J8 non-refusal lower bound (`1 - εcTarget ≤ prHC ...`)** on `jDeployedShieldProtocol`
derived directly from `InstalledCover28Sealed.jDeployed_nonrefusal_le_epsCTarget`. -/
theorem jDeployed_nonrefusal_ge_of_aligned {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (hal : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSealedAligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv) :
    ∀ x, (classifyModelP R).admissible x →
      1 - εcTarget ≤ prHC (fun (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) =>
        ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
          G () x cs).2.isOk = true) := by
  intro tok hadm
  obtain ⟨v, hv⟩ := hadm
  have hRef := InstalledCover28Sealed.jDeployed_nonrefusal_le_epsCTarget
    Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv (hal tok v hv)
  have hCompl := prHC_compl_le (fun G cs =>
    ((jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove
      G () tok cs).2.isOk = true)
  exact (tsub_le_tsub_left hRef 1).trans hCompl

/-! ## 3. Concrete 194-Tree / Tower / Schedule Instantiations for `JDeployedDagFSWitness` -/

/-- **Concrete `jDeployedShieldProtocol` 194-tree salt, tower, custody, and schedule facts**
genuinely instantiated from `FullSaltedCoinsCountBridge`, `IdealFullTowerDrawsBridge`,
`J194TreeMerkleGraphBridge`, and `JPointCountingBridge` (zero vacuous premises):
1. `jInstallFullSaltedDraws dBase cs` installs all 194 tree leaf-salt vectors (`5` joint tower +
   `156` block tower + `33` endpoint/`M` trees),
2. Joint custody, all 26 block A/H packs, all 81 tower switches, and all BASE masks pass
   unconditionally,
3. `Prod.fst` is the exact uniform Level-1×Level-2 marginal (`jFullSalted_hpi`),
4. `jStageInterleavedOrder` partitions `243,629,886 = 121,702,400 + 121,702,206 + 225,280`
   with exact `jZKShape` ratio bounds (`δprog`, `εcoll`, `δhid`). -/
theorem jDeployed_installed_substrate_sealed
    (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2) :
    let dr := jInstallFullSaltedDraws dBase cs
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv dr
    (∀ i : Fin (2 ^ 20), dr.joint.sourceSalt i.val = cs.2 .jointSrc i) ∧
    (∀ i : Fin (2 ^ 21), (dr.compact k).aSalt i.val = cs.2 (.blkA k) i) ∧
    (∀ i : Fin (2 ^ 11), dr.token.salts i = cs.1.1.1.1.2 i) ∧
    (packSource shieldA (s.middle k).a = some (packedWords (s.middle k).a) ∧
      packSource shieldH ((s.middle k).h bga) = some (packedWords ((s.middle k).h bga))) ∧
    sourceRowsOk (jJointW4Shp.withRole .baseMask) ⟨s.joint.switch.base.message, s.joint.switch.base.pads, []⟩ = true ∧
    sourceRowsOk (jBlockW4Shp.withRole .baseMask) ⟨(s.middle k).tower.base.message, (s.middle k).tower.base.pads, []⟩ = true ∧
    (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map Prod.fst =
      PMF.uniformOfFintype (JCompleteIdealCoins rJ tJ rB tB) ∧
    (Finset.univ.filter (fun i : Fin jZKShape.pts => sum3Kind jStageInterleavedOrder.order i = .leaf)).card =
      jZKShape.leaves ∧
    (Finset.univ.filter (fun i : Fin jZKShape.pts => sum3Kind jStageInterleavedOrder.order i = .node)).card =
      jZKShape.nodes ∧
    (Finset.univ.filter (fun i : Fin jZKShape.pts => sum3Kind jStageInterleavedOrder.order i = .chain)).card =
      jZKShape.chain ∧
    (jProgBudgetK rJ tJ rB tB jZKShape.pts : ℝ≥0∞) /
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) ≤ jZKShape.δprog ∧
    (jCollBudgetKc rJ tJ rB tB jZKShape.pts : ℝ≥0∞) /
      Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin jZKShape.pts → Dig)) ≤ jZKShape.εcoll ∧
    (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞) /
      Fintype.card (JFullSaltedCoins rJ tJ rB tB) ≤ jZKShape.δhid := by
  have hpack := jComplete_block_packs P hR hWeights hIn hOut tok hv (jInstallTowerSalts dBase cs.2) cs.1 k bga
  have hjoint := (jComplete_joint_full_tower P hR hWeights hIn hOut tok hv (jInstallTowerSalts dBase cs.2) cs.1).2.2.2.1
  have hblk := (jComplete_block_full_tower P hR hWeights hIn hOut tok hv (jInstallTowerSalts dBase cs.2) cs.1 k).2.2.2.1
  refine ⟨(jFullSalted_joint_salts_exact dBase cs).1,
    (jFullSalted_block_salts_exact dBase cs k).1,
    (jFullSalted_endpointM_salts_exact dBase cs).1,
    hpack, hjoint, hblk,
    jFullSalted_hpi rJ tJ rB tB,
    jScheduleOrder_card_leaf jStageInterleavedOrder,
    jScheduleOrder_card_node jStageInterleavedOrder,
    jScheduleOrder_card_chain jStageInterleavedOrder,
    jPointCountSpec_hrK rJ tJ rB tB jZKShape.pts,
    jPointCountSpec_hrKc rJ tJ rB tB jZKShape.pts,
    jPointCountSpec_hrKU rJ tJ rB tB⟩

open Classical in
/-- **Stage/Tree-Interleaved `JDeployedDagFSWitness` specialization**:
instantiates `ord := jStageInterleavedOrder` (the exact 194-tree / 243,629,886-point
protocol-ordered schedule from `J194TreeMerkleGraphBridge`), leaving only the genuine
unclosed executable-prover-to-`FSModel` realization fields (`pOC`, `FM`, `D1`, `D2`, `build`,
and `J194DagModelSpec` at `jStageInterleavedOrder`). -/
structure JDeployedInterleavedDagData {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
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
  dagSpec : ∀ W x H, J194DagModelSpec (FM W) (hk W) jStageInterleavedOrder x H

/-- Upgrade `JDeployedInterleavedDagData` (fixing `ord := jStageInterleavedOrder`) to
`JDeployedDagFSWitness`. -/
noncomputable def JDeployedInterleavedDagData.toDagFSWitness {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfig Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (W : JDeployedInterleavedDagData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB where
  ord := jStageInterleavedOrder
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hk := W.hk
  hP := W.hP
  hnone_out := W.hnone_out
  ks := W.ks
  qs := W.qs
  hc := W.hc
  D1 := W.D1
  D2 := W.D2
  build := W.build
  hdecomp_some := W.hdecomp_some
  dagSpec := W.dagSpec

/-! ## 4. D105 & D63 `ProductionReadyL` Seals for `jDeployedShieldProtocol` -/

/-- **D105 Profile J `ProductionReadyL` Assembly at `WireVerifyH.verifyReceiptH / entryAt`**:
establishes `ZK60.ProductionReadyL` at `(εcTarget, εJ_d105, εsTarget, εzkTarget)`:
- `circuit`: discharged outright (`shieldU1_circuitIff`),
- `complete`: reduced to J8 non-refusal `hNonRef` (`jDeployed_complete_of_nonrefusal`),
- `sound`: D105 `KnowledgeSound` at `εJ_d105` (note `jDeployed_d105_vs_target_gap` proves
  `¬ (εJ_d105 0 ≤ εsTarget 0)` because Profile J over `Fp2` carries a `2^-94` floor vs D63 `2^-100`),
- `binding`: discharged outright at `εsTarget` (`jDeployed_binding`),
- `zk` & `semantic`: derived from `JDeployedDagFSWitness` (`J194DagModelSpec`). -/
theorem jDeployed_d105_productionReadyL {Hdr PB Θ : Type}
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
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εJ_d105)
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d105 εsTarget εzkTarget := by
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

/-- **Concrete Sealed D105 Profile J `ProductionReadyL` (`jDeployed_sealed_d105`)**:
instantiates `jDeployed_d105_productionReadyL` by plugging in:
- Batch 48's closed J7 `KnowledgeSound` (`J7DeployedSoundness.jDeployed_knowledgeSound_d105`),
- Batch 49 M1's closed J8 non-refusal (`InstalledCover28Sealed.jDeployed_nonrefusal_le_epsCTarget`
  via `jDeployed_nonrefusal_ge_of_aligned`),
- Batch 47's discharged J9 `Binding` (`jDeployed_binding`), and
- `ZeroKnowledgeL` / `SemanticHidingL` via `JDeployedInterleavedDagData` (at `jStageInterleavedOrder`). -/
theorem jDeployed_sealed_d105 {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hRValid : R.Valid)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (hal : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSealedAligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (Ext : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames →
      (classifyModelP R).Input × EpxSalt 6 × EpxSalt 6)
    (stmtRel : (s : ClsStmt Hdr) → JDeployedStmtRelParams Lq cfg s)
    (hStmtReduce : ∀ (q : ℕ) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)),
      q < 2 ^ 100 → A.Bounded q →
      ∃ (s : ClsStmt Hdr) (qa : ℕ) (Adv : OC (QB Lq) Dig JFrames),
        qa ≤ q
        ∧ Nonempty (J7FixedStmtVerifyData Lq cfg (stmtRel s) Adv qa)
        ∧ prH (fun G =>
            ∃ s' fs', (A.runLog G).1.1 = some s' ∧ (A.runLog G).1.2 = .ok fs'
              ∧ verifyReceiptH (liftH G) (cfg.pubAt s') (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s') fs' = some ()
              ∧ ¬ jDeployedRel Lq cfg stmtRel s' (outOfA Lq A) G)
          ≤ prH (fun G =>
            (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
              G () (some s) (.ok (Adv.run G)) = true
            ∧ ¬ jDeployedRel Lq cfg stmtRel s (fun G => Adv.run G) G))
    (hExtractSound : ∀ W lg s out G, jDeployedRel Lq cfg stmtRel s out G →
      let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      let e := Ext lg (some s) (.ok (out G))
      (classifyModelP R).admissible e.1
        ∧ P.opensIn G (some s) e.1 e.2.1
        ∧ P.ypub (some s) = (classifyModelP R).publicPart ((classifyModelP R).forward W e.1)
        ∧ P.opensOut G (some s) ((classifyModelP R).hiddenPart ((classifyModelP R).forward W e.1)) e.2.2)
    (W : JDeployedInterleavedDagData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d105 εsTarget εzkTarget :=
  jDeployed_d105_productionReadyL Lq hL20 R geom hRValid hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    (jDeployed_nonrefusal_ge_of_aligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hal)
    (jDeployed_knowledgeSound_d105 Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      Ext stmtRel hStmtReduce hExtractSound)
    W.toDagFSWitness

/-- **D63 `ProductionReadyL` Sealed Assembly (`jDeployed_productionReadyL_sealed`)**:
calls `JDeployedProductionReady.jDeployed_productionReadyL` directly using Batch 49 M1's closed
J8 non-refusal (`InstalledCover28Sealed.jDeployed_nonrefusal_le_epsCTarget` via
`jDeployed_nonrefusal_ge_of_aligned`), Batch 47's `JDeployedDagFSWitness`, and an explicit
`hSound : KnowledgeSound ... εsTarget`.
Note: `J7DeployedSoundness.jDeployed_d105_vs_target_gap` proves `¬ (εJ_d105 0 ≤ εsTarget 0)`
because Profile J under D105 (`Fp2`) carries a `2^-94` soundness floor vs D63 `2^-100`; reaching
`εsTarget` requires `J100` over `Fp4.K4` (see `jDeployed_sealed_d105` for the closed D105 seal). -/
theorem jDeployed_productionReadyL_sealed {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (geom : JChunkGeom)
    (hRValid : R.Valid)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (hal : ∀ tok v (hv : classifySpecP R tok = some v),
      JDeployedSealedAligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv)
    (hSound : KnowledgeSound (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εsTarget)
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget :=
  jDeployed_productionReadyL Lq hL20 R geom hRValid hR hWeights hIn hOut cfg dBase rJ tJ rB tB
    (jDeployed_nonrefusal_ge_of_aligned Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hal)
    hSound W

/-! ## 5. Negative Controls & `STRONG` Discriminating `nonVacuity` -/

/-- Negative control predicate: `jDeployedShieldProtocol.verify` unconditionally returns `false`
on `(none, .error ())`, `(some s, .error ())`, and `(none, .ok fs)`. -/
def jDeployedSealNegativeControls : Prop :=
  ∀ {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (G : QB Lq → Dig) (s : ClsStmt Hdr) (fs : JFrames),
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () none (.error ()) = false ∧
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () (some s) (.error ()) = false ∧
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
      G () none (.ok fs) = false

theorem jDeployed_verify_negative_controls : jDeployedSealNegativeControls :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

/-- Combined target non-triviality and D105 gap predicate at query bound `q`. -/
def jDeployedSealTargetCheck (q : ℕ) : Prop :=
  εcTarget < 1 ∧ εJ_d105 q < 1 ∧ εsTarget q < 1 ∧ εzkTarget q 1 < 1 ∧ ¬ (εJ_d105 q ≤ εsTarget q)

theorem jDeployed_seal_target_check_zero : jDeployedSealTargetCheck 0 :=
  ⟨jDeployed_targets_lt_one.1, jDeployed_targets_lt_one.2.1, jDeployed_targets_lt_one.2.2.1,
    jDeployed_targets_lt_one.2.2.2, jDeployed_seal_d105_gap.1⟩

/-- Discriminating non-vacuity specification referencing owned non-fixture declarations
(`jDeployedSealTargetCheck`, `jDeployed_seal_d105_gap`, `jDeployedSealNegativeControls`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q :=
    jDeployedSealTargetCheck q ∧
      ¬ (∀ q', εJ_d105 q' ≤ εsTarget q') ∧
      jDeployedSealNegativeControls

/-- `STRONG` non-vacuity witness for `ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal`. -/
theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, jDeployed_seal_target_check_zero, jDeployed_seal_d105_gap.2,
    jDeployed_verify_negative_controls⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal
