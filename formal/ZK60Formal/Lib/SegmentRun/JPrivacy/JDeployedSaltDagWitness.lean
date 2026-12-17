/-
Salt-aware, challenge-indexed twin of the zero-knowledge premise of deployed Profile J.

`JDeployedDagFSWitness` (`JDeployedProductionReady.lean`) and `JDeployedInterleavedDagData` (`JDeployedSeal.lean`)
fix two things that the deployed prover does not:
* **the tower salts.** `hdecomp_some` rebuilds the receipt from the Level-1/Level-2 views of `cs.1` alone, while the
  receipt opens salted tower columns, whose salts are `cs.2` (finding 3 of the privacy lane record,
  `JDagWitnessObstructions.jDeployedDag_empty_of_saltExposed`);
* **the tower challenges.** `D1` is a `JNativeL1Data … rJ tJ rB tB` for every oracle value vector `v`, and
  `rJ tJ rB tB` are towers "at one set of challenges" (`B6bTowerChain.lean`, `RungAt`: the opened positions, the
  fold point, the batching draws). The deployed prover draws those challenges from the Fiat–Shamir transcript
  (`JHonest/ProverTower.lean`, `challengeIndices` after the next root), so they vary with `v`. A view at one fixed
  set of positions does not determine an opening at other positions (`toyFixedChallenge_noFactor`), so the old
  decomposition cannot hold for every `v`.

This file restates the premise with both fixed, and with the chain freshness of `J194DagModelSpec` relaxed to "fresh,
or always a different query" (`RelaxedChainSpec.J194DagModelSpecR`, finding 2):
* `JDeployedDagFSSaltWitness`: the tower parameters seen by `D1` are functions `rJv tJv rBv tBv` of `v`; their coin
  types equal the protocol's (`hJc`, `hBc`; the coin types depend only on the shapes and the fill sizes `fl`,
  `towerChainCoins_eq_of_fl`), and the coins are carried across by a cast (`jL1CoinsEquiv`), so the coin space and
  the protocol are unchanged; `build` reads the tower salts `cs.2`.
* `JDeployedDagFSSaltWitness.toVerdictSaltWitness` upgrades it to `SaltAwareHiding.JVerdictNativeFSSaltWitness`, and
  `jDeployed_zkL_and_sem_d63_of_saltDag`, `jDeployed_productionReadyL_of_saltDag`,
  `jDeployed_d105_productionReadyL_of_saltDag` give the same conclusions as before, at the same leakage
  `jPublishedLeak R geom`.
* `jDeployedDagFSWitness_toSalt`: the old premise implies the new one (constant challenges, salt ignored, strict chain
  freshness).
* `JDeployedInterleavedDagSaltData`: the twin at `ord := jStageInterleavedOrder`.

The premise is weaker than before but not yet constructed: `FM`, `dagSpec` (finding 1, the dependence set, is not
addressed here), `D1`, `D2`, `build` remain to be built. With `build` reading the salts, the salt-exposure refutation no longer applies
(`toySalt_saltAware`: the salt-printing toy prover, which has no salt-blind factorization, has a salt-aware one).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SaltAwareHiding
import ZK60Formal.Lib.SegmentRun.JPrivacy.RelaxedChainSpec

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness hiding nonVacuitySpec nonVacuity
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
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedProductionReady hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSeal hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDagWitnessObstructions hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.RelaxedChainSpec hiding nonVacuitySpec nonVacuity

/-! ## 1. Fixed challenges: a view at one position does not determine an opening at another -/

/-- The general form: if two coin draws give the same view but different outputs, no rebuilder exists. -/
theorem no_build_of_view_collision {C V O : Type} (view : C → V) (out : C → O) (c c' : C)
    (hv : view c = view c') (ho : out c ≠ out c') : ¬ ∃ build : V → O, ∀ c, out c = build (view c) := by
  rintro ⟨b, hb⟩
  exact ho ((hb c).trans ((congrArg b hv).trans (hb c').symm))

/-- A padded two-cell word opened at position `i`. -/
def toyOpenAt (x c : Fin 2 → Bool) (i : Fin 2) : Bool := xor (x i) (c i)

/-- **Fixture (fixed challenge).** A view that opens the word at the fixed position `0` does not determine the opening
at position `1`, which a transcript-drawn challenge can select. -/
theorem toyFixedChallenge_noFactor (x : Fin 2 → Bool) :
    ¬ ∃ build : Bool → Bool, ∀ c : Fin 2 → Bool, toyOpenAt x c 1 = build (toyOpenAt x c 0) := by
  refine no_build_of_view_collision (fun c => toyOpenAt x c 0) (fun c => toyOpenAt x c 1)
    (fun _ => false) (fun i => decide (i = 1)) ?_ ?_
  · simp [toyOpenAt]
  · cases h : x 1 <;> simp [toyOpenAt, h]

/-- **Control (challenge-indexed view).** With the view indexed by the drawn position, the opening factors through
it (here, with `build := id`). -/
theorem toyIndexedChallenge_factor (x : Fin 2 → Bool) (i : Fin 2) :
    ∃ build : Bool → Bool, ∀ c : Fin 2 → Bool, toyOpenAt x c i = build (toyOpenAt x c i) :=
  ⟨id, fun _ => rfl⟩

/-! ## 2. Tower coin types depend only on the shapes and the fill sizes -/

/-- The fill sizes `fl` of a tower's folded rungs, head first. -/
def towerChainFl {F : Type} : {l : List FoldShape} → {c : BaseShape} → ChainAt F l c → List ℕ
  | [], _, .base _ => []
  | _ :: _, _, .cons r rest => r.fl :: towerChainFl rest

/-- **Two towers of the same shapes and fill sizes have the same coin type**, whatever their challenges. -/
theorem towerChainCoins_eq_of_fl {F : Type} :
    {l : List FoldShape} → {c : BaseShape} → (p p' : ChainAt F l c) →
      towerChainFl p = towerChainFl p' → p.Coins = p'.Coins
  | [], _, .base _, .base _, _ => rfl
  | a :: _, _, .cons r rest, .cons r' rest', h => by
    have h' : r.fl = r'.fl ∧ towerChainFl rest = towerChainFl rest' := List.cons.inj h
    show ((LaterCoins F a.r a.Q a.k × (Fin r.fl → F)) × rest.Coins) =
      ((LaterCoins F a.r a.Q a.k × (Fin r'.fl → F)) × rest'.Coins)
    rw [h'.1, towerChainCoins_eq_of_fl rest rest' h'.2]

/-- The Level-1 coins at one set of tower parameters, carried to another with the same coin types. -/
def jL1CoinsEquiv {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins) :
    JNativeL1Coins E rJ tJ rB tB ≃ JNativeL1Coins E rJ' tJ' rB' tB' :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.cast hJ)))
      (Equiv.piCongrRight fun k =>
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (hB k)))))

/-- The full salted coins, read as `(Level-1 at the drawn challenges × Level-2) × tower salts`. -/
def jSaltCoinsEquiv
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins) :
    JFullSaltedCoins rJ tJ rB tB ≃
      (JNativeL1Coins jInstalledEpSpec rJ' tJ' rB' tB' × ShdL2Coins GF shdP_K shdP_L2Spec) × JTowerSaltCoins :=
  Equiv.prodCongr (Equiv.prodCongr (jL1CoinsEquiv hJ hB) (Equiv.refl _)) (Equiv.refl _)

/-! ## 3. The salt-aware, challenge-indexed deployed witness -/

open Classical in
/-- **Salt-aware, challenge-indexed twin of `JDeployedDagFSWitness`.** Same fields, except:
`rJv tJv rBv tBv` give the tower parameters at the challenges drawn from the oracle values `v`, with the protocol's
coin types (`hJc`, `hBc`); `D1`, `D2`, `build` use them; and `build` also reads the tower salts `cs.2`. -/
structure JDeployedDagFSSaltWitness {Hdr PB Θ : Type}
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
  /-- Tower parameters at the challenges the transcript draws from `v`. -/
  rJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointFirstRung
  tJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointTailChain
  rBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkFirstRung
  tBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkTailChain
  /-- Their coin types are the protocol's (same shapes and fill sizes; see `towerChainCoins_eq_of_fl`). -/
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
  /-- The receipt rebuilder, reading the views and the tower salts. -/
  build : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s))) × JTowerSaltCoins →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1),
          fun s => (D2 W v verdict s).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1) (cs.1.2 s)),
         cs.2)
  /-- The causal point specification, with chain freshness relaxed (`RelaxedChainSpec`). -/
  dagSpec : ∀ W x H, J194DagModelSpecR (FM W) (hk W) ord x H

section Upgrade

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0}
  {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid}
  {cfg : JDeployedConfig Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Upgrade to the salt-aware verdict witness** (`Salt := JTowerSaltCoins`, `π := jSaltCoinsEquiv`). The counting
fields are those of `jDeployed_verdictWitness_of_dag`. -/
noncomputable def JDeployedDagFSSaltWitness.toVerdictSaltWitness
    (W : JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JVerdictNativeFSSaltWitness R
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) JTowerSaltCoins where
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
  π w v := jSaltCoinsEquiv (W.hJc w v) (W.hBc w v)
  hπ w v := ZK60.Hiding.map_uniform_equiv (jSaltCoinsEquiv (W.hJc w v) (W.hBc w v))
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

/-- **The old premise implies the new one**: constant challenges (`rJv := rJ`, …), coin types equal by `rfl`, and a
rebuilder that ignores the salts. -/
noncomputable def jDeployedDagFSWitness_toSalt
    (W : JDeployedDagFSWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB where
  ord := W.ord
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hk := W.hk
  hP := W.hP
  hnone_out := W.hnone_out
  rJv _ _ := rJ
  tJv _ _ := tJ
  rBv _ _ := rB
  tBv _ _ := tB
  hJc _ _ := rfl
  hBc _ _ _ := rfl
  ks := W.ks
  qs := W.qs
  hc := W.hc
  D1 := W.D1
  D2 := W.D2
  build w v verdict p := W.build w v verdict p.1
  hdecomp_some w v verdict x hx cs := W.hdecomp_some w v verdict x hx cs
  dagSpec w x H := j194DagModelSpec_toRelaxed (W.dagSpec w x H)

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` from the salt-aware witness**, leakage
`jPublishedLeak R geom` (unchanged). -/
theorem jDeployed_zkL_and_sem_d63_of_saltDag (geom : JChunkGeom)
    (W : JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  jVerdictNativeFSSalt_zkL_and_sem_d63 R geom
    (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (jDeployed_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    W.toVerdictSaltWitness

end Upgrade

/-! ## 4. `ProductionReadyL` from the salt-aware witness -/

/-- **`jDeployed_productionReadyL` with the salt-aware witness**: same statement, `W` replaced. -/
theorem jDeployed_productionReadyL_of_saltDag {Hdr PB Θ : Type}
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
    (W : JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εsTarget εsTarget εzkTarget := by
  have hpriv := jDeployed_zkL_and_sem_d63_of_saltDag geom W
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
        hRValid εcTarget hNonRef
      sound := hSound
      binding := jDeployed_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      zk := hpriv.1
      semantic := hpriv.2 }

/-- **`jDeployed_d105_productionReadyL` with the salt-aware witness**: same statement, `W` replaced. -/
theorem jDeployed_d105_productionReadyL_of_saltDag {Hdr PB Θ : Type}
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
    (W : JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (jPublishedLeak R geom) εcTarget εJ_d105 εsTarget εzkTarget := by
  have hpriv := jDeployed_zkL_and_sem_d63_of_saltDag geom W
  exact
    { circuit := shieldU1_circuitIff R hR hIn hOut hWeights
      complete := jDeployed_complete_of_nonrefusal Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
        hRValid εcTarget hNonRef
      sound := hSound
      binding := jDeployed_binding Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      zk := hpriv.1
      semantic := hpriv.2 }

/-! ## 5. The interleaved-order twin -/

/-- **Twin of `JDeployedInterleavedDagData`**: a salt-aware witness at `ord := jStageInterleavedOrder`. -/
structure JDeployedInterleavedDagSaltData {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfig Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
  W : JDeployedDagFSSaltWitness Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  hord : W.ord = jStageInterleavedOrder

/-- The old interleaved premise implies the new one. -/
noncomputable def JDeployedInterleavedDagData.toSaltData {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfig Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (W : JDeployedInterleavedDagData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JDeployedInterleavedDagSaltData Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB :=
  ⟨jDeployedDagFSWitness_toSalt W.toDagFSWitness, rfl⟩

/-! ## 6. The salt-printing toy prover has a salt-aware factorization -/

/-- A receipt model with no programmed points whose receipt is the salt coin `c.2`. -/
def toySaltModel : FSModel (Fin 1 × Dig) Dig Unit (Bool × Bool) Bool where
  k := 0
  dep _ _ := ∅
  pts _ _ _ _ i := i.elim0
  out _ c _ := c.2
  vis _ _ := False
  vp _ _ _ i := i.elim0
  causal _ _ _ _ _ i := i.elim0
  sep _ _ _ _ _ _ := funext fun i => i.elim0
  vis_pts _ _ _ _ i := i.elim0

/-- **Salt-aware fixture.** The toy prover prints its salt; it has a factorization through `(c.1, c.2)`, while
`toySalt_noFactor` shows it has none through `c.1` alone. -/
theorem toySalt_saltAware :
    (∀ H x c, toySaltModel.prove H x c = c.2) ∧
      (∃ F : Unit → Bool → Bool → (Fin toySaltModel.k → Dig) → Bool,
        ∀ x c v, toySaltModel.out x c v = F x c.1 c.2 v) ∧
      ¬ ∃ (M : FSModel (Fin 1 × Dig) Dig Unit (Bool × Bool) Bool)
          (F : Unit → Bool → (Fin M.k → Dig) → Bool),
        (∀ H x c, M.prove H x c = c.2) ∧ ∀ x c v, M.out x c v = F x c.1 v :=
  ⟨fun _ _ _ => rfl, ⟨fun _ _ s _ => s, fun _ _ _ => rfl⟩, toySalt_noFactor⟩

/-! ## 7. Non-vacuity -/

/-- The all-`true` witness word. -/
def toyAllTrue : Fin 2 → Bool := fun _ => true

/-- The fixed-challenge fixture meets the collision premise of `no_build_of_view_collision` and has no rebuilder; the
challenge-indexed control has one (the conclusion discriminates). The salt-printing toy has a salt-aware
factorization and no salt-blind one. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 2 → Bool
  premises x := toyOpenAt x (fun _ => false) 0 = toyOpenAt x (fun i => decide (i = 1)) 0
  honestAccepts x :=
    (¬ ∃ build : Bool → Bool, ∀ c : Fin 2 → Bool, toyOpenAt x c 1 = build (toyOpenAt x c 0)) ∧
    (∃ build : Bool → Bool, ∀ c : Fin 2 → Bool, toyOpenAt x c 1 = build (toyOpenAt x c 1)) ∧
    (∀ H x' c, toySaltModel.prove H x' c = c.2)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨toyAllTrue, rfl,
    ⟨toyFixedChallenge_noFactor _, toyIndexedChallenge_factor _ 1, toySalt_saltAware.1⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness
