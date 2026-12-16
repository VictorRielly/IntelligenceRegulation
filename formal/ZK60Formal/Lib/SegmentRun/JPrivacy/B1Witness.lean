/-
Route (b1), D110, at the deployed J v2 protocol: the zero-knowledge premise with the exposure specification in place of
the fixed schedule, and the host coefficients read at the drawn challenges.

`JDeployedB1WitnessS` is `DeployedV2Witness.JDeployedDagFSSaltWitnessS` with three premise changes and the same
conclusion (`jDeployedS_zkL_and_sem_d63_b1`: `ZeroKnowledgeL` and `SemanticHidingL` of `jDeployedShieldProtocolS` at
`εzkTarget`, leakage `jPublishedLeak R geom`):
* `ord` and `dagSpec : J194DagModelSpecR (FM W) (hk W) ord x H` are replaced by `expSpec : JB1Spec (FM W) x H` (a
  `B1FSSpec.B1ExposureSpec` within `jZKShape`'s counts). `fs_step`'s `hK`, `hKc`, `hU` come from
  `B1ExposureSpec.hK`/`hKc`/`hU` at the same budgets `jProgBudgetK`, `jCollBudgetKc`, `jHidBudgetKU`
  (`jB1_hK`, `jB1_hKc`, `jB1_hU`), so `hrK`, `hrKc`, `hrKU` are the existing `jPointCountSpec_hr*`.
* `hc : ShdHostCoeffs shdP_K` becomes `hc : (W : Unit) → (v : Fin (FM W).k → Dig) → ShdHostCoeffs shdP_K`: the host
  coefficients `ν` are Fiat–Shamir challenges, so the Level-2 data `D2 W v` read them at `v`, like the tower parameters.
  The generic verdict witness `JVerdictB1Witness` is `SaltAwareHiding.JVerdictNativeFSSaltWitness` with this change
  and the next; `jVerdictB1_hHV`, `jVerdictB1_zeroKnowledge`, `jVerdictB1_zkL_and_sem_d63` are its proofs.
* Option (B') of the shear finding (`B1Shear`, `B1BasePad`): the Level-1 data `D1` are `B1L1Base.JNativeL1DataB`
  (base first-rung data, base coset shift), whose view is the DEPLOYED Level-1 view (first-rung pads through
  `basePad`, as `DeployedV2.jInstallSourcePads` installs them); its law is `B1L1Base.jNativeL1B_law_eq`. The coin
  relabelling `σ` is gone (it is the identity): the coins project by `jSaltCoinsEquiv` alone.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1FSSpec
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Witness
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1L1Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Witness

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16 (FSModel standin zk_within_target_of_shape)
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
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB jNativeTwoLevelSaltB_hHV)

/-! ## 1. The exposure specification within `jZKShape`, and the three budgets -/

open Classical in
/-- **The (b1) premise at J for one input and oracle**: an exposure specification whose caps are `jZKShape`'s
(single points within `chain + leaves`, double points within `nodes`, hidden points within `leaves`, the dependency
set at most `pts / 2`). -/
structure JB1Spec {Q X Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModel Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X) (H : Q → Dig) where
  S : B1ExposureSpec FM x H
  hS : S.nS ≤ jZKShape.chain + jZKShape.leaves
  hD : S.nD ≤ jZKShape.nodes
  hH : S.nH ≤ jZKShape.leaves
  hdep : 2 * S.depF.card ≤ jZKShape.pts

/-- `N·n / d = n·(N / d)` when `d ∣ N`. -/
theorem mul_div_of_dvd' {N n d : ℕ} (hd : 0 < d) (h : d ∣ N) : N * n / d = n * (N / d) := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.mul_div_cancel_left t hd, mul_assoc, Nat.mul_div_cancel_left _ hd, mul_comm]

theorem card_dig_pair : Fintype.card (Dig × Dig) = 2 ^ 512 := by
  rw [Fintype.card_prod, card_dig_eq, ← pow_add]

theorem jB1_h512 (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (k : ℕ) :
    2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) := by
  rw [Fintype.card_prod]
  exact dvd_mul_of_dvd_left (jFullSalted_h512 rJ tJ rB tB) _

theorem jB1_h256 (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (k : ℕ) :
    2 ^ 256 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig)) :=
  dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jB1_h512 rJ tJ rB tB k)

section Budgets

variable {Q X Out : Type} [DecidableEq Q]
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {FM : FSModel Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out} {x : X} {H : Q → Dig}

open Classical in
/-- **`hK` at `jProgBudgetK`** from the (b1) premise. -/
theorem jB1_hK (E : JB1Spec FM x H) (z : Q) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB FM.k := by
  unfold jProgBudgetK
  dsimp only
  have h := E.S.hK z
  rw [card_dig_eq, card_dig_pair, mul_div_of_dvd' (by positivity) (jB1_h256 rJ tJ rB tB FM.k),
    mul_div_of_dvd' (by positivity) (jB1_h512 rJ tJ rB tB FM.k)] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ E.hS) (Nat.mul_le_mul_right _ E.hD))

/-- Ordered pairs `a < b` are at most half of `k²`. -/
theorem two_mul_pairs_le (k : ℕ) :
    2 * (univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val)).card ≤ k * k := by
  set pairs : Finset (Fin k × Fin k) := univ.filter (fun p => p.1.val < p.2.val)
  let sw : Fin k × Fin k → Fin k × Fin k := fun p => (p.2, p.1)
  have hdisj : Disjoint pairs (pairs.image sw) := by
    rw [Finset.disjoint_left]
    intro p hp him
    rw [Finset.mem_image] at him
    obtain ⟨q, hq, hqp⟩ := him
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    subst hqp
    dsimp [sw] at hp'
    omega
  have himCard : (pairs.image sw).card = pairs.card :=
    Finset.card_image_of_injective _ (fun a b h => by cases a; cases b; cases h; rfl)
  have hunion : (pairs ∪ pairs.image sw).card ≤ (univ : Finset (Fin k × Fin k)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, himCard, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hunion
  omega

open Classical in
/-- **`hKc` at `jCollBudgetKc`** from the (b1) premise, with `FM.k ≤ jZKShape.pts`. -/
theorem jB1_hKc (E : JB1Spec FM x H) (hk : FM.k ≤ jZKShape.pts) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1)).card
      ≤ jCollBudgetKc rJ tJ rB tB FM.k := by
  unfold jCollBudgetKc
  dsimp only
  have h := E.S.hKc
  rw [card_dig_eq, mul_div_of_dvd' (by positivity) (jB1_h256 rJ tJ rB tB FM.k)] at h
  refine h.trans ?_
  have h2pairs := two_mul_pairs_le FM.k
  generalize (univ.filter (fun p : Fin FM.k × Fin FM.k => p.1.val < p.2.val)).card = np at h2pairs ⊢
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) / 2 ^ 256 = M
  have htot : np + FM.k * E.S.depF.card ≤ jZKShape.pts * jZKShape.pts := by
    have h1 : 2 * (np + FM.k * E.S.depF.card) ≤ 2 * (jZKShape.pts * jZKShape.pts) := by
      calc 2 * (np + FM.k * E.S.depF.card)
          = 2 * np + FM.k * (2 * E.S.depF.card) := by ring
        _ ≤ FM.k * FM.k + FM.k * jZKShape.pts := Nat.add_le_add h2pairs (Nat.mul_le_mul_left _ E.hdep)
        _ ≤ jZKShape.pts * jZKShape.pts + jZKShape.pts * jZKShape.pts :=
            Nat.add_le_add (Nat.mul_le_mul hk hk) (Nat.mul_le_mul_right _ hk)
        _ = 2 * (jZKShape.pts * jZKShape.pts) := by ring
    omega
  calc np * M + FM.k * (E.S.depF.card * M)
      = (np + FM.k * E.S.depF.card) * M := by ring
    _ ≤ (jZKShape.pts * jZKShape.pts) * M := Nat.mul_le_mul_right _ htot

open Classical in
/-- **`hU` at `jHidBudgetKU`** from the (b1) premise. -/
theorem jB1_hU (E : JB1Spec FM x H) (q₂ : ℕ) (v : Fin FM.k → Dig)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂) :
    (univ.filter (fun cs : JFullSaltedCoins rJ tJ rB tB =>
      ∃ i, ¬ FM.vis v i ∧ FM.pts x cs H v i ∈ Z' (FM.out x cs v))).card ≤
      q₂ * jHidBudgetKU rJ tJ rB tB := by
  unfold jHidBudgetKU
  dsimp only
  have h := E.S.hU q₂ v Z' hZ
  have h256 : 2 ^ 256 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
    dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jFullSalted_h512 rJ tJ rB tB)
  rw [card_dig_eq, mul_div_of_dvd' (by positivity) h256] at h
  refine h.trans ?_
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB) / 2 ^ 256 = M
  calc E.S.nH * (q₂ * M) = q₂ * (E.S.nH * M) := by ring
    _ ≤ q₂ * (jZKShape.leaves * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ E.hH)

end Budgets

/-! ## 2. The verdict witness with host coefficients at the drawn challenges -/

section VerdictB1

variable {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
  [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
  {Salt : Type} [Fintype Salt] [Nonempty Salt]

open Classical in
/-- **`SaltAwareHiding.JVerdictNativeFSSaltWitness` with the host coefficients read at the drawn challenges and the
deployed Level-1 view**: `hc : W → v → ShdHostCoeffs shdP_K` (the Fiat–Shamir `ν` draws), read by `D2 W v`; `D1` is a
`JNativeL1DataB` (option (B')). -/
structure JVerdictB1Witness
    (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (Salt : Type) [Fintype Salt] [Nonempty Salt] where
  hserved : ∀ a b, P.leak a = P.leak b → (classifySpecP R a).isSome = (classifySpecP R b).isSome
  pOC : (classifyModelP R).Weights → (S.Tok → ℕ) → Coins → OC Q D (P.Stmt × P.Receipt)
  hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  FM : (classifyModelP R).Weights → FSModel Q D (S.Tok → ℕ) Coins (P.Stmt × P.Receipt)
  hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c
  E : JEndpointPcsSpec
  L2 : ShdL2Spec
  rJ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → JJointFirstRung
  restJ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → JJointTailChain
  rB : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → Fin blocks → JBlkFirstRung
  restB : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → Fin blocks → JBlkTailChain
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  /-- the host coefficients at the challenges drawn from `v` -/
  hc : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → ShdHostCoeffs shdP_K
  π : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → Coins →
    (JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v) × ShdL2Coins GF shdP_K L2) × Salt
  hπ : ∀ W v, (PMF.uniformOfFintype Coins).map (π W v) =
    PMF.uniformOfFintype
      ((JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v) × ShdL2Coins GF shdP_K L2) × Salt)
  D1 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) →
    JNativeL1DataB (AdmissibleFor R verdict) E ks (rJ W v) (restJ W v) (rB W v) (restB W v)
  D2 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v))
      (JNativeL1View E ks (rJ W v) (rB W v))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts (hc W v) s) shdP_U (7 : GF) (L2 s) (qs s)
  build : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) →
    (JNativeL1View E ks (rJ W v) (rB W v) × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s))) × Salt →
    P.Stmt × P.Receipt
  hdecomp_some : ∀ W v verdict (x : S.Tok → ℕ) (hx : classifySpecP R x = some verdict) (c : Coins),
    (FM W).out x c v =
      build W v verdict
        (((D1 W v verdict).view ⟨x, hx⟩ (π W v c).1.1,
          fun s => (D2 W v verdict s).view ⟨x, hx⟩ (π W v c).1.1 ((π W v c).1.2 s)), (π W v c).2)
  hnone : ∀ W v (x x' : S.Tok → ℕ),
    classifySpecP R x = none → classifySpecP R x' = none →
    ∀ c, (FM W).out x c v = (FM W).out x' c v
  K : (classifyModelP R).Weights → ℕ
  Kc : (classifyModelP R).Weights → ℕ
  KU : (classifyModelP R).Weights → ℕ
  hK : ∀ W x (H : Q → D) z,
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W
  hKc : ∀ W x (H : Q → D),
    (Finset.univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2)
        ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1)).card ≤ Kc W
  hU : ∀ W (q₂ : ℕ) x (H : Q → D) (v : Fin (FM W).k → D)
    (Z' : (P.Stmt × P.Receipt) → Finset Q),
    (∀ o, (Z' o).card ≤ q₂) →
    (Finset.univ.filter (fun c =>
      ∃ i, ¬ (FM W).vis v i ∧ (FM W).pts x c H v i ∈ Z' ((FM W).out x c v))).card ≤ q₂ * KU W
  hrK : ∀ W, (K W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.δprog
  hrKc : ∀ W, (Kc W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ jZKShape.εcoll
  hrKU : ∀ W, (KU W : ℝ≥0∞) / Fintype.card Coins ≤ jZKShape.δhid

/-- **`hHV` from the witness**: as `jVerdictNativeFSSalt_hHV`, with the host coefficients `hc W v` and the deployed
Level-1 view (`jNativeTwoLevelSaltB_hHV`). -/
theorem jVerdictB1_hHV (R : ClassifyRunPublicP S) (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictB1Witness R P Salt)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) (v : Fin (W.FM wt).k → D) :
    (PMF.uniformOfFintype Coins).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype Coins).map
        (fun c => (W.FM wt).out
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) := by
  let x' := standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)
  have hst : classifySpecP R x' = classifySpecP R x := standin_classifySpecP_eq R P W.hserved wt x
  cases hx : classifySpecP R x with
  | none =>
    have hx' : classifySpecP R x' = none := hst.trans hx
    have hfun : (fun c => (W.FM wt).out x c v) = (fun c => (W.FM wt).out x' c v) :=
      funext fun c => W.hnone wt v x x' hx hx' c
    exact congrArg (PMF.uniformOfFintype Coins).map hfun
  | some verdict =>
    have hx' : classifySpecP R x' = some verdict := hst.trans hx
    exact jNativeTwoLevelSaltB_hHV W.E W.L2 (W.rJ wt v) (W.restJ wt v) (W.rB wt v) (W.restB wt v)
      (W.π wt v) (W.hπ wt v) W.ks W.qs (W.hc wt v)
      (W.D1 wt v verdict) (W.D2 wt v verdict) (W.build wt v verdict)
      (fun y c => (W.FM wt).out y.1 c v)
      (fun y c => W.hdecomp_some wt v verdict y.1 y.2 c)
      ⟨x, hx⟩ ⟨x', hx'⟩

/-- **`ZeroKnowledge` at `jPrivacyBudget`** from the witness. -/
theorem jVerdictB1_zeroKnowledge (R : ClassifyRunPublicP S) (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictB1Witness R P Salt) :
    ZeroKnowledge (classifyModelP R) P (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
  have hbase := (zk_within_target_of_shape (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP (jVerdictB1_hHV R P W)
    W.K W.Kc W.KU W.hK W.hKc W.hU W.hrK W.hrKc W.hrKU
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', ZK60.ZKW16.zkStep jZKShape q R' j) =
      (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rwa [heq] at hbase

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget`, leakage `jPublishedLeak R geom`**, from the
witness. -/
theorem jVerdictB1_zkL_and_sem_d63 (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictB1Witness R P Salt) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    (jVerdictB1_zeroKnowledge R P W) (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

end VerdictB1

/-! ## 3. The deployed (b1) premise at J v2 -/

open Classical in
/-- **The (b1) zero-knowledge premise at J v2**: `JDeployedDagFSSaltWitnessS` with `ord`/`dagSpec` replaced by the
exposure specification `expSpec`, the host coefficients `hc W v` read at the drawn challenges, and `D1` the deployed
Level-1 data `JNativeL1DataB` (option (B'); no coin relabelling `σ`). -/
structure JDeployedB1WitnessS {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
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
  /-- the host coefficients `ν` at the challenges drawn from `v` -/
  hc : (W : Unit) → (Fin (FM W).k → Dig) → ShdHostCoeffs shdP_K
  D1 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1DataB (AdmissibleFor R verdict) jInstalledEpSpec ks (rJv W v) (tJv W v) (rBv W v) (tBv W v)
  D2 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (rJv W v) (tJv W v) (rBv W v) (tBv W v))
      (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts (hc W v) s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s)
  build : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s))) × JTowerSaltCoins →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1),
          fun s => (D2 W v verdict s).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1)
            (cs.1.2 s)),
         cs.2)
  /-- the (b1) exposure specification, in place of the fixed schedule -/
  expSpec : ∀ W x H, JB1Spec (FM W) x H

section Upgrade

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0}
  {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid}
  {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Upgrade to the verdict witness**: the counting fields from `expSpec` (`jB1_hK`, `jB1_hKc`, `jB1_hU`) at the
existing budgets. -/
noncomputable def JDeployedB1WitnessS.toVerdictB1Witness
    (W : JDeployedB1WitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    JVerdictB1Witness R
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
  hK w x H z := jB1_hK (W.expSpec w x H) z
  hKc w x H := jB1_hKc (W.expSpec w x H) (le_of_eq (W.hk w))
  hU w q₂ x H v Z' hZ := jB1_hU (W.expSpec w x H) q₂ v Z' hZ
  hrK w := jPointCountSpec_hrK rJ tJ rB tB (W.FM w).k
  hrKc w := jPointCountSpec_hrKc rJ tJ rB tB (W.FM w).k
  hrKU _ := jPointCountSpec_hrKU rJ tJ rB tB

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for the J v2 protocol** from the (b1) premise; the
same conclusion as `DeployedV2Witness.jDeployedS_zkL_and_sem_d63`. -/
theorem jDeployedS_zkL_and_sem_d63_b1 (geom : JChunkGeom)
    (W : JDeployedB1WitnessS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  jVerdictB1_zkL_and_sem_d63 R geom
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (jDeployedS_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    W.toVerdictB1Witness

end Upgrade

/-! ## 4. A leaf salt as a lens, and the J-level fixture -/

/-- One coordinate of a `SaltLens` as a `B1Lens`. -/
def saltB1Lens {C I V : Type} (L : SaltLens C I V) (i : I) : B1Lens C V where
  get c := L.get c i
  set c v := L.set c i v
  get_set c v := L.get_set_self c i v
  set_get c := L.set_get c i
  set_set c v v' := L.set_set c i v v'


/-- A two-salt toy `SaltLens` (the shape of `jFullSaltedSaltLens`). -/
def toySaltLens2 : SaltLens (Fin 2 → Bool) (Fin 2) Bool where
  get c i := c i
  set c i v := Function.update c i v
  get_set_self c i v := Function.update_self i v c
  get_set_ne c _ _ v h := Function.update_of_ne (Ne.symm h) v c
  set_get c i := Function.update_eq_self i c
  set_set c i v₁ v₂ := Function.update_idem v₁ v₂ c

theorem toySaltLens2_line : LineInv (fun _ : Fin 2 → Bool => saltB1Lens toySaltLens2 0) := fun _ _ => rfl

theorem toySaltLens2_exposes :
    Exposes (fun _ : Fin 2 → Bool => saltB1Lens toySaltLens2 0) (fun c : Fin 2 → Bool => c 0) := by
  unfold Exposes saltB1Lens toySaltLens2
  decide

/-- **Non-vacuity**: a leaf salt read through `saltB1Lens` is a line-invariant, exposing selector; a fixed query is
hit with positive mass and bound `1/2 < 1`; and the budget identity `N·n / d = n·(N / d)` the J budgets use holds at
`N = 2^512`, `d = 2^256`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := LineInv (fun _ : Fin 2 → Bool => saltB1Lens toySaltLens2 0) ∧
    Exposes (fun _ : Fin 2 → Bool => saltB1Lens toySaltLens2 0) (fun c : Fin 2 → Bool => c 0)
  honestAccepts _ :=
    0 < (univ.filter (fun c : Fin 2 → Bool => c 0 = true)).card ∧
      (univ.filter (fun c : Fin 2 → Bool => c 0 = true)).card * Fintype.card Bool ≤ Fintype.card (Fin 2 → Bool) ∧
      Fintype.card (Fin 2 → Bool) < Fintype.card (Fin 2 → Bool) * Fintype.card Bool ∧
      (2 ^ 512 * 3 / 2 ^ 256 : ℕ) = 3 * (2 ^ 512 / 2 ^ 256)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨toySaltLens2_line, toySaltLens2_exposes⟩,
    ⟨by decide, b1_hit_card toySaltLens2_line toySaltLens2_exposes true, by decide,
      mul_div_of_dvd' (by positivity) (pow_dvd_pow 2 (by decide))⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1Witness
