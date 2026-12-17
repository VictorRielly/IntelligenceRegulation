/-
Salt-aware hiding interface for Profile J: the receipt rebuilder may read published Merkle salts.

`ShieldProtocolBridge.JVerdictNativeFSWitness` asks that the receipt be a deterministic function `build` of the
Level-1 and Level-2 views alone (`hdecomp_some`). A receipt that opens salted Merkle columns also carries the opened
salts, which are fresh coins outside those views, so that interface cannot describe it. This file restates it with an
extra coin component `Salt` that `build` reads directly, and shows that the zero-knowledge and semantic-hiding
conclusions still follow, at the same leakage function.

**What publishing the salts needs.** `saltPublish_law_eq`: if a view has the same law for two inputs, the pair
(view, salt) has the same law for them, provided the salt is uniform and independent of the view's coins. In this
interface that is `hπ` (the coins project uniformly onto the product `(Level-1 × Level-2) × Salt`) together with the
shape of `hdecomp_some` (the salt enters `build` directly, never through the input). Nothing else is needed; in
particular the leakage function is unchanged, since the salt is not a function of the input and the simulator samples
it itself. Fixtures: `toyPad_saltPublish_law_eq` (a one-time-padded bit published with an independent salt hides the
bit) and `toyPad_correlatedSalt_law_ne` (publishing the pad's own coin as the "salt" reveals the bit), so `hπ` is
load-bearing.

**What is proved.**
* `saltPublish_law_eq`, `saltPublish_hHV`: the general law statements.
* `jNativeTwoLevelSalt_hHV`: the Profile J two-level `hHV` with published salts (from `jNativeTwoLevel_law_eq`).
* `JVerdictNativeFSSaltWitness`: the twin of `JVerdictNativeFSWitness` (same fields, `π` lands in
  `(Level-1 × Level-2) × Salt`, `build` reads the salt; and the tower parameters `rJ restJ rB restB`, which fix the
  tower's challenges, are functions of the oracle values `v`, since the deployed tower draws its challenges from the
  Fiat–Shamir transcript), `jVerdictNativeFSWitness_toSalt` (the old interface is the special case
  `Salt := Unit`, constant challenges), and `jVerdictNativeFSSalt_hHV`,
  `jVerdictNativeFSSalt_zeroKnowledge`, `jVerdictNativeFSSalt_zkL_and_sem_tight`,
  `jVerdictNativeFSSalt_zkL_and_sem_d63`, `jVerdictNativeFSSalt_ideal_and_seeded`, all at `jPublishedLeak R geom`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding

open scoped ENNReal BigOperators
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.HonestShield
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKW16 (FSModel standin standin_spec zkStep zk_within_target_of_shape)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge

/-! ## 1. Publishing independent uniform salts keeps a view's law -/

/-- **Salts beside a hiding view.** If `view x` and `view x'` have the same law over uniform `A`, then the pair
`(view · a, s)` has the same law over uniform `A × S`. -/
theorem saltPublish_law_eq {A S V : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (view view' : A → V)
    (h : (PMF.uniformOfFintype A).map view = (PMF.uniformOfFintype A).map view') :
    (PMF.uniformOfFintype (A × S)).map (fun z => (view z.1, z.2)) =
      (PMF.uniformOfFintype (A × S)).map (fun z => (view' z.1, z.2)) :=
  Privacy.twoLevel_joint_law_eq view view' (fun _ => id) (fun _ => id) h (fun _ => rfl)

/-- **`hHV` with published salts, general form.** Coins project uniformly onto `A × S` (`hπ`); the output is a
deterministic function of the view of the first component and the salt (`hdecomp`); the view's law does not depend on
the input (`hview`). Then the output's law does not depend on the input. -/
theorem saltPublish_hHV {X Coins A S V Out : Type} [Fintype Coins] [Nonempty Coins]
    [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (π : Coins → A × S)
    (hπ : (PMF.uniformOfFintype Coins).map π = PMF.uniformOfFintype (A × S))
    (view : X → A → V)
    (hview : ∀ x x', (PMF.uniformOfFintype A).map (view x) = (PMF.uniformOfFintype A).map (view x'))
    (build : V × S → Out) (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c = build (view x (π c).1, (π c).2))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') := by
  have hrew : ∀ y : X, (PMF.uniformOfFintype Coins).map (outOf y) =
      ((PMF.uniformOfFintype (A × S)).map (fun z => (view y z.1, z.2))).map build := by
    intro y
    have hfun : outOf y = build ∘ (fun z : A × S => (view y z.1, z.2)) ∘ π := by
      funext c
      exact hdecomp y c
    rw [hfun, ← PMF.map_comp, ← PMF.map_comp, hπ]
  rw [hrew x, hrew x', saltPublish_law_eq (view x) (view x') (hview x x')]

/-! ## 2. Profile J two-level `hHV` with published salts -/

/-- **Profile J two-level `hHV` with published salts**: `jNativeTwoLevel_hHV` where the coins project onto
`(Level-1 × Level-2) × Salt` and `build` also reads the salt. -/
theorem jNativeTwoLevelSalt_hHV {X Coins Out Salt : Type} [Fintype Coins] [Nonempty Coins]
    [Fintype Salt] [Nonempty Salt]
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → (JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) × Salt)
    (hπ : (PMF.uniformOfFintype Coins).map π =
      PMF.uniformOfFintype ((JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) × Salt))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JNativeL1Data X E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K X
      (JNativeL1Coins E rJ restJ rB restB) (JNativeL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (build : (JNativeL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s))) × Salt → Out)
    (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c =
      build ((D1.view x (π c).1.1, fun s => (D2 s).view x (π c).1.1 ((π c).1.2 s)), (π c).2))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') :=
  saltPublish_hHV π hπ
    (fun y (z : JNativeL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2) =>
      (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s)))
    (fun y y' => jNativeTwoLevel_law_eq hc D1 D2 y y') build outOf hdecomp x x'

/-! ## 3. The salt-aware verdict-conditioned witness -/

open Classical in
/-- **Salt-aware verdict-conditioned Profile J FS witness with transcript-dependent tower challenges**:
`JVerdictNativeFSWitness` with two changes.
* The Level-1 tower parameters `rJ`, `restJ`, `rB`, `restB` (a tower at one set of challenges: positions, fold
  points, batching draws) are functions of the model `W` and the oracle values `v`, so the views can use the
  challenges the Fiat–Shamir transcript draws from `v`. The coin projection `π` and the views `D1`, `D2`, `build` are
  indexed by the same `v`.
* The coins project uniformly onto `(Level-1 × Level-2) × Salt` (`π`, `hπ`), and the receipt rebuilder `build` reads
  the salt component directly (`hdecomp_some`). `Salt` is the type of the published Merkle salts. -/
structure JVerdictNativeFSSaltWitness {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
    [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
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
  /-- Tower parameters at the challenges drawn from the oracle values `v`. -/
  rJ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → JJointFirstRung
  restJ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → JJointTailChain
  rB : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → Fin blocks → JBlkFirstRung
  restB : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → Fin blocks → JBlkTailChain
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : ShdHostCoeffs shdP_K
  /-- Uniform coin projection onto `(Level-1 × Level-2) × Salt`, at the challenges of `v`. -/
  π : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → Coins →
    (JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v) × ShdL2Coins GF shdP_K L2) × Salt
  hπ : ∀ W v, (PMF.uniformOfFintype Coins).map (π W v) =
    PMF.uniformOfFintype
      ((JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v) × ShdL2Coins GF shdP_K L2) × Salt)
  D1 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) →
    JNativeL1Data (AdmissibleFor R verdict) E ks (rJ W v) (restJ W v) (rB W v) (restB W v)
  D2 : (W : (classifyModelP R).Weights) → (v : Fin (FM W).k → D) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins E (rJ W v) (restJ W v) (rB W v) (restB W v))
      (JNativeL1View E ks (rJ W v) (rB W v))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s)
  /-- The receipt rebuilder, reading the two views and the published salts. -/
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

section SaltWitnessEndpoints

variable {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
  [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
  {Salt : Type} [Fintype Salt] [Nonempty Salt]

/-- **`hHV` from the salt-aware witness**: as `jVerdictNativeFS_hHV`, with `jNativeTwoLevelSalt_hHV` on admissible
inputs. -/
theorem jVerdictNativeFSSalt_hHV (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictNativeFSSaltWitness R P Salt)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) (v : Fin (W.FM wt).k → D) :
    (PMF.uniformOfFintype Coins).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype Coins).map
        (fun c => (W.FM wt).out
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) := by
  let x' := standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)
  have hst : classifySpecP R x' = classifySpecP R x :=
    standin_classifySpecP_eq R P W.hserved wt x
  cases hx : classifySpecP R x with
  | none =>
    have hx' : classifySpecP R x' = none := hst.trans hx
    have hfun : (fun c => (W.FM wt).out x c v) = (fun c => (W.FM wt).out x' c v) :=
      funext fun c => W.hnone wt v x x' hx hx' c
    exact congrArg (PMF.uniformOfFintype Coins).map hfun
  | some verdict =>
    have hx' : classifySpecP R x' = some verdict := hst.trans hx
    exact jNativeTwoLevelSalt_hHV W.E W.L2 (W.rJ wt v) (W.restJ wt v) (W.rB wt v) (W.restB wt v)
      (W.π wt v) (W.hπ wt v) W.ks W.qs W.hc
      (W.D1 wt v verdict) (W.D2 wt v verdict) (W.build wt v verdict)
      (fun y c => (W.FM wt).out y.1 c v)
      (fun y c => W.hdecomp_some wt v verdict y.1 y.2 c)
      ⟨x, hx⟩ ⟨x', hx'⟩

/-- **`ZeroKnowledge` at `jPrivacyBudget` from the salt-aware witness**. -/
theorem jVerdictNativeFSSalt_zeroKnowledge (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JVerdictNativeFSSaltWitness R P Salt) :
    ZeroKnowledge (classifyModelP R) P (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
  have hbase := (zk_within_target_of_shape (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP (jVerdictNativeFSSalt_hHV R P W)
    W.K W.Kc W.KU W.hK W.hKc W.hU W.hrK W.hrKc W.hrKU
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', zkStep jZKShape q R' j) =
      (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rwa [heq] at hbase

/-- **`ZeroKnowledgeL` and `SemanticHidingL` at `jPrivacyBudget`, leakage `jPublishedLeak R geom`**, from the
salt-aware witness. -/
theorem jVerdictNativeFSSalt_zkL_and_sem_tight (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSSaltWitness R P Salt) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q => Budget.total jPrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    jPrivacyBudget (jVerdictNativeFSSalt_zeroKnowledge R P W) (fun _ _ _ _ => le_rfl)

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget`, leakage `jPublishedLeak R geom`**, from the
salt-aware witness. -/
theorem jVerdictNativeFSSalt_zkL_and_sem_d63 (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSSaltWitness R P Salt) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    (jVerdictNativeFSSalt_zeroKnowledge R P W) (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

/-- **Ideal D63 privacy plus the explicit seeded sampler transfer**, from the salt-aware witness. -/
theorem jVerdictNativeFSSalt_ideal_and_seeded {NativeCoins : Type}
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JVerdictNativeFSSaltWitness R P Salt)
    (expand : NativeCoins → Coins) (Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist P expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩)) :
    (ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1)) ∧
    (ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, R'⟩) ∧
      SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Bsamp) ⟨q, 1⟩)) :=
  ⟨jVerdictNativeFSSalt_zkL_and_sem_d63 R geom P hf W,
   j_zkL_with_samplerTransfer P (jPublishedLeak R geom) expand jPrivacyBudget Bsamp hSamp
     (jVerdictNativeFSSalt_zkL_and_sem_tight R geom P hf W).1⟩

end SaltWitnessEndpoints

/-! ## 4. The old interface is a special case -/

/-- `uniformOfFintype` pushed through `a ↦ (a, ())` is uniform on `A × Unit`. -/
theorem map_uniform_pairUnit {A : Type} [Fintype A] [Nonempty A] :
    (PMF.uniformOfFintype A).map (fun a => (a, ())) = PMF.uniformOfFintype (A × Unit) :=
  ZK60.Hiding.map_uniform_equiv (Equiv.prodPUnit A).symm

/-- **Every `JVerdictNativeFSWitness` is a salt-aware witness** with `Salt := Unit` and challenges constant in `v`
(`build` ignores the salt). So the salt-aware interface only weakens the premise. -/
noncomputable def jVerdictNativeFSWitness_toSalt {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
    [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    {R : ClassifyRunPublicP S} {P : Protocol Q D Coins (classifyModelP R)}
    (W : JVerdictNativeFSWitness R P) : JVerdictNativeFSSaltWitness R P Unit where
  hserved := W.hserved
  pOC := W.pOC
  hrun := W.hrun
  hbd := W.hbd
  FM := W.FM
  hP := W.hP
  E := W.E
  L2 := W.L2
  rJ _ _ := W.rJ
  restJ _ _ := W.restJ
  rB _ _ := W.rB
  restB _ _ := W.restB
  ks := W.ks
  qs := W.qs
  hc := W.hc
  π _ _ c := (W.π c, ())
  hπ _ _ := by
    have hcomp : (PMF.uniformOfFintype Coins).map (fun c => (W.π c, ())) =
        ((PMF.uniformOfFintype Coins).map W.π).map (fun a => (a, ())) := by
      rw [PMF.map_comp]
      rfl
    rw [hcomp, W.hπ]
    exact map_uniform_pairUnit
  D1 := W.D1
  D2 := W.D2
  build wt v verdict p := W.build wt v verdict p.1
  hdecomp_some wt v verdict x hx c := W.hdecomp_some wt v verdict x hx c
  hnone := W.hnone
  K := W.K
  Kc := W.Kc
  KU := W.KU
  hK := W.hK
  hKc := W.hKc
  hU := W.hU
  hrK := W.hrK
  hrKc := W.hrKc
  hrKU := W.hrKU

/-! ## 5. Fixtures: an independent salt keeps the law, a correlated one does not -/

/-- A one-time pad: the input bit masked by the coin. -/
def toyPad (x a : Bool) : Bool := xor x a

/-- The pad's law does not depend on the input bit. -/
theorem toyPad_law_eq (x x' : Bool) :
    (PMF.uniformOfFintype Bool).map (toyPad x) = (PMF.uniformOfFintype Bool).map (toyPad x') := by
  have hx : ∀ y : Bool, (PMF.uniformOfFintype Bool).map (toyPad y) = PMF.uniformOfFintype Bool := by
    intro y
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases y <;> cases b <;> simp [toyPad, PMF.uniformOfFintype_apply]
  rw [hx x, hx x']

/-- **Fixture (independent salt).** The padded bit published together with an independent uniform salt has the same
law for both inputs (`saltPublish_hHV` with `π := id`). -/
theorem toyPad_saltPublish_law_eq :
    (PMF.uniformOfFintype (Bool × Bool)).map (fun c => (toyPad true c.1, c.2)) =
      (PMF.uniformOfFintype (Bool × Bool)).map (fun c => (toyPad false c.1, c.2)) :=
  saltPublish_hHV (X := Bool) (Coins := Bool × Bool) (A := Bool) (S := Bool) id (PMF.map_id _)
    toyPad toyPad_law_eq id (fun y c => (toyPad y c.1, c.2)) (fun _ _ => rfl) true false

/-- **Failure fixture (correlated salt).** Publishing the pad's own coin as the salt reveals the input: the two laws
differ at `(true, false)`, which has probability `1/2` for input `true` and `0` for input `false`. So the
independence premise `hπ` cannot be dropped. -/
theorem toyPad_correlatedSalt_law_ne :
    (PMF.uniformOfFintype Bool).map (fun a => (toyPad true a, a)) ≠
      (PMF.uniformOfFintype Bool).map (fun a => (toyPad false a, a)) := by
  intro h
  have h1 := congrArg (fun p : PMF (Bool × Bool) => p (true, false)) h
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, toyPad] at h1
  simp [PMF.uniformOfFintype_apply] at h1

/-- The correlated pair puts mass `1/2` on `(true, false)` for input `true` (the bad event has positive
probability). -/
theorem toyPad_correlatedSalt_mass :
    (PMF.uniformOfFintype Bool).map (fun a => (toyPad true a, a)) (true, false) = 2⁻¹ := by
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, toyPad]
  simp [PMF.uniformOfFintype_apply]

/-! ## 6. Non-vacuity -/

/-- The general statement `saltPublish_hHV` applies to the pad (independent salt) and gives equal laws; publishing
the pad's coin instead gives different laws (the conclusion discriminates). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true ∧ ∀ x x' : Bool,
    (PMF.uniformOfFintype Bool).map (toyPad x) = (PMF.uniformOfFintype Bool).map (toyPad x')
  honestAccepts _ :=
    ((PMF.uniformOfFintype (Bool × Bool)).map (fun c => (toyPad true c.1, c.2)) =
      (PMF.uniformOfFintype (Bool × Bool)).map (fun c => (toyPad false c.1, c.2))) ∧
    (PMF.uniformOfFintype Bool).map (fun a => (toyPad true a, a)) ≠
      (PMF.uniformOfFintype Bool).map (fun a => (toyPad false a, a))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, toyPad_law_eq⟩, toyPad_saltPublish_law_eq, toyPad_correlatedSalt_law_ne⟩

end ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding
