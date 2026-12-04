/-
D102 step 7 (J9 privacy lane): Master privacy adapter for profile J (`w16b6j-dev-v1`,
installed `/2` block towers + 54-site joint boundary tower) over the frozen
`Lib/SegmentRun/Trace.lean`, `Lib/SegmentRun/JRunInterface.lean`, and
`Lib/SegmentRun/Privacy.lean` seams.

Architecture (four disjoint, acyclic modules under `Lib/SegmentRun/`):
1. `JPrivacy/Leakage.lean`: D45(1)/D41 completed-statement leakage (`JChunkGeom`,
   `ChunkRef::derive`, 38-key `zk60-classify-run/3` inventory, `JPublishedLeak`,
   `jCompletedReceipt`, `IsComplete28Trace`, explicit out-of-scope streaming/CLI/timing limits).
2. `JPrivacy/Schedule.lean`: exact 60-group / 194-tree / 36,451-opening / 121,702,400-leaf
   J commitment schedule (`jZKShape`), unused-word filler counts (`524,180` on J's mask row,
   `392,994`/`720,808` on block A/H), and symbolic `jPrivacyBudget ≤ d63Budget` (11 bits of
   headroom at `q, R ≤ 2^64`).
3. `JPrivacy/TowerView.lean`: constructive ideal-coin joint view laws (`packWithFiller`,
   `compactTerminals_coinShift`, `compactTerminals_stageShift`, `jBoundaryTower_joint_law_eq`
   via `jointTower_hidesAll`, `jBlockTowerV2_joint_law_eq` via `blockTowerV2_hidesAll`,
   `jAll26Blocks_and_Joint_joint_law_eq` via `Privacy.pi_joint_law_eq 26`, plus discriminating
   `cm = 0` negative control).
4. `JPrivacy.lean` (this file):
   - Two-level constructive `hHV` (`j_twoLevel_hHV_of_decomp`) routing `(Level 1 × (Fin 28 → Level 2))`
     through `Privacy.twoLevel_pi_law_eq 28` (zero unproved marginal-implies-joint assumption).
   - `JRunFSWitness`: structured per-receipt witness on J's exact `jZKShape` (NO end-to-end
     `ZeroKnowledge` or `hzk` field — only concrete `FSModel`, query-bounded `pOC`, rate bounds
     within `jZKShape`, and the two-level view decomposition).
   - Master theorems: `j_zeroKnowledge_of_witness`, `j_zkL_and_sem_tight`, `j_zkL_and_sem_d63`
     (targeting explicit D45(1)/D41 `jPublishedLeak R geom`), and transparent seeded-coin
     transfer `j_zkL_and_sem_coinExpander` (explicit `CoinExpanderIndist` premise + numerical
     loss bound; no OS-RNG attestation claimed).

Scope note: this first J9 pin establishes the complete J9 privacy framework and exact
schedule/leakage/tower-hiding reductions above frozen `JRunInterface.lean` (`9294310c`);
constructing the concrete `JRunFSWitness` for the installed 28-segment J8 producer follows
once Sol pins the complete J8 honest prover (`JHonest.lean`).

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`);
zero edits to frozen `Trace.lean`, `JRunInterface.lean`, `Privacy.lean`, root
`ZK60Formal.lean`, or any legacy file.
-/
import ZK60Formal.Lib.SegmentRun.JRunInterface
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.Lib.SegmentRun.JPrivacy.Leakage
import ZK60Formal.Lib.SegmentRun.JPrivacy.Schedule
import ZK60Formal.Lib.SegmentRun.JPrivacy.TowerView
import ZK60Formal.ZKW16Shape

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JPrivacy

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JRunInterface
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.ProtocolClassify.RunShapeP (classifyLeakP)
open ZK60.Block (BlockShape)
open ZK60.ZKW16 (FSModel standin zkStep zk_within_target_of_shape)
open ZK60.D76 (LeaksAtMost)
open ZK60.J (segments sites blocks)

/-! ## 1. Constructive Two-Level Joint View `hHV` (Level 1 × 28 Conditional Level-2 Segments) -/

section TwoLevelHHV

/-- **Constructive two-level joint-view law over J's 28 segments** (`Level 1` = 5 endpoint
PCS openings + 1 joint boundary tower `J` + 26 `/2` block towers + unused-word fillers;
`Level 2` = `Fin 28`-indexed conditionally independent per-segment CFS masked sumchecks &
`M` openings), routed directly through `Privacy.twoLevel_pi_law_eq` (zero unproved
marginal-implies-joint assumption). -/
theorem j_twoLevel_hHV_of_decomp {X C₁ V₁ Out : Type} {C₂ V₂ : Fin segments → Type}
    [Fintype C₁] [Nonempty C₁]
    [∀ s, Fintype (C₂ s)] [∀ s, Nonempty (C₂ s)]
    (v₁ : X → C₁ → V₁)
    (v₂ : (s : Fin segments) → X → V₁ → C₂ s → V₂ s)
    (rc : V₁ × ((s : Fin segments) → V₂ s) → Out)
    (x x' : X)
    (h₁ : (PMF.uniformOfFintype C₁).map (v₁ x) = (PMF.uniformOfFintype C₁).map (v₁ x'))
    (h₂ : ∀ (y : V₁) (s : Fin segments),
      (PMF.uniformOfFintype (C₂ s)).map (v₂ s x y)
        = (PMF.uniformOfFintype (C₂ s)).map (v₂ s x' y)) :
    (PMF.uniformOfFintype (C₁ × ((s : Fin segments) → C₂ s))).map
        (fun c => rc (v₁ x c.1, fun s => v₂ s x (v₁ x c.1) (c.2 s)))
      = (PMF.uniformOfFintype (C₁ × ((s : Fin segments) → C₂ s))).map
        (fun c => rc (v₁ x' c.1, fun s => v₂ s x' (v₁ x' c.1) (c.2 s))) :=
  Privacy.twoLevel_pi_law_eq segments (v₁ x) (v₁ x') (fun s => v₂ s x) (fun s => v₂ s x')
    (fun y w => rc (y, w)) h₁ h₂

end TwoLevelHHV

/-! ## 2. Structured J9 Per-Receipt Witness (No End-to-End `hzk` Field) -/

open Classical in
/-- **Structured J9 per-receipt witness** for a J protocol `P` over `classifyModelP R` and
`jZKShape` (`194` trees, `121,702,400` leaves, `jProverQueriesCap = 365,332,542` queries).
Carries ONLY the concrete `FSModel` correspondence, query-bounded prover `pOC`, rate bounds
within `jZKShape.{δprog, εcoll, δhid}`, and the constructive two-level view decomposition
(NO `ZeroKnowledge` or `hzk` assumption). -/
structure JRunFSWitness {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
    [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R)) where
  /-- Query-bounded oracle computation implementing `P.prove`. -/
  pOC : (classifyModelP R).Weights → (S.Tok → ℕ) → Coins → OC Q D (P.Stmt × P.Receipt)
  hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  /-- Fiat–Shamir receipt model matching `P.prove`. -/
  FM : (classifyModelP R).Weights → FSModel Q D (S.Tok → ℕ) Coins (P.Stmt × P.Receipt)
  hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c
  /-- Two-level coin split `(C₁ × (Fin 28 → C₂ s))` matching `Coins` via an equivalence. -/
  C₁ : Type
  [finC₁ : Fintype C₁]
  [neC₁ : Nonempty C₁]
  C₂ : Fin segments → Type
  [finC₂ : ∀ s, Fintype (C₂ s)]
  [neC₂ : ∀ s, Nonempty (C₂ s)]
  coinEquiv : (C₁ × ((s : Fin segments) → C₂ s)) ≃ Coins
  /-- Level-1 view (endpoint PCS + J boundary tower + 26 `/2` block towers + fillers) and
  Level-2 per-segment views (28 CFS masked sumchecks + `M` openings). -/
  V₁ : Type
  V₂ : Fin segments → Type
  v₁ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) → (S.Tok → ℕ) → C₁ → V₁
  v₂ : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) →
    (s : Fin segments) → (S.Tok → ℕ) → V₁ → C₂ s → V₂ s
  rc : (W : (classifyModelP R).Weights) → (Fin (FM W).k → D) →
    V₁ × ((s : Fin segments) → V₂ s) → P.Stmt × P.Receipt
  /-- Exact receipt reconstruction under `coinEquiv` for every input `x` and challenge vector `v`. -/
  hdecomp : ∀ W x v c,
    (FM W).out x (coinEquiv c) v
      = rc W v (v₁ W v x c.1, fun s => v₂ W v s x (v₁ W v x c.1) (c.2 s))
  /-- Level-1 marginal hiding between `x` and its stand-in (discharged by `TowerView` + endpoint PCS). -/
  hL1 : ∀ W x v,
    @PMF.map C₁ V₁ (v₁ W v x) (@PMF.uniformOfFintype C₁ finC₁ neC₁)
      = @PMF.map C₁ V₁
          (v₁ W v (standin P W ((classifyModelP R).publicPart ((classifyModelP R).forward W x), P.leak x)))
          (@PMF.uniformOfFintype C₁ finC₁ neC₁)
  /-- Level-2 conditional hiding per segment `s : Fin 28` given Level-1 view `y`. -/
  hL2 : ∀ W x v (y : V₁) (s : Fin segments),
    @PMF.map (C₂ s) (V₂ s) (v₂ W v s x y) (@PMF.uniformOfFintype (C₂ s) (finC₂ s) (neC₂ s))
      = @PMF.map (C₂ s) (V₂ s)
          (v₂ W v s (standin P W ((classifyModelP R).publicPart ((classifyModelP R).forward W x), P.leak x)) y)
          (@PMF.uniformOfFintype (C₂ s) (finC₂ s) (neC₂ s))
  /-- Per-receipt programmed-point, collision, and hidden-leaf counts within `jZKShape`. -/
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

/-! ## 3. Master J9 `ZeroKnowledge`, `ZeroKnowledgeL`, `SemanticHidingL`, and Seeded Transfer -/

section MasterEndpoints

variable {S : BlockShape} {Q D Coins : Type} [DecidableEq Q]
  [Fintype Q] [Fintype D] [Nonempty D] [Inhabited D]
  [Fintype Coins] [Nonempty Coins] [Inhabited Coins]

/-- Pushing `PMF.uniformOfFintype` along a bijection `e : A ≃ B` gives `PMF.uniformOfFintype B`. -/
private theorem uniform_map_equiv {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ hne
    exact ite_eq_right (fun h => hne (e.symm_apply_eq.mpr h).symm)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Constructive `hHV` derived from `JRunFSWitness`** via `j_twoLevel_hHV_of_decomp`. -/
theorem j_hHV_of_witness (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JRunFSWitness R P)
    (wt : (classifyModelP R).Weights) (x : S.Tok → ℕ) (v : Fin (W.FM wt).k → D) :
    (PMF.uniformOfFintype Coins).map (fun c => (W.FM wt).out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => (W.FM wt).out
            (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) := by
  let _ := W.finC₁
  let _ := W.neC₁
  let _ := W.finC₂
  let _ := W.neC₂
  rw [← uniform_map_equiv W.coinEquiv, PMF.map_comp, PMF.map_comp]
  have hL : (fun c => (W.FM wt).out x (W.coinEquiv c) v)
      = (fun c => W.rc wt v (W.v₁ wt v x c.1, fun s => W.v₂ wt v s x (W.v₁ wt v x c.1) (c.2 s))) :=
    funext (W.hdecomp wt x v)
  have hR : (fun c => (W.FM wt).out
        (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x))
        (W.coinEquiv c) v)
      = (fun c => W.rc wt v (W.v₁ wt v
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c.1,
        fun s => W.v₂ wt v s
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x))
          (W.v₁ wt v
            (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c.1)
          (c.2 s))) :=
    funext (W.hdecomp wt _ v)
  change (PMF.uniformOfFintype _).map (fun c => (W.FM wt).out x (W.coinEquiv c) v)
      = (PMF.uniformOfFintype _).map (fun c => (W.FM wt).out _ (W.coinEquiv c) v)
  rw [hL, hR]
  exact j_twoLevel_hHV_of_decomp (W.v₁ wt v) (W.v₂ wt v) (W.rc wt v) x _
    (W.hL1 wt x v) (W.hL2 wt x v)

/-- **Master J9 `ZeroKnowledge` at the exact tighter `jPrivacyBudget`** (derived constructively
from `JRunFSWitness` via `ZKW16Shape.zk_within_target_of_shape jZKShape`, with ZERO open `hzk`). -/
theorem j_zeroKnowledge_of_witness (R : ClassifyRunPublicP S)
    (P : Protocol Q D Coins (classifyModelP R))
    (W : JRunFSWitness R P) :
    ZeroKnowledge (classifyModelP R) P (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
  have hbase := (zk_within_target_of_shape (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP (j_hHV_of_witness R P W)
    W.K W.Kc W.KU W.hK W.hKc W.hU W.hrK W.hrKc W.hrKU
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', zkStep jZKShape q R' j)
      = (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rwa [heq] at hbase

/-- **Master J9 `ZeroKnowledgeL` and `SemanticHidingL` at `jPrivacyBudget`** with explicit
D45(1)/D41 `jPublishedLeak R geom` (at fixed public parameters `R, geom`). -/
theorem j_zkL_and_sem_tight (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JRunFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩)
      ∧ SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom)
        (fun q => Budget.total jPrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    jPrivacyBudget (j_zeroKnowledge_of_witness R P W) (fun _ _ _ _ => le_rfl)

/-- **Master J9 `ZeroKnowledgeL` and `SemanticHidingL` at the approved D63 target
`εzkTarget q R = q·2^-128 + R·2^-120`** with explicit D45(1)/D41 `jPublishedLeak R geom`. -/
theorem j_zkL_and_sem_d63 (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JRunFSWitness R P) :
    ZeroKnowledgeL (classifyModelP R) P (jPublishedLeak R geom) εzkTarget
      ∧ SemanticHidingL (classifyModelP R) P (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P hf)
    (j_zeroKnowledge_of_witness R P W) (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

/-- **Separate transparent seeded-coin transfer for J9** via
`Privacy.zeroKnowledgeL_coinExpander_transfer`: retains the explicit query/request-bounded
`CoinExpanderIndist` premise and numerical budget `Brng` (no OS-RNG attestation or separate
polynomial-time bound is claimed). -/
theorem j_zkL_and_sem_coinExpander {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hf : LeaksAtMost P (classifyLeakP R))
    (W : JRunFSWitness R P)
    (expand : Seed → Coins) (Brng : PrivacyBudget)
    (hRng : CoinExpanderIndist P expand (fun q R' => Budget.total Brng ⟨q, R'⟩)) :
    ZeroKnowledgeL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q R' => Budget.total (jPrivacyBudget ++ Brng) ⟨q, R'⟩)
      ∧ SemanticHidingL (classifyModelP R) (protocolMapCoins P expand) (jPublishedLeak R geom)
        (fun q => Budget.total (jPrivacyBudget ++ Brng) ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_coinExpander_transfer (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom) expand jPrivacyBudget Brng hRng
    (j_zkL_and_sem_tight R geom P hf W).1

end MasterEndpoints

/-! ## 4. Standard D103 Non-Vacuity Witness Combining All Three J9 Submodules -/

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/JPrivacy.lean`**:
combines the three J9 submodule witnesses (D45(1)/D41 38-key leakage + abort suppression,
60-group / 194-tree / 36,451-col / subunit D63 budget, and filler-transport + whole-tower
hiding + `cm = 0` discriminating negative control). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    jTotalGroups = 60
      ∧ jTotalTrees = 194
      ∧ jTotalOpenedCols = 36451
      ∧ jStatementTopKeys.length = 38
      ∧ jJointMaskFiller = 524180
  honestAccepts _ :=
    Budget.total jPrivacyBudget ⟨1, 1⟩ ≤ Budget.total d63Budget ⟨1, 1⟩
      ∧ Budget.total jPrivacyBudget ⟨1, 1⟩ < 1
      ∧ Nonempty (NonVacuityWitness Leakage.nonVacuitySpec)
      ∧ Nonempty (NonVacuityWitness Schedule.nonVacuitySpec)
      ∧ Nonempty (NonVacuityWitness TowerView.nonVacuitySpec)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(),
   ⟨jAllGroups_length, jTotalTrees_eq, jTotalOpenedCols_eq, jStatementKeys_counts.1, jFillers_eq.1⟩,
   ⟨jPrivacyBudget_le_d63 1 1 (by decide), jPrivacyBudget_unit_lt_one,
    ⟨Leakage.nonVacuity⟩, ⟨Schedule.nonVacuity⟩, ⟨TowerView.nonVacuity⟩⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy
