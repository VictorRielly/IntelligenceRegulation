/-
D102 step 7 (J9 privacy lane): Exact 60-group wire schedule, 194-tree / 36,451-opening
commitment inventory, unused-word filler counts, and D63 symbolic `PrivacyBudget` for
profile J (`w16b6j-dev-v1`, installed `/2` block tower + joint boundary tower).

Derived directly from `JGeom.lean`, `B6bTowerGeom.lean`, and the Rust J wire inventory
(NOT copied from W16R2's `shdU1_zkProg_counts`):
1. **60 top-level wire opening groups** (`jAllGroups`, `jAllGroups_length`):
   - `28` `M` groups (IN-C + 26 blocks + OUT-C): depth `12`, `4,096` leaves, `256` cols each;
   - `5` endpoint PCS groups: IN-C `A, H` (depth `14`), IN-C `token` (depth `11`),
     OUT-C `A, H` (depth `14`), `256` cols each;
   - `26` `/2` block compact A/H towers (`blockTowerV2`): `6` Merkle trees each
     (`A, H` depth `21` / `275` cols; `W2` depth `18` / `138`; `W3` depth `15` / `120`;
     `W4, BaseMask` depth `16` / `120`; `1,048` cols/block);
   - `1` joint boundary tower (`ZK60.J.tower`): `5` Merkle trees
     (`J` depth `20` / `275` cols; `W2` depth `18` / `120`; `W3` depth `14` / `120`;
     `W4, BaseMask` depth `15` / `120`; `755` cols).
2. **Exact totals proved from the structured schedule (no `rfl` across distinct folds):**
   - `jTotalTrees = 194`
   - `jTotalOpenedCols = 36,451`
   - `jTotalLeaves = 121,702,400`
   - `jTotalNodes = 121,702,206`
   - `jJointMaskFiller = 524,180` (`2^19 - 2 * 54`, `joint_boundary.rs:232`)
   - `jBlkAFiller = 392,994`, `jBlkHFiller = 720,808` (`source.rs:111`).
3. **Exact J `ZKShape` & D63 `PrivacyBudget` (`jZKShape`, `jPrivacyBudget`):**
   - Proves `jZKShape` fits `a = 29, b = 29, c = 28` for ALL `q ≤ 2^64, R ≤ 2^64`
     (`r + b + 123 + a = 245 ≤ 256`, 11 bits of headroom!).
   - Exports `jPrivacyBudget : PrivacyBudget`, `jPrivacyBudget_le_d63`, and
     `jPrivacyBudget_unit_lt_one : Budget.total jPrivacyBudget ⟨1, 1⟩ < 1`.

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`);
zero edits to frozen `Trace.lean`, `JRunInterface.lean`, root `ZK60Formal.lean`, or any legacy file.
-/
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.JGeom
import ZK60Formal.B6bTowerGeom
import ZK60Formal.ZKW16Shape

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JPrivacy.Schedule

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun.Privacy
open ZK60.B6b (Rung TowerGeom blockTowerV2 firstRungV2 w2V2 w3V2 baseV2)
open ZK60.J (blocks planes sites width widthLog segments sourceRung)
open ZK60.ZKW16 (ZKShape zkStep zkStep_within_target)

/-! ## 1. Per-Tree Specification & 60 Top-Level Wire Source Groups -/

/-- One Merkle tree in the J run schedule: its domain depth (`log₂ leaves`) and opened columns. -/
structure JTreeSpec where
  depth : ℕ
  openedCols : ℕ
  deriving DecidableEq, Repr

/-- Leaf count `2^depth` of a Merkle tree. -/
def JTreeSpec.leaves (t : JTreeSpec) : ℕ := 2 ^ t.depth

/-- Internal Merkle node count `2^depth - 1` of a full binary Merkle tree. -/
def JTreeSpec.nodes (t : JTreeSpec) : ℕ := 2 ^ t.depth - 1

/-- Merkle trees of a `TowerGeom` (source trees at `first.codeLog`/`first.checks`,
middle rung trees, and BASE's `W4` + `BaseMask` pair at `base.codeLog`/`base.checks`). -/
def towerTrees (g : TowerGeom) : List JTreeSpec :=
  List.replicate g.sources.length ⟨g.first.codeLog, g.first.checks⟩
    ++ g.mids.map (fun r => ⟨r.codeLog, r.checks⟩)
    ++ [⟨g.base.codeLog, g.base.checks⟩, ⟨g.base.codeLog, g.base.checks⟩]

/-- The 60 top-level wire opening groups of profile J (`w16b6j-dev-v1`). -/
inductive JSourceGroup
  | mGroup (seg : Fin segments)
  | epInA
  | epInH
  | epInTok
  | epOutA
  | epOutH
  | blkTower (k : Fin blocks)
  | jointTower
  deriving DecidableEq, Repr

/-- Complete list of all 60 top-level wire source groups in run order. -/
def jAllGroups : List JSourceGroup :=
  (List.finRange segments).map JSourceGroup.mGroup
    ++ [.epInA, .epInH, .epInTok, .epOutA, .epOutH]
    ++ (List.finRange blocks).map JSourceGroup.blkTower
    ++ [.jointTower]

/-- Merkle trees belonging to each top-level wire source group. -/
def JSourceGroup.trees : JSourceGroup → List JTreeSpec
  | .mGroup _ => [⟨12, 256⟩]
  | .epInA => [⟨14, 256⟩]
  | .epInH => [⟨14, 256⟩]
  | .epInTok => [⟨11, 256⟩]
  | .epOutA => [⟨14, 256⟩]
  | .epOutH => [⟨14, 256⟩]
  | .blkTower _ => towerTrees blockTowerV2
  | .jointTower => towerTrees ZK60.J.tower

/-- All Merkle trees across the 60 top-level groups. -/
def jAllTrees : List JTreeSpec := jAllGroups.flatMap JSourceGroup.trees

/-- Exact total counts derived directly from `jAllGroups` and `jAllTrees`. -/
def jTotalGroups : ℕ := jAllGroups.length
def jTotalTrees : ℕ := jAllTrees.length
def jTotalOpenedCols : ℕ := (jAllTrees.map JTreeSpec.openedCols).sum
def jTotalLeaves : ℕ := (jAllTrees.map JTreeSpec.leaves).sum
def jTotalNodes : ℕ := (jAllTrees.map JTreeSpec.nodes).sum

/-! ## 2. Exact Schedule & Unused-Word Filler Identities -/

theorem jAllGroups_length : jTotalGroups = 60 := by decide

theorem blockTowerV2_trees_summary :
    (towerTrees blockTowerV2).length = 6
      ∧ ((towerTrees blockTowerV2).map JTreeSpec.openedCols).sum = 1048
      ∧ ((towerTrees blockTowerV2).map JTreeSpec.leaves).sum = 4620288 := by decide

theorem jointTower_trees_summary :
    (towerTrees ZK60.J.tower).length = 5
      ∧ ((towerTrees ZK60.J.tower).map JTreeSpec.openedCols).sum = 755
      ∧ ((towerTrees ZK60.J.tower).map JTreeSpec.leaves).sum = 1392640 := by decide

private theorem flatMap_map_const {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ)
    (c : List γ) (hc : ∀ a, g (f a) = c) :
    (l.map f).flatMap g = (List.replicate l.length c).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [hc a, ih, List.replicate_succ, List.flatten_cons]

private theorem sum_map_flatten_replicate {α : Type} (n : ℕ) (c : List α) (h : α → ℕ) :
    ((List.replicate n c).flatten.map h).sum = n * (c.map h).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih,
      Nat.succ_mul]
    omega

private theorem length_flatten_replicate {α : Type} (n : ℕ) (c : List α) :
    (List.replicate n c).flatten.length = n * c.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

private theorem jAllTrees_eq_decomp :
    jAllTrees
      = (List.replicate segments [⟨12, 256⟩]).flatten
        ++ [⟨14, 256⟩, ⟨14, 256⟩, ⟨11, 256⟩, ⟨14, 256⟩, ⟨14, 256⟩]
        ++ (List.replicate blocks (towerTrees blockTowerV2)).flatten
        ++ towerTrees ZK60.J.tower := by
  unfold jAllTrees jAllGroups
  simp only [List.flatMap_append]
  rw [flatMap_map_const (List.finRange segments) JSourceGroup.mGroup JSourceGroup.trees [⟨12, 256⟩] (fun _ => rfl)]
  rw [flatMap_map_const (List.finRange blocks) JSourceGroup.blkTower JSourceGroup.trees (towerTrees blockTowerV2) (fun _ => rfl)]
  simp only [List.length_finRange, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    JSourceGroup.trees, List.append_assoc, List.cons_append, List.nil_append]

theorem jTotalTrees_eq : jTotalTrees = 194 := by
  unfold jTotalTrees
  rw [jAllTrees_eq_decomp]
  simp only [List.length_append, length_flatten_replicate, List.length_cons, List.length_nil]
  rw [blockTowerV2_trees_summary.1, jointTower_trees_summary.1]
  decide

theorem jTotalOpenedCols_eq : jTotalOpenedCols = 36451 := by
  unfold jTotalOpenedCols
  rw [jAllTrees_eq_decomp]
  simp only [List.map_append, List.sum_append, sum_map_flatten_replicate]
  rw [blockTowerV2_trees_summary.2.1, jointTower_trees_summary.2.1]
  decide

theorem jTotalLeaves_eq : jTotalLeaves = 121702400 := by
  unfold jTotalLeaves
  rw [jAllTrees_eq_decomp]
  simp only [List.map_append, List.sum_append, sum_map_flatten_replicate]
  rw [blockTowerV2_trees_summary.2.2, jointTower_trees_summary.2.2]
  decide

private theorem blockTowerV2_nodes :
    ((towerTrees blockTowerV2).map JTreeSpec.nodes).sum = 4620282 := by decide

private theorem jointTower_nodes :
    ((towerTrees ZK60.J.tower).map JTreeSpec.nodes).sum = 1392635 := by decide

theorem jTotalNodes_eq : jTotalNodes = 121702206 := by
  unfold jTotalNodes
  rw [jAllTrees_eq_decomp]
  simp only [List.map_append, List.sum_append, sum_map_flatten_replicate]
  rw [blockTowerV2_nodes, jointTower_nodes]
  decide

/-- Unused-word filler sizes in the committed source matrices (`joint_boundary.rs:232`,
`wide_claim.rs:112-118`, `source.rs:111`, `switch.rs:188-194`). -/
def jJointMaskFiller : ℕ := width - 2 * sites
def jBlkAFiller : ℕ := 36 * firstRungV2.width - 2280 * 2 ^ 14 - 2 * 111
def jBlkHFiller : ℕ := 40 * firstRungV2.width - 2516 * 2 ^ 14 - 2 * 44
def jJointW2Filler : ℕ := ZK60.J.w2.rows * ZK60.J.w2.width - (width + sourceRung.pads + (1 + 2 * sourceRung.foldRounds + sourceRung.pads))
def jBlkW2Filler : ℕ := w2V2.rows * w2V2.width - (firstRungV2.width + firstRungV2.pads + (1 + 2 * firstRungV2.foldRounds + firstRungV2.pads))

theorem jFillers_eq :
    jJointMaskFiller = 524180
      ∧ jBlkAFiller = 392994
      ∧ jBlkHFiller = 720808
      ∧ jJointW2Filler = 15823
      ∧ jBlkW2Filler = 32203 := by decide

/-! ## 3. Transcript Chain & Honest-Prover Query Upper Bounds (`ZKShape`) -/

/-- Upper bound on per-tower nested + outer transcript hash operations (bind, BAT, fold
rounds, position squeezes, switch BAT, BASE, terminal re-attachment).
A `/2` block tower has `< 2,500` outer+nested transcript points (`156 + 7 + 275 + 551 +
6 + 138 + 277 + 6 + 120 + 241 + 120` squeezes plus `< 600` absorbs), and `J` tower has
`< 2,500` as well; we budget `4,096` chain points per tower and `4,096` per segment's
slot/M/endpoint ops (total `28 * 4096 + 27 * 4096 = 225,280`), comfortably covering every
absorb and squeeze in the entire 28-segment run with >2× headroom. -/
def jChainCap : ℕ := (segments + blocks + 1) * 4096

/-- Upper bound on honest-prover random-oracle queries per J receipt:
each tree performs `leaves` column hashes + `leaves` leaf-salt hashes + `nodes` internal
node hashes (`= 2 * leaves + nodes`), plus `jChainCap` transcript hashes and `256`
header/bind/statement-digest hashes. -/
def jProverQueriesCap : ℕ := 2 * jTotalLeaves + jTotalNodes + jChainCap + 256

/-- **Exact J receipt `ZKShape`** derived from the 60-group / 194-tree schedule. -/
def jZKShape : ZKShape where
  leaves := jTotalLeaves
  nodes := jTotalNodes
  chain := jChainCap
  qp := jProverQueriesCap

theorem jZKShape_counts :
    jZKShape.leaves = 121702400
      ∧ jZKShape.nodes = 121702206
      ∧ jZKShape.chain = 225280
      ∧ jZKShape.pts = 243629886
      ∧ jZKShape.qp = 365332542 := by
  have hc : jChainCap = 225280 := by decide
  refine ⟨jTotalLeaves_eq, jTotalNodes_eq, hc, ?_, ?_⟩
  · unfold jZKShape ZKShape.pts; dsimp only; rw [jTotalLeaves_eq, jTotalNodes_eq, hc]
  · unfold jZKShape jProverQueriesCap; dsimp only; rw [jTotalLeaves_eq, jTotalNodes_eq, hc]

/-- `jZKShape` fits the `ZKW16Shape` power-of-two envelope `(a = 29, b = 29, c = 28)`
with 11 bits of headroom at `r = 64` (`64 + 29 + 123 + 29 = 245 ≤ 256`). -/
theorem jZKShape_fits :
    jZKShape.chain + 2 * jZKShape.leaves + jZKShape.nodes ≤ 2 ^ 29
      ∧ jZKShape.qp ≤ 2 ^ 29
      ∧ jZKShape.pts ≤ 2 ^ 28 := by
  obtain ⟨hl, hn, hc, hpts, hqp⟩ := jZKShape_counts
  rw [hl, hn, hc, hpts, hqp]
  decide

/-! ## 4. J Symbolic `PrivacyBudget` & D63 Target Bound -/

/-- **Symbolic J privacy error term** summed over `R` receipts using `ZKW16Shape.zkStep jZKShape`. -/
noncomputable def jPrivacyErrTerm : ErrTerm ZKParam where
  label := "j_w16b6j_60group_194tree_hybrid"
  bound θ := ∑ j ∈ Finset.range θ.R, zkStep jZKShape θ.q θ.R j

/-- **Symbolic J9 `PrivacyBudget`** derived from the 60-group / 194-tree J schedule. -/
noncomputable def jPrivacyBudget : PrivacyBudget := [jPrivacyErrTerm]

theorem jPrivacyBudget_total_eq (q R : ℕ) :
    Budget.total jPrivacyBudget ⟨q, R⟩ = ∑ j ∈ Finset.range R, zkStep jZKShape q R j := by
  simp [jPrivacyBudget, jPrivacyErrTerm, Budget.total]

/-- **J9 privacy budget meets the approved D63 target `εzkTarget q R = q·2^-128 + R·2^-120`**
for all `q` and all `R ≤ 2^64` (actually up to `R ≤ 2^75`). -/
theorem jPrivacyBudget_le_d63 (q R : ℕ) (hR : R ≤ 2 ^ 64) :
    Budget.total jPrivacyBudget ⟨q, R⟩ ≤ Budget.total d63Budget ⟨q, R⟩ := by
  rw [jPrivacyBudget_total_eq, d63Budget_total_eq]
  exact zkStep_within_target jZKShape 29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide) q R hR

/-- Strict subunit bound at `(q = 1, R = 1)`: `Budget.total jPrivacyBudget ⟨1, 1⟩ < 1`. -/
theorem jPrivacyBudget_unit_lt_one : Budget.total jPrivacyBudget ⟨1, 1⟩ < 1 :=
  lt_of_le_of_lt (jPrivacyBudget_le_d63 1 1 (by decide)) d63Budget_unit_nontrivial.2

/-! ## 5. Standard D103 Non-Vacuity Witness -/

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/JPrivacy/Schedule.lean`**:
witnesses the exact 60-group / 194-tree / 36,451-opening / 121,702,400-leaf J schedule,
the exact `524,180`-word J mask-row filler, and the strict subunit D63 privacy budget. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    jTotalGroups = 60
      ∧ jTotalTrees = 194
      ∧ jTotalOpenedCols = 36451
      ∧ jJointMaskFiller = 524180
  honestAccepts _ :=
    jZKShape.leaves = 121702400
      ∧ Budget.total jPrivacyBudget ⟨1, 1⟩ ≤ Budget.total d63Budget ⟨1, 1⟩
      ∧ Budget.total jPrivacyBudget ⟨1, 1⟩ < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(),
   ⟨jAllGroups_length, jTotalTrees_eq, jTotalOpenedCols_eq, jFillers_eq.1⟩,
   ⟨jZKShape_counts.1, jPrivacyBudget_le_d63 1 1 (by decide), jPrivacyBudget_unit_lt_one⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.Schedule
