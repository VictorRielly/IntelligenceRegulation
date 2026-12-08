/-
Order b2 of the J8 lane record (FINDING 12 ruling (a)): **honest leaf-rule commitments as consistent trees, and the
retained group writer's totality on them** (twins of `HonestTreeBridge` and `HonestGroups` at any leaf rule).

1. `lvlR`: the honest leaf-rule tree's level digests (level `0`: `LeafRuleProver.leafAtR lr`). `treeRoot_lvlR`,
   `treePath_lvlR`: `rootOfR lr` and `pathOfR lr` read these levels.
2. **`honestTreeR`**: a witness table whose columns are canonical and of the group's row count is a
   `TowerPackR.ConsistentTreeR lr` with `colOf j = (j, T.cols j, T.salts j, pathOfR lr j)`, the column the leaf-rule
   openers emit; `rootOfR_eq_treeOfR`: its top is the leaf-rule root.
3. **`groupPack_totalR`**: the rule-`lr` retained group writer (`LeafRuleRun.groupPackR lr`) succeeds on the clear
   words followed by the native columns of a consistent tree at in-range positions (`TowerPackR2.pack_totalR`).
4. `GroupRetainedR`, `bOpenR_columns`, `bMaskR_columns`, **`groupRetained_maskFromR`**, **`groupRetained_pcsFromR`**: a
   successful leaf-rule `M` / table opening is a retained group.

No honest opening goes through `checkOpening`. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-leaf table at the
v2 leaf rule is a consistent tree whose top is its leaf-rule root and whose column `1` carries the table's column `1`;
failure control: the leaf-rule writer refuses a group whose native extent is wrong (`groupPackR` on an empty input
for a nonempty group).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR2
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLawsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestGroups

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InTreeRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.HonestOpen (Table MTable mTab mCol)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (leafAtR rootOfR pathOfR pcsProveR maskProveR bOpenR bMaskR
  pcsFromR maskFromR packR expandR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupPackR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR col_path_sibR foldPath_treeOfR native_length_eqR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (pack_totalR)
open ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge (xor_one_eq)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private jOutColumnsLimit_depth from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-! ## 1. The honest leaf-rule tree's levels -/

section Levels

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (T : Table)

/-- The honest leaf-rule tree's digest at level `l`, position `p` (level `0`: the leaf-rule leaves). -/
def lvlR : ℕ → ℕ → Dig
  | 0, p => leafAtR lr H tag T p
  | l + 1, p => hashPair H tag (lvlR l (2 * p)) (lvlR l (2 * p + 1))

theorem lvlR_succ_fun (l : ℕ) :
    (fun i => H ((merkleEnc tag).nodeQ (lvlR lr H tag T l (2 * i)) (lvlR lr H tag T l (2 * i + 1)))) =
      lvlR lr H tag T (l + 1) :=
  rfl

theorem treeRoot_lvlR : ∀ (h l : ℕ),
    ZK60.Complete.treeRoot (merkleEnc tag) H h (lvlR lr H tag T l) = lvlR lr H tag T (l + h) 0
  | 0, _ => rfl
  | h + 1, l => by
    rw [ZK60.Complete.treeRoot, lvlR_succ_fun, treeRoot_lvlR h (l + 1), Nat.add_right_comm, Nat.add_assoc]

theorem treePath_lvlR : ∀ (h l j : ℕ), ZK60.Complete.treePath (merkleEnc tag) H h (lvlR lr H tag T l) j =
    (List.range h).map (fun m => lvlR lr H tag T (l + m) ((j / 2 ^ m) ^^^ 1))
  | 0, _, _ => rfl
  | h + 1, l, j => by
    rw [ZK60.Complete.treePath, lvlR_succ_fun, treePath_lvlR h (l + 1) (j / 2), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    · rw [pow_zero, Nat.div_one, Nat.add_zero, xor_one_eq]
      split <;> rfl
    · apply List.map_congr_left
      intro m _
      show lvlR lr H tag T (l + 1 + m) ((j / 2 / 2 ^ m) ^^^ 1) = lvlR lr H tag T (l + (m + 1)) ((j / 2 ^ (m + 1)) ^^^ 1)
      rw [Nat.div_div_eq_div_mul, pow_succ', show l + 1 + m = l + (m + 1) by omega]

theorem rootOfR_eq_lvl (depth : ℕ) : rootOfR lr H tag depth T = lvlR lr H tag T depth 0 := by
  unfold rootOfR
  rw [show leafAtR lr H tag T = lvlR lr H tag T 0 from rfl, treeRoot_lvlR, Nat.zero_add]

theorem pathOfR_eq_lvl (depth j : ℕ) :
    pathOfR lr H tag depth T j = (List.range depth).map (fun m => lvlR lr H tag T m ((j / 2 ^ m) ^^^ 1)) := by
  unfold pathOfR
  rw [show leafAtR lr H tag T = lvlR lr H tag T 0 from rfl, treePath_lvlR]
  simp only [Nat.zero_add]

end Levels

/-! ## 2. The honest leaf-rule commitment is a consistent tree -/

/-- The column the leaf-rule openers emit at index `j`. -/
def honestColR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (depth : ℕ) (T : Table) (j : ℕ) : Column :=
  ⟨j, T.cols j, T.salts j, pathOfR lr H tag depth T j⟩

/-- **An honest leaf-rule commitment is a consistent tree** for a group whose depth is the tree's, when the table's
columns are canonical and have the group's row count (DATA facts on the witness table). -/
def honestTreeR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (T : Table) (D : Columns)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = D.rows) :
    ConsistentTreeR lr H tag D where
  colOf := honestColR lr H tag D.depth T
  treeOf := lvlR lr H tag T
  col_j _ _ := rfl
  col_canon i _ := hcan i
  col_rows i _ := hrows i
  col_path i _ := pathOfR_eq_lvl lr H tag T D.depth i
  leaf_eq _ _ := rfl
  parent_eq _ _ _ _ := rfl

/-- The consistent tree's top is the leaf-rule root. -/
theorem rootOfR_eq_treeOfR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (T : Table) (D : Columns)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = D.rows) :
    rootOfR lr H tag D.depth T = (honestTreeR lr H tag T D hcan hrows).treeOf D.depth 0 :=
  rootOfR_eq_lvl lr H tag T D.depth

/-! ## 3. The rule-`lr` retained group writer on a consistent tree -/

private theorem jTake_app (n : ℕ) (l r : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n (l ++ r) = .ok (l, r) := by
  subst h
  unfold ZK60.J.Run.jTake
  rw [ite_eq_left (by simp), List.take_left' rfl, List.drop_left' rfl]

/-- **`groupPackR lr` is total on a consistent leaf-rule tree.** -/
theorem groupPack_totalR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (d : InWire.Group) (lim : ℕ)
    (hLim : InWire.groupBound d = .ok lim) (hLim32 : lim < 2 ^ 32)
    (T : ConsistentTreeR lr H tag d.columns) (positions : List ℕ) (hLen : positions.length = d.columns.count)
    (hB : ∀ j ∈ positions, j < 2 ^ d.columns.depth) (clear : List UInt8) (hClr : clear.length = d.clear) :
    ∃ compact, compact.length ≤ lim ∧
      groupPackR lr H tag d (clear ++ (positions.map T.colOf).flatMap encColumn) =
        .ok (clear ++ leBytes 4 compact.length ++ compact) := by
  have hLim' : OutWire.jOutColumnsLimit d.columns.count d.columns.rows d.columns.depth = .ok lim := hLim
  have hd64 := jOutColumnsLimit_depth d.columns.count d.columns.rows d.columns.depth lim hLim'
  obtain ⟨hCountPos, hLimEq⟩ := jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth lim hLim'
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eqR T positions hB, hLen, hLimEq]
  obtain ⟨compact, hPack, hCmpLe, -⟩ := pack_totalR T positions hLim' hLen hB
  have hCmp32 : ¬ (2 ^ 32 ≤ compact.length) := by omega
  obtain ⟨j0, rest, hpos⟩ : ∃ j0 rest, positions = j0 :: rest := by
    cases positions with
    | nil => simp at hLen; omega
    | cons j0 rest => exact ⟨j0, rest, rfl⟩
  have hj0 : j0 < 2 ^ d.columns.depth := hB j0 (by rw [hpos]; exact List.mem_cons_self)
  have hpathLen : (T.colOf j0).path.length = d.columns.depth := by
    rw [T.col_path j0 hj0, List.length_map, List.length_range]
  have hRd : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth
      ((positions.map T.colOf).flatMap encColumn) =
      .ok (T.colOf j0, (rest.map T.colOf).flatMap encColumn) := by
    rw [hpos, List.map_cons, List.flatMap_cons]
    exact rdColumn_enc _ _ _ (T.colOf j0) (T.col_canon j0 hj0) (by rw [T.col_j j0 hj0]; exact hj0) hd64
      (T.col_rows j0 hj0) hpathLen _
  have hRoot : foldPath H tag (colLeafR lr H tag (T.colOf j0).col (T.colOf j0).salt)
      (T.colOf j0).j (T.colOf j0).path = T.treeOf d.columns.depth 0 := by
    have hleaf : colLeafR lr H tag (T.colOf j0).col (T.colOf j0).salt = T.treeOf 0 j0 := (T.leaf_eq j0 hj0).symm
    rw [hleaf, T.col_j j0 hj0, col_path_sibR T j0 hj0, foldPath_treeOfR T j0 hj0]
  refine ⟨compact, hCmpLe, ?_⟩
  unfold groupPackR
  rw [hLim]
  dsimp only [Bind.bind, Except.bind]
  rw [jTake_app d.clear clear _ hClr]
  dsimp only
  rw [ite_eq_right (by rw [hNatLen]; exact not_not.mpr rfl), hRd]
  dsimp only
  rw [hRoot, hPack]
  dsimp only
  rw [ite_eq_right hCmp32]
  rfl

/-! ## 4. The leaf-rule openers' output is retained -/

/-- **One retained group's opening columns are a consistent leaf-rule tree's** (twin of
`InEncodeTotal.GroupRetained`). -/
def GroupRetainedR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column) :
    Prop :=
  ∃ (d : InWire.Group) (lim : ℕ) (T : ConsistentTreeR lr H tag d.columns) (positions : List ℕ),
    InWire.groupAt g i = some d ∧ InWire.groupBound d = .ok lim ∧ lim < 2 ^ 32 ∧
    positions.length = d.columns.count ∧ (∀ j ∈ positions, j < 2 ^ d.columns.depth) ∧
    cols = positions.map T.colOf

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-- The honest leaf-rule table opening's columns are `honestColR` at `nQ` positions below `2^depth`. -/
theorem bOpenR_columns (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (T : Table)
    (cs : List Block.ZClaim) (t : Tr) :
    ∃ idx : List ℕ, idx.length = prm.nQ ∧ (∀ x ∈ idx, x < 2 ^ depth) ∧
      (bOpenR lr H tag prm depth T cs t).1.columns = idx.map (honestColR lr H tag depth T) := by
  obtain ⟨idx, t3, -, hl, hlt, -, hop⟩ := OpenRJ.pcsProveR_eq lr H tag prm depth hnn hnQ T (cs.map toZClaim) t
  refine ⟨idx, hl, fun x hx => hnn ▸ hlt x hx, ?_⟩
  show (ZK60.HonestOpen.ofOZ (pcsProveR lr H tag prm depth T (cs.map toZClaim) t).1).columns = _
  rw [hop]
  simp only [ZK60.HonestOpen.ofOZ, List.map_map]
  rfl

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The honest leaf-rule `M` opening's columns are `honestColR` of the mask table at `256` positions below `2^12`. -/
theorem bMaskR_columns (M : MTable) (S : ℕ) (fs : List Block.MaskFunctional) (t : Tr) :
    ∃ idx : List ℕ, idx.length = mQ ∧ (∀ x ∈ idx, x < 2 ^ 12) ∧
      (bMaskR lr H tag U hbij M S fs t).1.columns =
        idx.map (honestColR lr H tag 12 (mTab S (cosetPt (rootFp 12)) M)) := by
  obtain ⟨idx, t3, hl, hlt, -, hop⟩ := OpenRJ.maskProveR_eq lr H tag U hbij (rootFp 9) (rootFp 12)
    M S (fs.map toMF) t
  refine ⟨idx, hl, fun x hx => lt_of_lt_of_eq (hlt x hx) (by decide), ?_⟩
  rw [OpenerLawsRJ.bMaskR_fst, hop]
  simp only [ZK60.HonestOpen.ofMO, List.map_map]
  rfl

/-- **A successful `maskFromR lr` is a retained group** (twin of `HonestGroups.groupRetained_maskFrom`). -/
theorem groupRetained_maskFromR (G : StageGeom) (i : ℕ) (d : InWire.Group) (lim : ℕ) (S : ℕ) (M : MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) (m : Block.MaskOpening)
    (hgi : InWire.groupAt G i = some d) (hb : InWire.groupBound d = .ok lim) (hb32 : lim < 2 ^ 32)
    (hcount : d.columns.count = mQ) (hrows : d.columns.rows = 2 * S + 4) (hdepth : d.columns.depth = 12)
    (h : maskFromR lr H tag U hbij S M root fs t = .ok m) :
    GroupRetainedR lr H tag G i m.columns := by
  obtain ⟨-, rfl⟩ := OpenerLawsRJ.maskFromR_okJ lr H tag U hbij S M root fs t m h
  obtain ⟨idx, hl, hlt, hcols⟩ := bMaskR_columns lr H tag U hbij M S fs t
  refine ⟨d, lim, honestTreeR lr H tag (mTab S (cosetPt (rootFp 12)) M) d.columns
      (fun j => ZK60.HonestOpen.mCol_canon S _ M j) (fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm),
    idx, hgi, hb, hb32, by rw [hl, hcount], ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestColR lr H tag 12 _) idx = List.map (honestColR lr H tag d.columns.depth _) idx
    rw [hdepth]

end Mask

/-- **A successful `pcsFromR lr` is a retained group** (twin of `HonestGroups.groupRetained_pcsFrom`). -/
theorem groupRetained_pcsFromR (G : StageGeom) (i : ℕ) (d : InWire.Group) (lim : ℕ)
    (g : OpeningBackends.CommitShape) (T : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = d.columns.rows)
    (hgi : InWire.groupAt G i = some d) (hb : InWire.groupBound d = .ok lim) (hb32 : lim < 2 ^ 32)
    (hcount : d.columns.count = g.checks) (hdepth : d.columns.depth = g.depth)
    (h : pcsFromR lr H tag g T root cs t = .ok o) :
    GroupRetainedR lr H tag G i o.columns := by
  obtain ⟨hle, -, rfl⟩ := OpenerLawsRJ.pcsFromR_ok lr H tag g T root cs t o h
  have hnn := OpenerLaws.shapePrm_nn g hle
  have hpos := (jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth lim hb).1
  have hQ : 0 < (OpenerLaws.shapePrm g).nQ := by
    show 0 < g.checks
    omega
  obtain ⟨idx, hl, hlt, hcols⟩ := bOpenR_columns lr H tag (OpenerLaws.shapePrm g) g.depth hnn hQ T cs t
  refine ⟨d, lim, honestTreeR lr H tag T d.columns hcan hrows, idx, hgi, hb, hb32, ?_, ?_, ?_⟩
  · rw [hl, hcount]
    rfl
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestColR lr H tag g.depth T) idx = List.map (honestColR lr H tag d.columns.depth T) idx
    rw [hdepth]

/-! ## Non-vacuity -/

/-- A two-column table with one canonical word per column. -/
def fxTable : Table := ⟨[[Fp.new 1]], fun j => [Fp.new (UInt64.ofNat (j + 1))], fun _ => ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.toyDig 1⟩

theorem fxTable_canon : ∀ j, ∀ x ∈ fxTable.cols j, x.Canon := by
  intro j x hx
  simp only [fxTable, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

/-- A group geometry reading one one-word column at depth `1`. -/
def fxCols : Columns := ⟨1, 1, 1⟩

/-- Non-vacuity. Fixture: a table; premise: it is `fxTable`; conclusion: at the v2 leaf rule (any oracle and tag) its
honest tree has the leaf-rule root on top and column `1` carries the table's column `1`; failure control: the
leaf-rule group writer refuses an empty input for a group with a nonzero clear extent. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Table
  premises T := T = fxTable
  honestAccepts T := ∀ (H : HIn → Dig) (tag : MTag) (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon)
      (hrows : ∀ j, (T.cols j).length = fxCols.rows),
    rootOfR lrV2 H tag fxCols.depth T = (honestTreeR lrV2 H tag T fxCols hcan hrows).treeOf fxCols.depth 0 ∧
    ((honestTreeR lrV2 H tag T fxCols hcan hrows).colOf 1).col = T.cols 1 ∧
    ∃ e, groupPackR lrV2 H tag ⟨1, fxCols⟩ [] = .error e

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxTable, rfl, fun H tag hcan hrows => ⟨rootOfR_eq_treeOfR lrV2 H tag fxTable fxCols hcan hrows, rfl, ?_⟩⟩
  refine ⟨"joint wire: truncated", ?_⟩
  unfold groupPackR
  rfl

end ZK60.Lib.SegmentRun.JHonest.InTreeRJ
