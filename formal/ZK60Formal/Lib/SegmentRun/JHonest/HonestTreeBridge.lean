/-
Honest Merkle commitments as `PackTotal.ConsistentTree`, and the retained group writer's totality on them.

Route (b) for the encoder clauses of `InstalledCover28Base.HonestSampleDetOk`: the stage writers succeed on what the
honest openers emit, proved from the openers and the totality lemmas, not assumed for every opening proof.

1. `lvl`: the honest tree's level digests (`MerkleTree::build_keyed`, level by level). `treeRoot_lvl`,
   `treePath_lvl`: `HonestOpen.rootOf` and `HonestOpen.pathOf` read these levels (the root at the top, the path the
   sibling on every level).
2. `honestTree`: a witness table whose columns are canonical and of the group's row count is a
   `PackTotal.ConsistentTree` with `colOf j = (j, T.cols j, T.salts j, pathOf j)`, the column the honest openers emit
   at index `j`; `rootOf_eq_treeOf`: its top is the honest root.
3. `groupPack_total`: `InWire`'s retained group writer (`groupPack`) succeeds on the clear words followed by the
   native columns of a consistent tree at in-range positions (`RetainedFrontier.pack` by `PackTotal.pack_total`, the
   first column read back by `rdColumn_enc`, the root it derives from that column the tree's top).
4. `jSlotClaims_forall_df_false`: negative control for a further clause of `HonestSampleDetOk` with the defect of
   FINDING 2: `hInDet` / `hBlkDet` / `hOutDet` ask `jSlotClaims` to succeed at EVERY slot definition `df`, and a
   private table of the selected lane with no slice refuses (`J.record`). Route (b) applies to it too.
5. Non-vacuity: a two-leaf honest table; the group writer accepts its native column.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLaws
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.HonestOpen (Table rootOf pathOf leafAt)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JHonest.PackTotal
open private jOutColumnsLimit_depth from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private col_path_sib foldPath_treeOf native_length_eq jOutColumnsLimit_val
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private groupPack from ZK60Formal.Lib.SegmentRun.JHonest.InWire

/-! ## 1. The honest tree's levels -/

section Levels

variable (H : HIn → Dig) (tag : MTag) (T : Table)

/-- The honest tree's digest at level `l`, position `p` (level `0`: the salted leaves). -/
def lvl : ℕ → ℕ → Dig
  | 0, p => leafAt H tag T p
  | l + 1, p => hashPair H tag (lvl l (2 * p)) (lvl l (2 * p + 1))

theorem lvl_succ_fun (l : ℕ) :
    (fun i => H ((merkleEnc tag).nodeQ (lvl H tag T l (2 * i)) (lvl H tag T l (2 * i + 1)))) = lvl H tag T (l + 1) :=
  rfl

theorem treeRoot_lvl : ∀ (h l : ℕ), ZK60.Complete.treeRoot (merkleEnc tag) H h (lvl H tag T l) = lvl H tag T (l + h) 0
  | 0, _ => rfl
  | h + 1, l => by
    rw [ZK60.Complete.treeRoot, lvl_succ_fun, treeRoot_lvl h (l + 1), Nat.add_right_comm, Nat.add_assoc]

theorem xor_one_eq (j : ℕ) : j ^^^ 1 = if j % 2 = 0 then j + 1 else j - 1 := by
  split
  · rename_i he
    exact Nat.xor_one_of_even (Nat.even_iff.mpr he)
  · rename_i ho
    exact Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))

theorem treePath_lvl : ∀ (h l j : ℕ), ZK60.Complete.treePath (merkleEnc tag) H h (lvl H tag T l) j =
    (List.range h).map (fun m => lvl H tag T (l + m) ((j / 2 ^ m) ^^^ 1))
  | 0, _, _ => rfl
  | h + 1, l, j => by
    rw [ZK60.Complete.treePath, lvl_succ_fun, treePath_lvl h (l + 1) (j / 2), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    · rw [pow_zero, Nat.div_one, Nat.add_zero, xor_one_eq]
      split <;> rfl
    · apply List.map_congr_left
      intro m _
      show lvl H tag T (l + 1 + m) ((j / 2 / 2 ^ m) ^^^ 1) = lvl H tag T (l + (m + 1)) ((j / 2 ^ (m + 1)) ^^^ 1)
      rw [Nat.div_div_eq_div_mul, pow_succ', show l + 1 + m = l + (m + 1) by omega]

theorem leafAt_eq_lvl : leafAt H tag T = lvl H tag T 0 := rfl

theorem rootOf_eq_lvl (depth : ℕ) : rootOf H tag depth T = lvl H tag T depth 0 := by
  unfold rootOf
  rw [leafAt_eq_lvl, treeRoot_lvl, Nat.zero_add]

theorem pathOf_eq_lvl (depth j : ℕ) :
    pathOf H tag depth T j = (List.range depth).map (fun m => lvl H tag T m ((j / 2 ^ m) ^^^ 1)) := by
  unfold pathOf
  rw [leafAt_eq_lvl, treePath_lvl]
  simp only [Nat.zero_add]

end Levels

/-! ## 2. The honest commitment is a consistent tree -/

/-- The column the honest openers emit at index `j` (`pcsProve`, `maskProve`: `(j, cols j, salts j, pathOf j)`). -/
def honestCol (H : HIn → Dig) (tag : MTag) (depth : ℕ) (T : Table) (j : ℕ) : Column :=
  ⟨j, T.cols j, T.salts j, pathOf H tag depth T j⟩

/-- **An honest commitment is a consistent tree** for a group whose depth is the tree's, when the table's columns are
canonical and have the group's row count (DATA facts on the witness table). -/
def honestTree (H : HIn → Dig) (tag : MTag) (T : Table) (D : Columns)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = D.rows) :
    ConsistentTree H tag D where
  colOf := honestCol H tag D.depth T
  treeOf := lvl H tag T
  col_j _ _ := rfl
  col_canon i _ := hcan i
  col_rows i _ := hrows i
  col_path i _ := pathOf_eq_lvl H tag T D.depth i
  leaf_eq _ _ := rfl
  parent_eq _ _ _ _ := rfl

theorem honestTree_colOf (H : HIn → Dig) (tag : MTag) (T : Table) (D : Columns)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = D.rows) :
    (honestTree H tag T D hcan hrows).colOf = honestCol H tag D.depth T := rfl

/-- The consistent tree's top is the honest root. -/
theorem rootOf_eq_treeOf (H : HIn → Dig) (tag : MTag) (T : Table) (D : Columns)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = D.rows) :
    rootOf H tag D.depth T = (honestTree H tag T D hcan hrows).treeOf D.depth 0 :=
  rootOf_eq_lvl H tag T D.depth

/-! ## 3. The retained group writer on a consistent tree -/

private theorem jTake_app (n : ℕ) (l r : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n (l ++ r) = .ok (l, r) := by
  subst h
  unfold ZK60.J.Run.jTake
  rw [ite_eq_left (by simp), List.take_left' rfl, List.drop_left' rfl]

/-- **`InWire.groupPack` is total on a consistent tree**: the clear words of the group's opening followed by the
native columns at `D.count` in-range positions are packed (the compact frontier at most the native extent). -/
theorem groupPack_total (H : HIn → Dig) (tag : MTag) (d : InWire.Group) (lim : ℕ)
    (hLim : InWire.groupBound d = .ok lim) (hLim32 : lim < 2 ^ 32)
    (T : ConsistentTree H tag d.columns) (positions : List ℕ) (hLen : positions.length = d.columns.count)
    (hB : ∀ j ∈ positions, j < 2 ^ d.columns.depth) (clear : List UInt8) (hClr : clear.length = d.clear) :
    ∃ compact, compact.length ≤ lim ∧
      groupPack H tag d (clear ++ (positions.map T.colOf).flatMap encColumn) =
        .ok (clear ++ leBytes 4 compact.length ++ compact) := by
  have hLim' : OutWire.jOutColumnsLimit d.columns.count d.columns.rows d.columns.depth = .ok lim := hLim
  have hd64 := jOutColumnsLimit_depth d.columns.count d.columns.rows d.columns.depth lim hLim'
  obtain ⟨hCountPos, hLimEq⟩ := jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth lim hLim'
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eq T positions hB, hLen, hLimEq]
  obtain ⟨compact, hPack, hCmpLe, -⟩ := pack_total T positions hLim' hLen hB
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
  have hRoot : foldPath H tag (saltLeaf H tag (colDigest H tag (T.colOf j0).col) (T.colOf j0).salt)
      (T.colOf j0).j (T.colOf j0).path = T.treeOf d.columns.depth 0 := by
    rw [← T.leaf_eq j0 hj0, T.col_j j0 hj0, col_path_sib T j0 hj0, foldPath_treeOf T j0 hj0]
  refine ⟨compact, hCmpLe, ?_⟩
  unfold groupPack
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

/-! ## 4. Negative control: the slot-claims clause over every slot definition -/

/-- The private table of lane `lane` with no slice. -/
def emptyPriv (lane : ZK60.J.Lane) : Priv :=
  ⟨match lane with
    | .input => .inp
    | .output => .out, [], 0, [], 0, 0⟩

/-- **`HonestSampleDetOk`'s `jSlotClaims` clause cannot hold** at a selected lane: it asks success at every slot
definition, and the definition holding one private table of that lane with no slice refuses (`J.record` needs exactly
one slice). Route (b) replaces the clause by the slot's own definition at reachable states. -/
theorem jSlotClaims_forall_df_false (P : BlockParams) (lane : ZK60.J.Lane) :
    ¬ ∀ (df : SlotDef) (rho es terms : List Fp2) (cl : Claims4),
      ∃ cl' rs', ZK60.J.Blk.jSlotClaims P (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  intro h
  obtain ⟨cl', rs', hok⟩ := h ⟨[.priv (emptyPriv lane)], fun _ => Fp2.zero, []⟩ [] [] [] {}
  cases lane <;> simp [ZK60.J.Blk.jSlotClaims, emptyPriv, ZK60.J.Blk.ioLane, ZK60.J.Blk.recordOf,
    ZK60.J.record] at hok

/-! ## 5. Non-vacuity -/

private def fxDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fxTag : MTag := ⟨some (fxDig 3), some (fxDig 5), some (fxDig 7)⟩
private def fxH (q : HIn) : Dig :=
  fxDig ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 + (q.key.map (fun d => d.toList.headD 0)).getD 0)

/-- A two-leaf honest table: one canonical word per column. -/
private def fxTable : Table := ⟨[], fun j => [Fp.new (UInt64.ofNat (j + 1))], fun j => fxDig (UInt8.ofNat (13 + j))⟩

private def fxGroup : InWire.Group := ⟨0, ⟨1, 1, 1⟩⟩

private theorem fxTable_canon : ∀ j, ∀ x ∈ fxTable.cols j, x.Canon := by
  intro j x hx
  simp only [fxTable, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

private theorem fxTable_rows : ∀ j, (fxTable.cols j).length = fxGroup.columns.rows := fun _ => rfl

private theorem fxBound : InWire.groupBound fxGroup = .ok 80 := by decide

/-- Non-vacuity: the honest two-leaf tree, opened at position `1` with no clear words, is packed by the group writer
(premises: the group's bound below `2^32`, one in-range position). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps.length = fxGroup.columns.count ∧ ∀ j ∈ ps, j < 2 ^ fxGroup.columns.depth
  honestAccepts ps := ∃ compact, compact.length ≤ 80 ∧
    groupPack fxH fxTag fxGroup ([] ++ (ps.map (honestCol fxH fxTag 1 fxTable)).flatMap encColumn) =
      .ok ([] ++ leBytes 4 compact.length ++ compact)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[1], ⟨rfl, by decide⟩, ?_⟩
  exact groupPack_total fxH fxTag fxGroup 80 fxBound (by norm_num)
    (honestTree fxH fxTag fxTable fxGroup.columns fxTable_canon fxTable_rows) [1] rfl (by decide) [] rfl

end ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge
