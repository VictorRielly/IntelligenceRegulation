/-
Route (b1), D110: the mask verifier's column loop re-asks the mask table's tree.

The endpoint mask opener (`QLMask.maskFromOC`) computes the mask table's tree once (`QLOpen.tableTreeOC`: `2^12` leaves,
then every parent) and reads each opened column's path from it. The mask verifier the prover re-runs
(`QLMaskV.maskVerifyOC`) authenticates every opened column again (`mColsOC`: the column's leaf, then the `12` path
hashes). Here, for any tree built as `tableTreeOC` is (leaves by a map, then the stored levels):

* `gTreeOC` (`tableTreeOC_eq`), its log (`gTree_queries`), **`gTree_leaf_getElem`** (query `j` of leaf `i` at
  `c·i + j`), **`gTree_node_getElem`** (the node of children `2i`, `2i + 1` of level `ℓ` at `c·dom + lvlOff lv ℓ + i`);
* **`gFoldPath_reaskOk`**: a path fold whose running value and siblings are the stored ones re-asks the stored nodes
  (`B1TOCAuth.pathPs`);
* **`mColsOC_reaskOk`**: the column loop over honest openings (index below `2^12`, the table's column and salt, the
  stored siblings) re-asks, per column, the leaf (`leafPs`) and the path (`pathPs … 0 12`) of the committed tree.

Fixture: the generic tree at one leaf and no level re-asks its leaf at position `0`. Failure control: a column whose
index is not the drawn one is refused with no query, so any list is honest for it but it re-asks nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLMaskV
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCChain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask

open ZK60 ZK60.Exec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap ocMap_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (mColsOC maskVerifyOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (listOk_append listOk_range reaskOk_of_prefix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC jcHOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ReaskOk reaskOk_bind reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (lvlOff treeLevelsOC_run_head treeLevelsOC_getElem)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (ocMap_getElem_const ocMap_length_const nodeQ_fit)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited sibI leafPs pathPs pathPs_succ treeLevelsOC_level_succ
  b1UpVal_getElem jcHOC_queries jcHOC_run' qbOf_some liftH_of_fit)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (foldPath_queries_length)

variable {L : ℕ}

/-! ## 1. A tree built from a leaf map -/

section Tree

/-- **A tree over `dom` leaves computed by `f`**, `depth` stored levels above them, fallback `fb`. -/
def gTreeOC (tag : MTag) (f : ℕ → OC (QB L) Dig Dig) (dom depth : ℕ) (fb : Dig) : OC (QB L) Dig (List (Array Dig)) :=
  (ocMap f (List.range dom)).bind fun ls => treeLevelsOC (merkleEnc tag).nodeQ fb depth ls.toArray

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem tableTreeOC_eq (tag : MTag) (depth : ℕ) (T : ZK60.HonestOpen.Table) :
    tableTreeOC lo tag depth T = gTreeOC tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ depth) depth
      zeroDig := rfl

variable (G : QB L → Dig) (tag : MTag) (f : ℕ → OC (QB L) Dig Dig) (dom depth : ℕ) (fb : Dig)

theorem gTree_run : (gTreeOC tag f dom depth fb).run G =
    (treeLevelsOC (merkleEnc tag).nodeQ fb depth ((ocMap f (List.range dom)).run G).toArray).run G := by
  rw [gTreeOC, OC.run_bind]

theorem gTree_queries : OC.queries G (gTreeOC tag f dom depth fb) = OC.queries G (ocMap f (List.range dom)) ++
    OC.queries G (treeLevelsOC (merkleEnc tag).nodeQ fb depth ((ocMap f (List.range dom)).run G).toArray) := by
  rw [gTreeOC, OC.queries_bind]

theorem gTree_leaves_length (c : ℕ) (hc : ∀ i < dom, (OC.queries G (f i)).length = c) :
    (OC.queries G (ocMap f (List.range dom))).length = c * dom := by
  rw [ocMap_length_const G _ _ c (fun a ha => hc a (List.mem_range.mp ha)), List.length_range]

/-- **Leaf positions**: query `j` of leaf `i` is at `c·i + j`. -/
theorem gTree_leaf_getElem (c : ℕ) (hc : ∀ i < dom, (OC.queries G (f i)).length = c) (i j : ℕ) (hi : i < dom)
    (hj : j < c) : (OC.queries G (gTreeOC tag f dom depth fb))[c * i + j]? = (OC.queries G (f i))[j]? := by
  have hlt : c * i + j < c * dom := by
    calc c * i + j < c * i + c := by omega
      _ = c * (i + 1) := by ring
      _ ≤ c * dom := Nat.mul_le_mul_left _ hi
  rw [gTree_queries, List.getElem?_append_left (by rw [gTree_leaves_length G f dom c hc]; exact hlt),
    ocMap_getElem_const G f _ c (fun a ha => hc a (List.mem_range.mp ha)) i j hj, List.getElem?_range hi]
  rfl

/-- **Node positions**: the node of children `2i`, `2i + 1` of stored level `ℓ` is at `c·dom + lvlOff lv ℓ + i`. -/
theorem gTree_node_getElem (c : ℕ) (hc : ∀ i < dom, (OC.queries G (f i)).length = c) (h64 : 64 ≤ L) (ℓ i : ℕ)
    (hℓ : ℓ < depth) (hi : i < (((gTreeOC tag f dom depth fb).run G).getD ℓ #[]).size / 2) :
    (OC.queries G (gTreeOC tag f dom depth fb))[c * dom + lvlOff ((gTreeOC tag f dom depth fb).run G) ℓ + i]? =
      qbOf ((merkleEnc tag).nodeQ ((((gTreeOC tag f dom depth fb).run G).getD ℓ #[])[2 * i]?.getD fb)
        ((((gTreeOC tag f dom depth fb).run G).getD ℓ #[])[2 * i + 1]?.getD fb)) := by
  rw [gTree_run] at hi ⊢
  rw [gTree_queries, Nat.add_assoc,
    List.getElem?_append_right (by rw [gTree_leaves_length G f dom c hc]; omega),
    gTree_leaves_length G f dom c hc, Nat.add_sub_cancel_left]
  exact treeLevelsOC_getElem G _ _ (nodeQ_fit tag h64) depth _ ℓ i hℓ hi

end Tree

/-! ## 2. The path fold re-asks the stored nodes -/

section Fold

/-- **The path fold re-asks the stored nodes** (the generic tree's twin of `B1TOCAuth.foldPath_reaskOk`). -/
theorem gFoldPath_reaskOk (G : QB L → Dig) (tag : MTag) (f : ℕ → OC (QB L) Dig Dig) (dom depth : ℕ) (fb : Dig)
    (c : ℕ) (hc : ∀ i < dom, (OC.queries G (f i)).length = c) (h64 : 64 ≤ L) (pos off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (gTreeOC tag f dom depth fb))[x]? = some q → log[off + x]? = some q) :
    ∀ (n t : ℕ) (cur : Dig) (path : List Dig), t + n = depth → path.length = n →
      (∀ u < n, (((gTreeOC tag f dom depth fb).run G).getD (t + u) #[])[sibI (pos / 2 ^ (t + u))]? = path[u]?) →
      (((gTreeOC tag f dom depth fb).run G).getD t #[])[pos / 2 ^ t]? = some cur →
      ReaskOk G (pathPs c dom off pos ((gTreeOC tag f dom depth fb).run G) t n)
        (jcFoldPathOC tag cur (pos / 2 ^ t) path) log
  | 0, t, cur, path, _, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    exact reaskOk_of_queries_nil G _ _ log rfl
  | n + 1, t, cur, path, htn, hl, hp, hcur => by
    obtain ⟨sib, rest, rfl⟩ : ∃ sib rest, path = sib :: rest := by
      cases path with
      | nil => simp at hl
      | cons a r => exact ⟨a, r, rfl⟩
    set lv := (gTreeOC tag f dom depth fb).run G with hlv
    have hsib0 : (lv.getD t #[])[sibI (pos / 2 ^ t)]? = some sib := by
      have := hp 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]
      rfl
    have hjdiv0 : pos / 2 ^ t / 2 = pos / 2 ^ (t + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hshift : (pos / 2 ^ t) >>> 1 = pos / 2 ^ (t + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, hjdiv0]
    generalize hj : pos / 2 ^ t = j at hcur hsib0 hjdiv0 hshift ⊢
    have hsib := hsib0
    set Q : HIn := if j &&& 1 = 0 then ⟨tag.node, cur.toList ++ sib.toList⟩ else ⟨tag.node, sib.toList ++ cur.toList⟩
      with hQ
    have hQfit : Q.msg.length ≤ L := by
      rw [hQ]
      split_ifs <;> exact nodeQ_fit tag h64 _ _
    have hnode : ∃ (hi : j / 2 < (lv.getD t #[]).size / 2),
        Q = (merkleEnc tag).nodeQ ((lv.getD t #[])[2 * (j / 2)]?.getD fb)
          ((lv.getD t #[])[2 * (j / 2) + 1]?.getD fb) := by
      have hjl := (Array.getElem?_eq_some_iff.mp hcur).1
      have hsl := (Array.getElem?_eq_some_iff.mp hsib).1
      unfold sibI at hsl hsib
      rw [hQ, Nat.and_one_is_mod]
      by_cases hpar : j % 2 = 0
      · rw [if_pos hpar] at hsl hsib
        refine ⟨by omega, ?_⟩
        rw [if_pos hpar, show 2 * (j / 2) = j by omega, hcur, hsib]
        rfl
      · rw [if_neg hpar] at hsl hsib
        refine ⟨by omega, ?_⟩
        rw [if_neg hpar, show 2 * (j / 2) = j - 1 by omega, show j - 1 + 1 = j by omega, hcur, hsib]
        rfl
    obtain ⟨hi, hQeq⟩ := hnode
    have hjdiv : j / 2 = pos / 2 ^ (t + 1) := hjdiv0
    have hnext : (lv.getD (t + 1) #[])[pos / 2 ^ (t + 1)]? = some (liftH G Q) := by
      rw [hlv, gTree_run, treeLevelsOC_level_succ G _ _ depth _ t (by omega), ← gTree_run, ← hlv,
        ← hjdiv, b1UpVal_getElem G _ _ _ _ hi, hQeq]
    show ReaskOk G _ ((jcHOC Q).bind fun d => jcFoldPathOC tag d (j >>> 1) rest) log
    rw [pathPs_succ]
    refine reaskOk_bind G _ _ _ _ log (by rw [jcHOC_queries G Q hQfit]; rfl) ?_ ?_
    · intro i hi1 _
      have hi0 : i = 0 := by simp at hi1; omega
      subst hi0
      have hpos := gTree_node_getElem G tag f dom depth fb c hc h64 t (j / 2) (by omega) hi
      rw [← hQeq, qbOf_some Q hQfit, hjdiv] at hpos
      have hl := hlog _ _ hpos
      simp only [List.getElem_cons_zero]
      refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
      rw [jcHOC_queries G Q hQfit, List.getD_eq_getElem?_getD, hl]
      rfl
    · rw [jcHOC_run' G Q hQfit, ← liftH_of_fit G Q hQfit, hshift]
      refine gFoldPath_reaskOk G tag f dom depth fb c hc h64 pos off log hlog n (t + 1) _ rest (by omega)
        (by simpa using hl) (fun u hu => ?_) hnext
      have := hp (u + 1) (by omega)
      rw [show t + (u + 1) = t + 1 + u by omega] at this
      rw [this]
      rfl

end Fold

/-! ## 3. The mask column loop -/

section Cols

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- An opened mask column is the honest opening of the tree at its index. -/
def MaskColOk (T : ZK60.HonestOpen.Table) (lv : List (Array Dig)) (x : OCol) : Prop :=
  x.1 < 2 ^ 12 ∧ x.2.1 = T.cols x.1 ∧ x.2.2.1 = T.salts x.1 ∧
    ∀ u < x.2.2.2.length, (lv.getD u #[])[sibI (x.1 / 2 ^ u)]? = x.2.2.2[u]?

/-- The positions an honest column loop re-asks: per column the leaf, then the path. -/
def mColsPs (c off : ℕ) (lv : List (Array Dig)) (cs : List OCol) : List ℕ :=
  (cs.map fun x => leafPs c off x.1 ++ pathPs c (2 ^ 12) off x.1 lv 0 12).flatten

/-- **The column loop re-asks the mask table's tree**: with every opened column honest, the loop's twin re-asking each
column's leaf and path at the tree's positions is honest. -/
theorem mColsOC_reaskOk (G : QB L → Dig) (tag : MTag) (T : ZK60.HonestOpen.Table) (ω512 ω4096 : Fp) (root : Dig)
    (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) (c : ℕ)
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 T))[x]? = some q → log[off + x]? = some q) :
    ∀ (cs : List OCol) (wjs : List ℕ), (∀ x ∈ cs, MaskColOk T ((tableTreeOC lo tag 12 T).run G) x) →
      ReaskOk G (mColsPs c off ((tableTreeOC lo tag 12 T).run G) cs)
        (mColsOC lo tag ω512 ω4096 root S ws q prox rs cs wjs) log
  | [], wjs, _ => by
    refine reaskOk_of_queries_nil G _ _ log ?_
    rw [mColsOC]
    rfl
  | (j, col, salt, path) :: cs, [], _ => by
    refine reaskOk_of_queries_nil G _ _ log ?_
    rw [mColsOC]
    rfl
  | (j, col, salt, path) :: cs, wj :: wjs, hok => by
    obtain ⟨hj, hcol, hsalt, hpath⟩ := hok (j, col, salt, path) (by simp)
    dsimp only at hj hcol hsalt hpath
    rw [mColsOC]
    by_cases g1 : j ≠ wj
    · rw [if_pos g1]
      exact reaskOk_of_queries_nil G _ _ log rfl
    rw [if_neg g1]
    by_cases g2 : col.length ≠ 2 * S + 4
    · rw [if_pos g2]
      exact reaskOk_of_queries_nil G _ _ log rfl
    rw [if_neg g2]
    by_cases g3 : path.length ≠ 12
    · rw [if_pos g3]
      exact reaskOk_of_queries_nil G _ _ log rfl
    rw [if_neg g3]
    have hpl : path.length = 12 := by omega
    rw [tableTreeOC_eq] at hlog ⊢
    set lv := (gTreeOC tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ 12) 12 zeroDig).run G with hlv
    have hleafQ : colLeafOC lo tag col salt = colLeafOC lo tag (T.cols j) (T.salts j) := by rw [hcol, hsalt]
    rw [mColsPs, List.map_cons, List.flatten_cons, List.append_assoc, hleafQ]
    refine reaskOk_bind G _ _ _ _ log (by rw [hc j hj]; simp [leafPs]) ?_ ?_
    · intro i hi _
      have hic : i < c := by simpa [leafPs] using hi
      obtain ⟨qv, hq⟩ : ∃ qv, (OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j)))[i]? = some qv :=
        ⟨_, List.getElem?_eq_getElem (by rw [hc j hj]; exact hic)⟩
      have ht := gTree_leaf_getElem G tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ 12) 12 zeroDig c
        hc j i hj hic
      rw [hq] at ht
      have hl := hlog _ _ ht
      simp only [leafPs, List.getElem_map, List.getElem_range]
      refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
    · have hcur : (lv.getD 0 #[])[j / 2 ^ 0]? =
          some ((colLeafOC lo tag (T.cols j) (T.salts j)).run G) := by
        rw [hlv, gTree_run, treeLevelsOC_run_head, ocMap_run, pow_zero, Nat.div_one, List.getElem?_toArray,
          List.getElem?_map, List.getElem?_range hj]
        rfl
      have hfp := gFoldPath_reaskOk G tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ 12) 12 zeroDig c hc
        h64 j off log hlog 12 0 _ path (by omega) hpl (fun u hu => by rw [Nat.zero_add]; exact hpath u (by omega))
        hcur
      rw [pow_zero, Nat.div_one] at hfp
      refine reaskOk_bind G _ _ _ _ log ?_ hfp ?_
      · simp [pathPs, foldPath_queries_length G tag h64, hpl]
      · split_ifs
        · exact reaskOk_of_queries_nil G _ _ log rfl
        · exact reaskOk_of_queries_nil G _ _ log rfl
        · exact reaskOk_of_queries_nil G _ _ log rfl
        · rw [← tableTreeOC_eq] at hlog
          have := mColsOC_reaskOk G tag T ω512 ω4096 root S ws q prox rs c hc h64 off log hlog cs wjs
            (fun x hx => hok x (by simp [hx]))
          rwa [tableTreeOC_eq] at this

end Cols

/-! ## 4. The mask verifier -/

section MV

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The mask verifier's log when every guard passes**: the transcript (`θ`, the `q'` absorb, the row coefficients,
the proximity absorb, the indices), then the column loop at the drawn indices. -/
def mvQ (G : QB L → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) : List (QB L) :=
  OC.queries G (jcSqOC t) ++
    (OC.queries G (jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)) ++
    (OC.queries G (jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)) ++
    (OC.queries G (jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G)
      (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)) ++
    (OC.queries G (jcChIdxOC ((jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel
      (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)).run G)
      mQ mDom) ++
    (match (jcChIdxOC ((jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel
        (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)).run G)
        mQ mDom).run G with
      | none => []
      | some (idx, _) => OC.queries G (mColsOC lo tag ω512 ω4096 root S
          (combinedWeights S fs (challengeFp2Of ((jcSqOC t).run G).1)).1 op.q op.prox
          ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)).run G).1
          op.columns idx))))))

/-- **On every oracle the mask verifier's log is a prefix of `mvQ`.** -/
theorem maskVerifyOC_queries_prefix (G : QB L → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    OC.queries G (maskVerifyOC lo tag ω512 ω4096 root S fs op t) <+: mvQ lo G tag ω512 ω4096 root S fs op t := by
  unfold maskVerifyOC mvQ
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  split_ifs
  · exact List.nil_prefix
  · exact List.nil_prefix
  all_goals
    rw [OC.queries_bind]
    refine (List.prefix_append_right_inj _).mpr ?_
    rw [OC.queries_bind]
    refine (List.prefix_append_right_inj _).mpr ?_
  · exact List.nil_prefix
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  rw [OC.queries_bind]
  refine (List.prefix_append_right_inj _).mpr ?_
  generalize (jcChIdxOC _ mQ mDom).run G = ci
  rcases ci with _ | ⟨idx, t5⟩
  · exact List.nil_prefix
  · dsimp only
    split_ifs
    · exact List.nil_prefix
    · rw [OC.queries_bind, queries_ret, List.append_nil]

/-- The transcript part of `mvQ` (everything before the column loop). -/
def mvPQ (G : QB L → Dig) (S : ℕ) (op : MaskOpening) (t : Tr) : List (QB L) :=
  OC.queries G (jcSqOC t) ++
    (OC.queries G (jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)) ++
    (OC.queries G (jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)) ++
    (OC.queries G (jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G)
      (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)) ++
    OC.queries G (jcChIdxOC ((jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel
      (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)).run G)
      mQ mDom))))

/-- **The mask verifier's twin is honest**: the transcript part re-asked at the prover's block `o, o + 1, …` (the
opener asked the same computations), every opened column honest against the committed mask table's tree. -/
theorem maskVerifyOC_reaskOk (G : QB L → Dig) (tag : MTag) (T : ZK60.HonestOpen.Table) (ω512 ω4096 : Fp) (root : Dig)
    (S : ℕ) (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) (o : ℕ) (log : List (QB L))
    (hseg : ∀ i < (mvPQ G S op t).length, log[o + i]? = (mvPQ G S op t)[i]?) (c : ℕ)
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 T))[x]? = some q → log[off + x]? = some q)
    (hcols : ∀ x ∈ op.columns, MaskColOk T ((tableTreeOC lo tag 12 T).run G) x) :
    ReaskOk G ((List.range (mvPQ G S op t).length).map (o + ·) ++
        mColsPs c off ((tableTreeOC lo tag 12 T).run G) op.columns)
      (maskVerifyOC lo tag ω512 ω4096 root S fs op t) log := by
  have hpre := maskVerifyOC_queries_prefix lo G tag ω512 ω4096 root S fs op t
  unfold mvQ at hpre
  simp only [← List.append_assoc] at hpre
  refine reaskOk_of_prefix G _ _ _ log hpre ?_
  have hPQ : OC.queries G (jcSqOC t) ++
      OC.queries G (jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)) ++
      OC.queries G (jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)) ++
      OC.queries G (jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel (op.q.flatMap Fp2.toBytes)).run G)
        (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)) ++
      OC.queries G (jcChIdxOC ((jcAbOC ((jcChVecOC ((jcAbOC ((jcSqOC t).run G).2 maskQLabel
        (op.q.flatMap Fp2.toBytes)).run G) (2 * S + 2)).run G).2 maskProxLabel (op.prox.flatMap Fp2.toBytes)).run G)
        mQ mDom) = mvPQ G S op t := by
    unfold mvPQ
    simp only [List.append_assoc]
  rw [hPQ]
  refine listOk_append _ _ _ _ log (by simp) (listOk_range o _ log hseg) ?_
  split
  · intro i _ hi
    exact absurd hi (Nat.not_lt_zero _)
  · exact mColsOC_reaskOk lo G tag T ω512 ω4096 root S _ op.q op.prox _ c hc h64 off log hlog op.columns _ hcols

end MV

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- A one-leaf map: the leaf asks one query. -/
def ncLeaf (_ : ℕ) : OC (QB 64) Dig Dig := jcHOC ⟨none, []⟩

theorem ncLeaf_length (G : QB 64 → Dig) (i : ℕ) : (OC.queries G (ncLeaf i)).length = 1 := by
  rw [ncLeaf, jcHOC_queries G _ (by simp)]
  rfl

/-- **Fixture**: in the tree over one leaf, the leaf's query is at position `0`. -/
theorem ncTree_leaf (G : QB 64 → Dig) :
    (OC.queries G (gTreeOC (L := 64) ⟨none, none, none⟩ ncLeaf 1 0 zeroDig))[0]? = (OC.queries G (ncLeaf 0))[0]? :=
  gTree_leaf_getElem G _ ncLeaf 1 0 zeroDig 1 (fun i _ => ncLeaf_length G i) 0 0 (by decide) (by decide)

/-- **Non-vacuity**: the generic tree over one leaf places the leaf's query at position `0`; the failure control: the
same leaf's query is NOT at position `1` (past the one-query log). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := ∀ G : QB 64 → Dig,
    (OC.queries G (gTreeOC (L := 64) ⟨none, none, none⟩ ncLeaf n 0 zeroDig))[0]? = (OC.queries G (ncLeaf 0))[0]? ∧
    (OC.queries G (gTreeOC (L := 64) ⟨none, none, none⟩ ncLeaf n 0 zeroDig))[1]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : ℕ), rfl, fun G => ⟨ncTree_leaf G, ?_⟩⟩
  rw [List.getElem?_eq_none_iff, gTree_queries, List.length_append, gTree_leaves_length G ncLeaf 1 1
    (fun i _ => ncLeaf_length G i)]
  simp [treeLevelsOC, queries_ret]

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask
