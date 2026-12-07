/-
Route (b1), D110: the verifier re-run's authentication of an opened column, tagged as re-queries of the commitment.

`QLAuth.authOC` (the leaf-generic `authenticateR lr`) asks the rule's leaf of the opened column, then the node of every
level on its path. When the column is the honest opening of a tree committed earlier by `QLCommit.treeOC` (at log
offset `off`), each of these queries is a query the commitment already asked. Here:

* the stored levels: `b1UpVal` (one level up, as values), **`treeLevelsOC_level_succ`** (level `t + 1` of the stored
  levels is one level up from level `t`), `b1UpVal_getElem`;
* `sibI` (the sibling index of the opening), `leafPs`, `pathPs`, **`authPs`** (the positions: the leaf's queries at
  `off + c·pos + j`, the node of level `t` at `off + c·domain + lvlOff lv t + pos / 2^(t+1)`);
* **`foldPath_reaskOk`** (the path fold re-asks the committed nodes) and **`authOC_reaskOk`**: the twin
  `reaskL (authPs …) (authOC …)` is honest (`TOC.honest_reaskL`) whenever the commitment's log sits at `off` in the
  prover's log; so the authentication adds no fresh point.
* `opening_spec`: the honest opening (`ProverCommit.opening`) reads exactly the data these premises name.

Fixture: in a tree of four leaves at one query per leaf, the authentication of leaf `2` re-asks positions `2`, `5`, `6`
(its leaf, its parent, the root), all distinct. Failure control: the sibling index never names the opened position.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCReask
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCCommit
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAuth

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec (Role Shp Col)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap hq ocMap_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC colLeafOC colLeafOC_run levelUpOC levelUpOC_run treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC jcHOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ReaskOk reaskOk_bind reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (lvlOff treeLevelsOC_succ_run treeLevelsOC_run_head)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF treeOC_run_eq treeOC_leaf_getElem treeOC_node_getElem nodeQ_fit)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

variable {L : ℕ}

/-- A default bounded query (the empty message, no key): `ReaskOk` reads logs with `getD`. -/
instance b1QBInhabited : Inhabited (QB L) := ⟨(none, ⟨[], Nat.zero_le _⟩)⟩

/-! ## 1. The stored levels -/

section Levels

/-- One level up, as values. -/
def b1UpVal (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (x : Array Dig) : Array Dig :=
  ((List.range (x.size / 2)).map fun i => liftH G (nodeQ (x[2 * i]?.getD fb) (x[2 * i + 1]?.getD fb))).toArray

/-- **Level `t + 1` of the stored levels is one level up from level `t`.** -/
theorem treeLevelsOC_level_succ (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) :
    ∀ (n : ℕ) (cur : Array Dig) (t : ℕ), t < n →
      ((treeLevelsOC nodeQ fb n cur).run G).getD (t + 1) #[] =
        b1UpVal G nodeQ fb (((treeLevelsOC nodeQ fb n cur).run G).getD t #[])
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, cur, 0, _ => by
    rw [treeLevelsOC_succ_run, List.getD_cons_succ, List.getD_cons_zero, treeLevelsOC_run_head, levelUpOC_run]
    rfl
  | n + 1, cur, t + 1, h => by
    rw [treeLevelsOC_succ_run, List.getD_cons_succ, List.getD_cons_succ]
    exact treeLevelsOC_level_succ G nodeQ fb n _ t (by omega)

theorem b1UpVal_getElem (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (x : Array Dig) (i : ℕ)
    (hi : i < x.size / 2) :
    (b1UpVal G nodeQ fb x)[i]? = some (liftH G (nodeQ (x[2 * i]?.getD fb) (x[2 * i + 1]?.getD fb))) := by
  simp [b1UpVal, List.getElem?_range hi]

end Levels

/-! ## 2. Positions -/

section Pos

/-- The sibling index the opening reads (`ProverCommit.opening`). -/
def sibI (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

/-- The leaf's `c` queries of column `pos`, at offset `off`. -/
def leafPs (c off pos : ℕ) : List ℕ := (List.range c).map fun j => off + (c * pos + j)

/-- The path's node queries from level `t`, `n` levels, in the tree with stored levels `lv` and `dom` leaves. -/
def pathPs (c dom off pos : ℕ) (lv : List (Array Dig)) (t n : ℕ) : List ℕ :=
  (List.range n).map fun u => off + (c * dom + lvlOff lv (t + u) + pos / 2 ^ (t + u + 1))

/-- **The positions of an authentication**: the leaf, then the path's nodes, level by level. -/
def authPs (c dom codeLog off pos : ℕ) (lv : List (Array Dig)) : List ℕ :=
  leafPs c off pos ++ pathPs c dom off pos lv 0 codeLog

theorem pathPs_succ (c dom off pos : ℕ) (lv : List (Array Dig)) (t n : ℕ) :
    pathPs c dom off pos lv t (n + 1) =
      [off + (c * dom + lvlOff lv t + pos / 2 ^ (t + 1))] ++ pathPs c dom off pos lv (t + 1) n := by
  unfold pathPs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  rw [show t + (u + 1) = t + 1 + u by omega]

end Pos

/-! ## 3. The path fold re-asks the committed nodes -/

section Fold

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem jcHOC_queries (G : QB L → Dig) (q : HIn) (h : q.msg.length ≤ L) :
    OC.queries G (jcHOC (L := L) q) = [(q.key, ⟨q.msg, h⟩)] := by
  unfold jcHOC
  rw [dif_pos h]
  rfl

theorem jcHOC_run' (G : QB L → Dig) (q : HIn) (h : q.msg.length ≤ L) :
    (jcHOC (L := L) q).run G = G (q.key, ⟨q.msg, h⟩) := by
  unfold jcHOC
  rw [dif_pos h]
  rfl

theorem qbOf_some (q : HIn) (h : q.msg.length ≤ L) : qbOf (L := L) q = some (q.key, ⟨q.msg, h⟩) := by
  unfold qbOf
  rw [dif_pos h]

theorem liftH_of_fit (G : QB L → Dig) (q : HIn) (h : q.msg.length ≤ L) : liftH G q = G (q.key, ⟨q.msg, h⟩) := by
  unfold liftH
  rw [dif_pos h]

/-- **The path fold re-asks the committed nodes**: from level `t`, with the running value the stored value at
`pos / 2^t` and the path's entries the stored siblings, the fold's queries are the commitment's nodes at
`pathPs … t n`. -/
theorem foldPath_reaskOk (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig)
    (c : ℕ) (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (h64 : 64 ≤ L)
    (pos off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo tag s enc salts))[x]? = some q → log[off + x]? = some q) :
    ∀ (n t : ℕ) (cur : Dig) (path : List Dig), t + n = s.codeLog → path.length = n →
      (∀ u < n, (((treeOC lo tag s enc salts).run G).getD (t + u) #[])[sibI (pos / 2 ^ (t + u))]? = path[u]?) →
      (((treeOC lo tag s enc salts).run G).getD t #[])[pos / 2 ^ t]? = some cur →
      ReaskOk G (pathPs c s.domain off pos ((treeOC lo tag s enc salts).run G) t n)
        (jcFoldPathOC tag cur (pos / 2 ^ t) path) log
  | 0, t, cur, path, _, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    exact reaskOk_of_queries_nil G _ _ log rfl
  | n + 1, t, cur, path, htn, hl, hp, hcur => by
    obtain ⟨sib, rest, rfl⟩ : ∃ sib rest, path = sib :: rest := by
      cases path with
      | nil => simp at hl
      | cons a r => exact ⟨a, r, rfl⟩
    set lv := (treeOC lo tag s enc salts).run G with hlv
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
    -- the node query: children `2i`, `2i+1` of level `t`, `i = j / 2`
    set Q : HIn := if j &&& 1 = 0 then ⟨tag.node, cur.toList ++ sib.toList⟩ else ⟨tag.node, sib.toList ++ cur.toList⟩
      with hQ
    have hQfit : Q.msg.length ≤ L := by
      rw [hQ]
      split_ifs <;> exact nodeQ_fit tag h64 _ _
    have hnode : ∃ (hi : j / 2 < (lv.getD t #[]).size / 2),
        Q = (merkleEnc tag).nodeQ ((lv.getD t #[])[2 * (j / 2)]?.getD (salts 0))
          ((lv.getD t #[])[2 * (j / 2) + 1]?.getD (salts 0)) := by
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
      rw [hlv, treeOC_run_eq, treeLevelsOC_level_succ G _ _ s.codeLog _ t (by omega), ← treeOC_run_eq, ← hlv,
        ← hjdiv, b1UpVal_getElem G _ _ _ _ hi, hQeq]
    show ReaskOk G _ ((jcHOC Q).bind fun d => jcFoldPathOC tag d (j >>> 1) rest) log
    rw [pathPs_succ]
    refine reaskOk_bind G _ _ _ _ log (by rw [jcHOC_queries G Q hQfit]; rfl) ?_ ?_
    · intro i hi1 _
      have hi0 : i = 0 := by simp at hi1; omega
      subst hi0
      have hpos := treeOC_node_getElem lo G tag s enc salts c hc h64 t (j / 2) (by omega) hi
      rw [← hQeq, qbOf_some Q hQfit, hjdiv] at hpos
      have hl := hlog _ _ hpos
      simp only [List.getElem_cons_zero]
      refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
      rw [jcHOC_queries G Q hQfit, List.getD_eq_getElem?_getD, hl]
      rfl
    · rw [jcHOC_run' G Q hQfit, ← liftH_of_fit G Q hQfit, hshift]
      refine foldPath_reaskOk G tag s enc salts c hc h64 pos off log hlog n (t + 1) _ rest (by omega)
        (by simpa using hl) (fun u hu => ?_) hnext
      have := hp (u + 1) (by omega)
      rw [show t + (u + 1) = t + 1 + u by omega] at this
      rw [this]
      rfl

end Fold

/-! ## 4. The authentication -/

section Auth

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem reaskOk_bind_ret {α β : Type} (G : QB L → Dig) (ps : List ℕ) (A : OC (QB L) Dig α) (f : α → β)
    (log : List (QB L)) (h : ReaskOk G ps A log) : ReaskOk G ps (A.bind fun r => .ret (f r)) log := by
  intro i hi hiA
  rw [OC.queries_bind, queries_ret, List.append_nil] at hiA ⊢
  exact h i hi hiA

/-- **The authentication of the honest opening of a committed column re-asks the commitment's queries.** -/
theorem authOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (enc : List (Array Fp))
    (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo (tags s.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (pos off : ℕ) (col : Col) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s enc salts))[x]? = some q → log[off + x]? = some q)
    (hpos : pos < s.domain) (hw : col.words = enc.map fun row => vget row pos) (hs : col.salt = salts pos)
    (hp : ∀ u < col.path.length,
      (((treeOC lo (tags s.role) s enc salts).run G).getD u #[])[sibI (pos / 2 ^ u)]? = col.path[u]?) :
    ReaskOk G (authPs c s.domain s.codeLog off pos ((treeOC lo (tags s.role) s enc salts).run G))
      (authOC lo tags s root pos col) log := by
  unfold authOC
  split_ifs with g1 g2
  · have hpl : col.path.length = s.codeLog := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g2
      exact g2.1
    have hleafQ : OC.queries G (colLeafOC lo (tags s.role) col.words col.salt) =
        OC.queries G (leafF lo (tags s.role) enc salts pos) := by
      rw [hw, hs]
      rfl
    refine reaskOk_bind G _ _ _ _ log (by rw [hleafQ, hc pos hpos]; simp [leafPs]) ?_ ?_
    · intro i hi hiA
      have hic : i < c := by simpa [leafPs] using hi
      rw [hleafQ] at hiA ⊢
      obtain ⟨q, hq⟩ : ∃ q, (OC.queries G (leafF lo (tags s.role) enc salts pos))[i]? = some q :=
        ⟨_, List.getElem?_eq_getElem hiA⟩
      have ht := treeOC_leaf_getElem lo G (tags s.role) s enc salts c hc pos i hpos hic
      rw [hq] at ht
      have hl := hlog _ _ ht
      simp only [leafPs, List.getElem_map, List.getElem_range]
      refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
    · refine reaskOk_bind_ret G _ _ _ log ?_
      have hcur : (((treeOC lo (tags s.role) s enc salts).run G).getD 0 #[])[pos / 2 ^ 0]? =
          some ((colLeafOC lo (tags s.role) col.words col.salt).run G) := by
        rw [treeOC_run_eq, treeLevelsOC_run_head, ocMap_run, pow_zero, Nat.div_one, hw, hs]
        simp [List.getElem?_range hpos, leafF]
      have h := foldPath_reaskOk lo G (tags s.role) s enc salts c hc h64 pos off log hlog s.codeLog 0 _ col.path
        (by omega) hpl (fun u hu => by rw [Nat.zero_add]; exact hp u (by omega)) hcur
      rwa [pow_zero, Nat.div_one] at h
  · exact reaskOk_of_queries_nil G _ _ log rfl
  · exact reaskOk_of_queries_nil G _ _ log rfl

end Auth

/-! ## 5. The honest opening -/

section Opening

/-- A `mapM` in `Option` that succeeds returns, entry by entry, the function's values. -/
theorem b1MapM_some_getElem {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β), l.mapM f = some r →
    r.length = l.length ∧ ∀ u (hu : u < l.length), f l[u] = r[u]?
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := b1MapM_some_getElem f l bs hbs
    refine ⟨by simp [h1], fun u hu => ?_⟩
    cases u with
    | zero => simpa using hb
    | succ u => simpa using h2 u (by simpa using hu)

/-- **The honest opening** (`ProverCommit.opening`) reads the column at `pos` of the stored rows, its salt, and the
sibling of every level below the root. -/
theorem opening_spec (od : OracleData) (pos : ℕ) (col : Col)
    (h : ZK60.Lib.SegmentRun.JHonest.ProverCommit.opening od pos = some col) :
    pos < od.shape.domain ∧ col.words = od.rows.map (fun row => vget row pos) ∧ col.salt = od.salts pos ∧
      ∀ u < col.path.length, (od.tree.getD u #[])[sibI (pos / 2 ^ u)]? = col.path[u]? := by
  unfold ZK60.Lib.SegmentRun.JHonest.ProverCommit.opening at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, path, hm, hcol⟩ := h
  have hpos : pos < od.shape.domain := by
    by_contra hn
    simp [hn] at hg
  cases Option.some.inj hcol
  refine ⟨hpos, rfl, rfl, fun u hu => ?_⟩
  obtain ⟨hlen, hget⟩ := b1MapM_some_getElem _ _ path hm
  have hu' : u < ((od.tree.take od.shape.codeLog).zipIdx).length := by rw [← hlen]; exact hu
  have := hget u hu'
  rw [← this, List.getElem_zipIdx]
  simp only [List.length_zipIdx] at hu'
  simp only [List.getElem_take, Nat.zero_add, sibI]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hu'; omega)]
  rfl

end Opening

/-! ## 6. Fixture and failure fixture -/

section NonVac

/-- **Failure control**: `sibI` reads the right sibling only: at an even index it is the next one, at an odd index the
previous one, and it never reads the position itself. -/
theorem sibI_ne (j : ℕ) : sibI j ≠ j := by
  unfold sibI
  split_ifs with h <;> omega

/-- **Fixture**: in a tree of four leaves at one query per leaf, the authentication of leaf `2` re-asks positions
`2` (its leaf), `4 + 1` (its parent, the second node of level `0`) and `4 + 2 + 0` (the root). -/
theorem authPs_fixture (lv : List (Array Dig)) (hlv : lv = [Array.replicate 4 zeroDig, Array.replicate 2 zeroDig]) :
    authPs 1 4 2 0 2 lv = [2, 5, 6] := by
  subst hlv
  decide

/-- The positions name distinct points (no position is listed twice) at the fixture. -/
theorem authPs_fixture_nodup (lv : List (Array Dig)) (hlv : lv = [Array.replicate 4 zeroDig, Array.replicate 2 zeroDig]) :
    (authPs 1 4 2 0 2 lv).Nodup := by
  rw [authPs_fixture lv hlv]
  decide

/-- **Non-vacuity**: at four leaves and one query per leaf, the authentication of leaf `2` re-asks positions `2`, `5`,
`6`, all distinct; the failure control: the sibling index never names the opened position itself. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (Array Dig)
  premises lv := lv = [Array.replicate 4 zeroDig, Array.replicate 2 zeroDig]
  honestAccepts lv := authPs 1 4 2 0 2 lv = [2, 5, 6] ∧ (authPs 1 4 2 0 2 lv).Nodup ∧ ∀ j, sibI j ≠ j

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, authPs_fixture _ rfl, authPs_fixture_nodup _ rfl, sibI_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth
