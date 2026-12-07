/-
The shared query-log model of the honest prover, part 2: Merkle trees committed once, and the leaf rules.

* `treeLevelsOC nodeQ fb n cur`: `ProverCommit.treeLevels` (the stored levels of a tower commitment) by queries, one
  node query per parent; `treeLevelsOC_run` (its value is `treeLevels` under `liftH`), `treeLevelsOC_bounded` (at most
  `cur.size` queries: the parents of every level together).
* `readRoot`, `readPath`: the root and an authentication path READ from stored levels (no query). **The honest
  root and path are the stored ones** (`readRoot_treeLevels`, `readPath_treeLevels`): if `cur` holds `v 0, …,
  v (2^h - 1)`, the root read from `treeLevels … h cur` is `Complete.treeRoot … h v` and the path of `j < 2^h` read from
  it is `Complete.treePath … h v j`. So a computation that commits a tree ONCE answers every later opening of it
  (`HonestOpen.pathOf` recomputes sibling subtrees per opening; the queries are the same set, asked once).
* `LeafOC lr L`: a leaf rule as an oracle computation (`run_eq`: the rule's leaf under `liftH`; budget `bd`), with the
  instances at Profile J v2 (`lrV2OC`, one query, D109) and v1 (`lrV1OC`, two queries).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-leaf level at `L = 64` runs to `[cur, [node]]` and asks its one
node query; it is NOT bounded by `0` (`ncLevels_not_bounded0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBase
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTree

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open private treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Stored levels by queries -/

section Levels

variable {L : ℕ}

/-- One level up: the parent of positions `2i`, `2i + 1` for `i < size / 2`, by one node query each. -/
def levelUpOC (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) : OC (QB L) Dig (Array Dig) :=
  (ocMap (fun i => hq (nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))) (List.range (cur.size / 2))).bind
    fun ys => .ret ys.toArray

theorem levelUpOC_run (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) :
    (levelUpOC nodeQ fb cur).run G = ((List.range (cur.size / 2)).map fun i =>
      liftH G (nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))).toArray := by
  simp only [levelUpOC, OC.run_bind, ocMap_run, hq_run, OC.run]

theorem levelUpOC_bounded (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) :
    (levelUpOC (L := L) nodeQ fb cur).Bounded (cur.size / 2) := by
  have h := OC.Bounded.bind (ocMap_bounded (fun i => hq (L := L) (nodeQ (cur[2 * i]?.getD fb)
      (cur[2 * i + 1]?.getD fb))) 1 (List.range (cur.size / 2)) (fun _ _ => hq_bounded _))
    fun ys => ret_bounded (I := QB L) (O := Dig) ys.toArray 0
  rw [List.length_range] at h
  exact h.mono (by omega)

theorem levelUpOC_size (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) :
    ((levelUpOC nodeQ fb cur).run G).size = cur.size / 2 := by
  rw [levelUpOC_run]
  simp

/-- **`ProverCommit.treeLevels` by queries.** -/
def treeLevelsOC (nodeQ : Dig → Dig → HIn) (fb : Dig) : ℕ → Array Dig → OC (QB L) Dig (List (Array Dig))
  | 0, cur => .ret [cur]
  | n + 1, cur => (levelUpOC nodeQ fb cur).bind fun up =>
      (treeLevelsOC nodeQ fb n up).bind fun r => .ret (cur :: r)

theorem treeLevelsOC_run (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) : ∀ (n : ℕ) (cur : Array Dig),
    (treeLevelsOC nodeQ fb n cur).run G = treeLevels (fun a b => liftH G (nodeQ a b)) fb n cur
  | 0, cur => by
    simp only [treeLevelsOC, OC.run]
    unfold treeLevels
    rfl
  | n + 1, cur => by
    simp only [treeLevelsOC, OC.run_bind, levelUpOC_run, treeLevelsOC_run G nodeQ fb n, OC.run]
    conv_rhs => unfold treeLevels

/-- One level up returns an array of half the size, on any answers. -/
theorem levelUpOC_allRet (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) :
    AllRet (fun up : Array Dig => up.size = cur.size / 2) (levelUpOC (L := L) nodeQ fb cur) :=
  allRet_bind (ocMap_allRet_length _ _) fun ys hys => by
    show ys.toArray.size = cur.size / 2
    rw [List.size_toArray, hys, List.length_range]

theorem treeLevelsOC_bounded (nodeQ : Dig → Dig → HIn) (fb : Dig) : ∀ (n : ℕ) (cur : Array Dig),
    (treeLevelsOC (L := L) nodeQ fb n cur).Bounded cur.size
  | 0, cur => trivial
  | n + 1, cur => by
    show ((levelUpOC nodeQ fb cur).bind fun up =>
      (treeLevelsOC nodeQ fb n up).bind fun r => OC.ret (cur :: r)).Bounded _
    refine (bounded_bind_dep (levelUpOC_bounded nodeQ fb cur) (levelUpOC_allRet nodeQ fb cur)
      (b := cur.size / 2) fun up hup => ?_).mono (by omega)
    have h := OC.Bounded.bind (treeLevelsOC_bounded nodeQ fb n up) fun r =>
      ret_bounded (I := QB L) (O := Dig) (cur :: r) 0
    rw [hup] at h
    exact h.mono (by omega)

end Levels

/-! ## 2. Reading the root and paths from stored levels -/

section Read

/-- The root read from stored levels (the tower commit's `tree.getLast?.bind (·[0]?)`). -/
def readRoot (lv : List (Array Dig)) : Option Dig := lv.getLast?.bind fun xs => xs[0]?

/-- An authentication path read from stored levels: the sibling of the climbing position on every level below the
root, bottom up. -/
def readPath (fb : Dig) : List (Array Dig) → ℕ → List Dig
  | [], _ => []
  | [_], _ => []
  | x :: y :: r, j => x[if j % 2 = 0 then j + 1 else j - 1]?.getD fb :: readPath fb (y :: r) (j / 2)

theorem qlTreeLevels_zero (node : Dig → Dig → Dig) (fb : Dig) (cur : Array Dig) :
    treeLevels node fb 0 cur = [cur] := by
  unfold treeLevels
  rfl

theorem qlTreeLevels_succ (node : Dig → Dig → Dig) (fb : Dig) (n : ℕ) (cur : Array Dig) :
    treeLevels node fb (n + 1) cur = cur :: treeLevels node fb n (((List.range (cur.size / 2)).map fun i =>
      node (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)).toArray) := by
  conv_lhs => unfold treeLevels

theorem qlTreeLevels_cons (node : Dig → Dig → Dig) (fb : Dig) (n : ℕ) (cur : Array Dig) :
    ∃ r, treeLevels node fb n cur = cur :: r := by
  cases n with
  | zero => exact ⟨[], qlTreeLevels_zero node fb cur⟩
  | succ n => exact ⟨_, qlTreeLevels_succ node fb n cur⟩

/-- The parent level of a level holding `v 0, …, v (2^(h+1) - 1)` holds the parents of `v`. -/
theorem levelUp_spec {Q S Col : Type} (M : ZK60.Sound.MerkleEnc Q Dig S Col) (H : Q → Dig) (fb : Dig) (h : ℕ)
    (cur : Array Dig) (v : ℕ → Dig) (hs : cur.size = 2 ^ (h + 1)) (hv : ∀ i < 2 ^ (h + 1), cur[i]? = some (v i)) :
    let up := ((List.range (cur.size / 2)).map fun i =>
      H (M.nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))).toArray
    up.size = 2 ^ h ∧ ∀ i < 2 ^ h, up[i]? = some (H (M.nodeQ (v (2 * i)) (v (2 * i + 1)))) := by
  intro up
  have hhalf : cur.size / 2 = 2 ^ h := by rw [hs, pow_succ]; omega
  refine ⟨by simp [up, hhalf], fun i hi => ?_⟩
  have h1 : 2 * i < 2 ^ (h + 1) := by rw [pow_succ]; omega
  have h2 : 2 * i + 1 < 2 ^ (h + 1) := by rw [pow_succ]; omega
  have hi' : i < cur.size / 2 := by omega
  simp only [up, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi', Option.map_some, hv _ h1,
    hv _ h2, Option.getD_some]

/-- **The stored root is the honest root.** -/
theorem readRoot_treeLevels {Q S Col : Type} (M : ZK60.Sound.MerkleEnc Q Dig S Col) (H : Q → Dig) (fb : Dig) :
    ∀ (h : ℕ) (cur : Array Dig) (v : ℕ → Dig), cur.size = 2 ^ h → (∀ i < 2 ^ h, cur[i]? = some (v i)) →
      readRoot (treeLevels (fun a b => H (M.nodeQ a b)) fb h cur) = some (ZK60.Complete.treeRoot M H h v)
  | 0, cur, v, _, hv => by
    rw [qlTreeLevels_zero]
    simp only [readRoot, List.getLast?_singleton, Option.bind_some]
    rw [hv 0 (by simp)]
    rfl
  | h + 1, cur, v, hs, hv => by
    obtain ⟨hus, huv⟩ := levelUp_spec M H fb h cur v hs hv
    rw [qlTreeLevels_succ]
    obtain ⟨r, hr⟩ := qlTreeLevels_cons (fun a b => H (M.nodeQ a b)) fb h (((List.range (cur.size / 2)).map fun i =>
      H (M.nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))).toArray)
    have ih := readRoot_treeLevels M H fb h _ (fun i => H (M.nodeQ (v (2 * i)) (v (2 * i + 1)))) hus huv
    rw [hr] at ih ⊢
    simp only [readRoot, List.getLast?_cons_cons] at ih ⊢
    rw [ih]
    rfl

/-- **The stored path is the honest path** of every position `j < 2^h`. -/
theorem readPath_treeLevels {Q S Col : Type} (M : ZK60.Sound.MerkleEnc Q Dig S Col) (H : Q → Dig) (fb : Dig) :
    ∀ (h : ℕ) (cur : Array Dig) (v : ℕ → Dig) (j : ℕ), cur.size = 2 ^ h → (∀ i < 2 ^ h, cur[i]? = some (v i)) →
      j < 2 ^ h → readPath fb (treeLevels (fun a b => H (M.nodeQ a b)) fb h cur) j = ZK60.Complete.treePath M H h v j
  | 0, cur, v, j, _, _, _ => by
    rw [qlTreeLevels_zero]
    rfl
  | h + 1, cur, v, j, hs, hv, hj => by
    obtain ⟨hus, huv⟩ := levelUp_spec M H fb h cur v hs hv
    rw [qlTreeLevels_succ]
    obtain ⟨r, hr⟩ := qlTreeLevels_cons (fun a b => H (M.nodeQ a b)) fb h (((List.range (cur.size / 2)).map fun i =>
      H (M.nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb))).toArray)
    have hj2 : j / 2 < 2 ^ h := by rw [pow_succ] at hj; omega
    have ih := readPath_treeLevels M H fb h _ (fun i => H (M.nodeQ (v (2 * i)) (v (2 * i + 1)))) (j / 2) hus huv hj2
    rw [hr] at ih ⊢
    rw [readPath, ih]
    have hsib : cur[if j % 2 = 0 then j + 1 else j - 1]?.getD fb = (if j % 2 = 0 then v (j + 1) else v (j - 1)) := by
      by_cases hp : j % 2 = 0
      · have : j + 1 < 2 ^ (h + 1) := by rw [pow_succ] at hj ⊢; omega
        simp only [hp, ↓reduceIte, hv _ this, Option.getD_some]
      · have : j - 1 < 2 ^ (h + 1) := by omega
        simp only [hp, ↓reduceIte, hv _ this, Option.getD_some]
    rw [hsib]
    rfl

end Read

/-! ## 3. Leaf rules as oracle computations -/

section Leaf

/-- **A leaf rule as an oracle computation**: its run is the rule's leaf under `liftH`, within `bd` queries. -/
structure LeafOC (lr : LeafRule) (L : ℕ) where
  oc : MTag → Dig → List UInt8 → OC (QB L) Dig Dig
  run_eq : ∀ (G : QB L → Dig) (tag : MTag) (s : Dig) (b : List UInt8), (oc tag s b).run G = lr.leaf (liftH G) tag s b
  bd : ℕ
  bounded : ∀ (tag : MTag) (s : Dig) (b : List UInt8), (oc tag s b).Bounded bd

variable {L : ℕ}

/-- **Profile J v2 (D109)**: one keyed query `H(tag.leaf; salt ‖ bytes)`. -/
def lrV2OC : LeafOC lrV2 L where
  oc tag s b := hq ⟨tag.leaf, s.toList ++ b⟩
  run_eq G _ _ _ := hq_run G _
  bd := 1
  bounded _ _ _ := hq_bounded _

/-- Profile J v1: the column digest, then the salted leaf (two queries). -/
def lrV1OC : LeafOC lrV1 L where
  oc tag s b := (hq ⟨tag.col, b⟩).bind fun d => hq ⟨tag.leaf, d.toList ++ s.toList⟩
  run_eq G _ _ _ := by
    rw [OC.run_bind, hq_run, hq_run]
    rfl
  bd := 2
  bounded _ _ _ := OC.Bounded.bind (hq_bounded _) fun _ => hq_bounded _

/-- The leaf of a column (`LeafRuleExec.colLeafR`) by the rule's computation. -/
def colLeafOC {lr : LeafRule} (lo : LeafOC lr L) (tag : MTag) (col : List Fp) (salt : Dig) : OC (QB L) Dig Dig :=
  lo.oc tag salt (colBytes col)

theorem colLeafOC_run {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (col : List Fp)
    (salt : Dig) : (colLeafOC lo tag col salt).run G = LeafRuleExec.colLeafR lr (liftH G) tag col salt :=
  lo.run_eq G tag salt (colBytes col)

theorem colLeafOC_bounded {lr : LeafRule} (lo : LeafOC lr L) (tag : MTag) (col : List Fp) (salt : Dig) :
    (colLeafOC lo tag col salt).Bounded lo.bd := lo.bounded tag salt (colBytes col)

end Leaf

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: one level over two leaves asks its node query (it is not bounded by `0`). -/
theorem ncLevels_not_bounded0 (a b : Dig) :
    ¬ (treeLevelsOC (L := 64) (fun _ _ => qlNcQ) zeroDig 1 #[a, b]).Bounded 0 := by
  simp [treeLevelsOC, levelUpOC, ocMap, hq, liftHashOC, qlNcQ, OC.bind, OC.Bounded]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig × Dig
  premises p := p = (zeroDig, zeroDig)
  honestAccepts p := (treeLevelsOC (L := 64) (fun _ _ => qlNcQ) zeroDig 1 #[p.1, p.2]).Bounded 2
    ∧ ¬ (treeLevelsOC (L := 64) (fun _ _ => qlNcQ) zeroDig 1 #[p.1, p.2]).Bounded 0
    ∧ ∀ G : QB 64 → Dig, ((lrV2OC (L := 64)).oc ⟨none, none, none⟩ p.1 []).run G = liftH G ⟨none, p.1.toList ++ []⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig, zeroDig), rfl, treeLevelsOC_bounded _ _ 1 _, ncLevels_not_bounded0 _ _,
    fun G => (lrV2OC (L := 64)).run_eq G _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTree
