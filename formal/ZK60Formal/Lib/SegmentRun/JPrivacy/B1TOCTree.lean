/-
Route (b1), D110: positions of a committed tree's node queries, for the verifier re-run's re-queries.

`QLTree.treeLevelsOC` commits a tree once, level by level, one node query per parent. In the tagged twin it is
`ofOC` of it (every node a fresh point), so the verifier's recomputation of a node on an authentication path is a
`reask` at that node's position. This file gives the position:

* `lvlOff lv ℓ`: the number of parents on the levels below `ℓ` (`Σ_{t<ℓ} |lv_t| / 2`).
* `levelUpOC_queries`: one level's log is its map's log.
* **`treeLevelsOC_getElem`**: if every node input fits, the query at position `lvlOff lv ℓ + i` of the commit's log is
  the node query of children `2i`, `2i + 1` of the stored level `ℓ` (`lv` the stored levels,
  `QLTree.treeLevelsOC_run`).
* `treeLevelsOC_length`: the commit asks exactly `lvlOff lv n` queries (every parent of every level).
* `treeLevelsOC_run_head`: the stored levels start with the leaves.

Fixture: a two-level tree over four leaves; the query at position `1` is the parent of leaves `2`, `3`, and the
commit asks three queries. Failure fixture: at two different leaves `0`, `2` that query is not the parent of leaves
`0`, `1` (a position off by one names the wrong node).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCFresh
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree

open ZK60 ZK60.Exec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap hq ocMap_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (levelUpOC treeLevelsOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (qbOf ocMap_hq_getElem ocMap_hq_length)

variable {L : ℕ}

/-- The number of parents on the stored levels below level `ℓ`. -/
def lvlOff : List (Array Dig) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | x :: r, ℓ + 1 => x.size / 2 + lvlOff r ℓ

theorem lvlOff_zero (lv : List (Array Dig)) : lvlOff lv 0 = 0 := by cases lv <;> rfl

theorem levelUpOC_queries (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (cur : Array Dig) :
    OC.queries G (levelUpOC nodeQ fb cur) =
      OC.queries G (ocMap (fun i => hq (L := L) (nodeQ (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)))
        (List.range (cur.size / 2))) := by
  unfold levelUpOC
  rw [OC.queries_bind]
  simp [OC.queries, OC.runLog]

theorem treeLevelsOC_succ_run (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (n : ℕ) (cur : Array Dig) :
    (treeLevelsOC nodeQ fb (n + 1) cur).run G = cur :: (treeLevelsOC nodeQ fb n ((levelUpOC nodeQ fb cur).run G)).run G := by
  simp only [treeLevelsOC, OC.run_bind, OC.run]

theorem treeLevelsOC_succ_queries (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) (n : ℕ) (cur : Array Dig) :
    OC.queries G (treeLevelsOC nodeQ fb (n + 1) cur) =
      OC.queries G (levelUpOC nodeQ fb cur) ++
        OC.queries G (treeLevelsOC nodeQ fb n ((levelUpOC nodeQ fb cur).run G)) := by
  show OC.queries G ((levelUpOC nodeQ fb cur).bind fun up =>
    (treeLevelsOC nodeQ fb n up).bind fun r => OC.ret (cur :: r)) = _
  rw [OC.queries_bind, OC.queries_bind]
  simp [OC.queries, OC.runLog]

theorem treeLevelsOC_run_head (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig) :
    ∀ (n : ℕ) (cur : Array Dig), ((treeLevelsOC nodeQ fb n cur).run G).getD 0 #[] = cur
  | 0, _ => rfl
  | n + 1, cur => by rw [treeLevelsOC_succ_run]; rfl

/-- One level's log has one query per parent when every node input fits. -/
theorem levelUpOC_length (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig)
    (hfit : ∀ a b, (nodeQ a b).msg.length ≤ L) (cur : Array Dig) :
    (OC.queries G (levelUpOC nodeQ fb cur)).length = cur.size / 2 := by
  rw [levelUpOC_queries, ocMap_hq_length G _ _ (fun _ _ => hfit _ _), List.length_range]

/-- **The commit asks every parent of every level once.** -/
theorem treeLevelsOC_length (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig)
    (hfit : ∀ a b, (nodeQ a b).msg.length ≤ L) :
    ∀ (n : ℕ) (cur : Array Dig),
      (OC.queries G (treeLevelsOC nodeQ fb n cur)).length = lvlOff ((treeLevelsOC nodeQ fb n cur).run G) n
  | 0, _ => rfl
  | n + 1, cur => by
    rw [treeLevelsOC_succ_queries, List.length_append, levelUpOC_length G nodeQ fb hfit,
      treeLevelsOC_length G nodeQ fb hfit n, treeLevelsOC_succ_run]
    rfl

/-- **Position of a node in the committed tree's log**: the query at `lvlOff lv ℓ + i` is the node query of children
`2i`, `2i + 1` of stored level `ℓ`. -/
theorem treeLevelsOC_getElem (G : QB L → Dig) (nodeQ : Dig → Dig → HIn) (fb : Dig)
    (hfit : ∀ a b, (nodeQ a b).msg.length ≤ L) :
    ∀ (n : ℕ) (cur : Array Dig) (ℓ i : ℕ), ℓ < n →
      i < (((treeLevelsOC nodeQ fb n cur).run G).getD ℓ #[]).size / 2 →
      (OC.queries G (treeLevelsOC nodeQ fb n cur))[lvlOff ((treeLevelsOC nodeQ fb n cur).run G) ℓ + i]? =
        qbOf (nodeQ ((((treeLevelsOC nodeQ fb n cur).run G).getD ℓ #[])[2 * i]?.getD fb)
          ((((treeLevelsOC nodeQ fb n cur).run G).getD ℓ #[])[2 * i + 1]?.getD fb))
  | 0, _, _, _, hℓ, _ => absurd hℓ (Nat.not_lt_zero _)
  | n + 1, cur, 0, i, _, hi => by
    rw [treeLevelsOC_run_head] at hi ⊢
    rw [treeLevelsOC_succ_queries, lvlOff_zero, Nat.zero_add, List.getElem?_append_left (by rw [levelUpOC_length G nodeQ fb hfit]; exact hi),
      levelUpOC_queries, ocMap_hq_getElem G _ _ (fun _ _ => hfit _ _), List.getElem?_range hi]
    rfl
  | n + 1, cur, ℓ + 1, i, hℓ, hi => by
    rw [treeLevelsOC_succ_run] at hi ⊢
    rw [treeLevelsOC_succ_queries]
    show (OC.queries G (levelUpOC nodeQ fb cur) ++ _)[cur.size / 2 + lvlOff _ ℓ + i]? = _
    rw [Nat.add_assoc, List.getElem?_append_right (by rw [levelUpOC_length G nodeQ fb hfit]; omega),
      levelUpOC_length G nodeQ fb hfit, Nat.add_sub_cancel_left]
    exact treeLevelsOC_getElem G nodeQ fb hfit n _ ℓ i (by omega) hi

/-! ## Fixture and failure fixture -/

/-- A node query keyed by its left child (it fits any `L`). -/
def tNodeQ (a _ : Dig) : HIn := ⟨some a, []⟩

theorem tNodeQ_fit (a b : Dig) : (tNodeQ a b).msg.length ≤ 64 := by simp [tNodeQ]

def tOneDig : Dig := List.Vector.replicate 32 1

/-- **Fixture**: in a two-level tree over leaves `a, b, c, d`, the query at position `1` is the parent of `c, d`. -/
theorem toyTree_pos1 (G : QB 64 → Dig) (a b c d : Dig) :
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[a, b, c, d]))[1]? = qbOf (tNodeQ c d) := by
  have h := treeLevelsOC_getElem G tNodeQ zeroDig tNodeQ_fit 2 #[a, b, c, d] 0 1 (by decide)
    (by rw [treeLevelsOC_run_head]; simp)
  rw [treeLevelsOC_run_head, lvlOff_zero, Nat.zero_add] at h
  simpa using h

/-- The commit asks three queries (two parents, then the root). -/
theorem toyTree_count (G : QB 64 → Dig) (a b c d : Dig) :
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[a, b, c, d])).length = 3 := by
  rw [treeLevelsOC_length G tNodeQ zeroDig tNodeQ_fit, treeLevelsOC_succ_run, treeLevelsOC_succ_run]
  simp [lvlOff, levelUpOC, OC.run_bind, OC.run, ocMap_run]

/-- **Failure fixture**: with leaves `0` and `2` different, the query at position `1` is not the parent of leaves
`0`, `1` (a position off by one names the wrong node). -/
theorem toyTree_pos1_ne (G : QB 64 → Dig) :
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[zeroDig, zeroDig, tOneDig, zeroDig]))[1]?
      ≠ qbOf (tNodeQ zeroDig zeroDig) := by
  rw [toyTree_pos1]
  simp only [qbOf, tNodeQ, List.length_nil, Nat.zero_le, ↓reduceDIte, ne_eq, Option.some.injEq, Prod.mk.injEq,
    Option.some.injEq, and_true]
  decide

/-- **Non-vacuity**: a two-level tree's commit asks three node queries and its position `1` is the parent of the
third and fourth leaves; the failure control: that position is not the first parent when the leaves differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ a b : Dig, (tNodeQ a b).msg.length ≤ 64
  honestAccepts _ := ∀ G : QB 64 → Dig,
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[zeroDig, zeroDig, tOneDig, zeroDig])).length = 3 ∧
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[zeroDig, zeroDig, tOneDig, zeroDig]))[1]? = qbOf (tNodeQ tOneDig zeroDig) ∧
    (OC.queries G (treeLevelsOC tNodeQ zeroDig 2 #[zeroDig, zeroDig, tOneDig, zeroDig]))[1]?
      ≠ qbOf (tNodeQ zeroDig zeroDig)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), tNodeQ_fit, fun G => ⟨toyTree_count G _ _ _ _, toyTree_pos1 G _ _ _ _, toyTree_pos1_ne G⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree
