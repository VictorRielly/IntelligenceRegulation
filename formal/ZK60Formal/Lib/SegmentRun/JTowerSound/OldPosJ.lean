/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, a link of part (1): **the BAT pairs'
positions are the opened positions** (`BatFinJ.batFin_J`'s named link `hgp`), discharged from the executable's
column loop.

The column loop `oldCols` (`native.rs:1520-1534`) maps the zipped positions and opened columns to the generator pairs
`(position, folded value, U value)`, so pair `q`'s position IS position `q`:

* `mapM_zip_fst`: an accepting `mapM` over `zip as bs` whose step keeps the first component returns, at every index
  below its length, the first list's entry;
* **`oldCols_fst`**: an accepting `oldCols` at the positions `pos` has pair `q`'s position `pos[q]` (`q < |gens|`);
* **`hgp_of_oldCols`**: `batFin_J`'s `hgp` at `t` pairs, from an accepting `oldCols` at the positions `posE` with
  `|gens| = t`.

No probability bound, no new premise. Witness `nonVacuity`: on `zip [5, 7] [0, 0]` the step `fun x => some (x.1, x.2)`
returns pair `1` at position `7`; the failure fixture: the step `fun x => some (x.1 + 1, x.2)` (it does not keep the
first component) returns `8` there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatAliveJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.OldPosJ

open ZK60.Exec
open ZK60.B6b.TowerExec (Role FirstGeo OldCol oldCols)
open ZK60.Lib.SegmentRun.JTower

/-- **An accepting `mapM` over a zip whose step keeps the first component** returns the first list's entries as its
first components. -/
theorem mapM_zip_fst {α β γ : Type} (f : α × β → Option (α × γ)) (hf : ∀ x y, f x = some y → y.1 = x.1)
    (d : α × γ) (a0 : α) :
    ∀ (as : List α) (bs : List β) (r : List (α × γ)), (List.zip as bs).mapM f = some r →
      ∀ i, i < r.length → (r.getD i d).1 = as.getD i a0
  | [], bs, r, h, i, hi => by
    rw [List.zip_nil_left, List.mapM_nil] at h
    have e : (some [] : Option (List (α × γ))) = some r := h
    cases e
    simp at hi
  | a :: as, [], r, h, i, hi => by
    rw [List.zip_nil_right, List.mapM_nil] at h
    have e : (some [] : Option (List (α × γ))) = some r := h
    cases e
    simp at hi
  | a :: as, b :: bs, r, h, i, hi => by
    rw [List.zip_cons_cons] at h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases i with _ | i
    · rw [List.getD_cons_zero, List.getD_cons_zero]
      exact hf _ _ hy
    · rw [List.getD_cons_succ, List.getD_cons_succ]
      exact mapM_zip_fst f hf d a0 as bs ys hys i (by simp at hi; omega)

variable (H : HIn → Dig)

/-- **An accepting column loop's pair `q` is at position `q`.** -/
theorem oldCols_fst (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ)
    (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags G aRoot hRoot point pos cols = some gens) (q : ℕ) (hq : q < gens.length) :
    (gens.getD q gd0).1 = pos.getD q 0 := by
  unfold oldCols at h
  refine mapM_zip_fst _ ?_ gd0 0 pos cols gens h q hq
  intro x y hxy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hxy
  obtain ⟨_, _, _, _, _, _, fu, _, rfl⟩ := hxy
  rfl

/-- **`batFin_J`'s `hgp`** from an accepting column loop at the opened positions `posE` with `t` pairs. -/
theorem hgp_of_oldCols (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (posE : List ℕ)
    (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags G aRoot hRoot point posE cols = some gens) (t : ℕ) (hgl : gens.length = t) :
    ∀ q : Fin t, (gens.getD q gd0).1 = posE.getD q 0 :=
  fun q => oldCols_fst H tags G aRoot hRoot point posE cols gens h q (by omega)

/-- The component's non-vacuity (gate convention, module header). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (List.zip [5, 7] [0, 0]).mapM (fun x : ℕ × ℕ => some (x.1, x.2)) = some [(5, 0), (7, 0)]
  honestAccepts _ := (([(5, 0), (7, 0)] : List (ℕ × ℕ)).getD 1 (0, 0)).1 = ([5, 7] : List ℕ).getD 1 0
    ∧ (List.zip [5, 7] [0, 0]).mapM (fun x : ℕ × ℕ => some (x.1 + 1, x.2)) = some [(6, 0), (8, 0)]
    ∧ (([(6, 0), (8, 0)] : List (ℕ × ℕ)).getD 1 (0, 0)).1 ≠ ([5, 7] : List ℕ).getD 1 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, mapM_zip_fst (fun x : ℕ × ℕ => some (x.1, x.2)) (fun x y h => by cases h; rfl) (0, 0) 0 [5, 7] [0, 0]
    [(5, 0), (7, 0)] rfl 1 (by decide), rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.OldPosJ
