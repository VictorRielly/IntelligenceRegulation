/-
D102 step 7, lane J7 tower soundness, record item 2 (c) weights side, first part (session 20): **the first rung's
outgoing weights read in `K`**, the first-rung analogue of the later lane's `LaterWeights.dotK_laterWeights`.

The first rung's BAT (`firstBatchW`, `B6bFirstExec.lean`) builds its outgoing weights `firstW src w ts sc eps point`
(`RdAcc.lean`) from the generator weights `w`: the claim terms `ts`, scaled by `sc·eps·eq(point, row)`, are added on the
data words by `addTerms`, then `maskTargetAdd point sc` is added from `width + pads`. Here:

* `termAmt_canon`, **`foldl_termAmt_toK`** (one column's fold of term contributions read in `K` is its start plus the
  sum of the contributions), **`dotK_addTerms`** (`addTerms` adds, per column `j`, the sum of the terms'
  contributions at `j`: `dotK (addTerms w ts) y = dotK w y + Σ_{j<|w|} (Σ_m termAmt j m)·y j`, for canonical `w` and
  canonical amounts), `addTerms_length`, `addTerms_canon`;
* `amtF` (the scaled terms `firstBatchW` adds), **`dotK_firstW`** (`dotK (firstW ..) y = dotK w y + Σ_{j<width}
  (Σ_m termAmt j (amtF m))·y j + sc·uPre(U's words of y, point)`), `firstW_length`, `firstW_canon`;
* **`termAmt_toK`**: a well-formed term's contribution in `K` is its amount times `eqP` at its point on the offset
  `j − column` inside its span, zero outside (`eqW_eqP`).

No probability bound, no premise beyond canonical inputs and lengths. Witness `nonVacuity`: `addTerms` on one zero word
and one point-free term of span one adds the amount at column 0; the same term contributes zero at column 1.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdAcc
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWeights

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstW

open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec (termAmt addTerms WTerm Shp eqW maskTargetAdd canon_zero toK_zero)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Circuit (GF)
open Finset

/-! ## 1. `addTerms` -/

/-- A term's contribution is canonical when its amount is (a `mul` output, its amount, or zero). -/
theorem termAmt_canon (j : ℕ) (t : WTerm) (ht : t.2.2.2.2.Canon) : (termAmt j t).Canon := by
  unfold termAmt
  split_ifs
  · split
    · exact Fp2.canon_mul _ _
    · exact ht
  · exact canon_zero

theorem addTerms_length (w : List Fp2) (ts : List WTerm) : (addTerms w ts).length = w.length := by
  simp [addTerms]

section Dot

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **One column's fold of term contributions, read in `K`**: its start plus the contributions' sum. -/
theorem foldl_termAmt_toK (j : ℕ) : ∀ (ts : List WTerm) (x : Fp2), x.Canon → (∀ m ∈ ts, m.2.2.2.2.Canon) →
    (ts.foldl (fun s t => s.add (termAmt j t)) x).toK U = x.toK U + (ts.map fun m => (termAmt j m).toK U).sum
  | [], x, _, _ => by simp
  | m :: ts, x, hx, hts => by
    rw [List.foldl_cons, foldl_termAmt_toK j ts _ (ZK60.B6b.TowerExec.canon_add _ _)
      (fun m' hm' => hts m' (List.mem_cons_of_mem _ hm')),
      Fp2.toK_add U _ _ hx (termAmt_canon j m (hts m List.mem_cons_self)), List.map_cons, List.sum_cons]
    ring

theorem addTerms_getD (w : List Fp2) (ts : List WTerm) (j : ℕ) (hj : j < w.length) :
    (addTerms w ts).getD j Fp2.zero = ts.foldl (fun s t => s.add (termAmt j t)) w[j] := by
  simp [addTerms, List.getD_eq_getElem?_getD, hj]

/-- **`addTerms` adds the terms' contributions**, column by column, for canonical words and canonical amounts. -/
theorem dotK_addTerms (w : List Fp2) (ts : List WTerm) (hw : ∀ x ∈ w, x.Canon) (hts : ∀ m ∈ ts, m.2.2.2.2.Canon)
    (y : ℕ → K) :
    dotK U (addTerms w ts) y
      = dotK U w y + ∑ j ∈ range w.length, (ts.map fun m => (termAmt j m).toK U).sum * y j := by
  unfold dotK
  rw [addTerms_length, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [addTerms_getD w ts j hj', foldl_termAmt_toK U j ts _ (hw _ (List.getElem_mem hj')) hts,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  ring

end Dot

theorem addTerms_canon (w : List Fp2) (ts : List WTerm) (hw : ∀ x ∈ w, x.Canon) :
    ∀ x ∈ addTerms w ts, x.Canon := by
  intro x hx
  obtain ⟨⟨a, j⟩, hmem, rfl⟩ := List.mem_map.mp hx
  have ha : a ∈ w := List.fst_mem_of_mem_zipIdx hmem
  dsimp only
  cases ts using List.reverseRecOn with
  | nil => exact hw a ha
  | append_singleton ts m =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ZK60.B6b.TowerExec.canon_add _ _

/-! ## 2. The first rung's outgoing weights -/

/-- The scaled claim terms `firstBatchW` adds: amount `scale·coefficient·eq(point, row)`, `scale = sc·eps`. -/
def amtF (sc eps : Fp2) (point : List Fp2) (m : WTerm) : WTerm :=
  (m.1, m.2.1, m.2.2.1, m.2.2.2.1, ((sc.mul eps).mul m.2.2.2.2).mul (eqW point m.1))

theorem amtF_canon (sc eps : Fp2) (point : List Fp2) (m : WTerm) : (amtF sc eps point m).2.2.2.2.Canon :=
  Fp2.canon_mul _ _

theorem firstW_eq (src : Shp) (w : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) :
    firstW src w ts sc eps point
      = (addTerms (w.take src.width) (ts.map (amtF sc eps point)) ++ w.drop src.width).take (src.width + src.pads)
        ++ TowerExec.addPrefix ((addTerms (w.take src.width) (ts.map (amtF sc eps point)) ++ w.drop src.width).drop
          (src.width + src.pads)) (maskTargetAdd point sc) := rfl

theorem firstW_length (src : Shp) (w : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2)
    (hm : src.width + src.pads + (1 + 2 * point.length) ≤ w.length) :
    (firstW src w ts sc eps point).length = w.length := by
  have hA : (addTerms (w.take src.width) (ts.map (amtF sc eps point)) ++ w.drop src.width).length = w.length := by
    rw [List.length_append, addTerms_length, List.length_take, List.length_drop]
    omega
  rw [firstW_eq, List.length_append, List.length_take, hA]
  show min _ _ + (TowerExec.vadd _ _ ++ _).length = _
  simp only [List.length_append, List.length_take, List.length_drop, vadd_length, maskTargetAdd_length, hA]
  omega

theorem firstW_canon (src : Shp) (w : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2)
    (hw : ∀ x ∈ w, x.Canon) : ∀ x ∈ firstW src w ts sc eps point, x.Canon := by
  have hA : ∀ x ∈ addTerms (w.take src.width) (ts.map (amtF sc eps point)) ++ w.drop src.width, x.Canon := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact addTerms_canon _ _ (fun z hz => hw z (List.mem_of_mem_take hz)) x h
    · exact hw x (List.mem_of_mem_drop h)
  intro x hx
  rw [firstW_eq] at hx
  rcases List.mem_append.mp hx with h | h
  · exact hA x (List.mem_of_mem_take h)
  · exact addPrefix_canon _ _ (fun z hz => hA z (List.mem_of_mem_drop hz)) x h

section DotW

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- **The first rung's outgoing weights read in `K`**: the generator weights' claim, plus on each data word `j <
width` the scaled terms' contributions, plus `sc` times U's mask prefix at the point (U's words from `width + pads`). -/
theorem dotK_firstW (src : Shp) (w : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2)
    (hw : ∀ x ∈ w, x.Canon) (hm : src.width + src.pads + (1 + 2 * point.length) ≤ w.length) (hsc : sc.Canon)
    (y : ℕ → K) :
    dotK U (firstW src w ts sc eps point) y = dotK U w y
      + ∑ j ∈ range src.width, ((ts.map (amtF sc eps point)).map fun m => (termAmt j m).toK U).sum * y j
      + sc.toK U * uPre (fun j => y (src.width + src.pads + j)) (fun j => (point.getD j Fp2.zero).toK U)
        point.length := by
  set A := addTerms (w.take src.width) (ts.map (amtF sc eps point)) ++ w.drop src.width with hAdef
  have htw : (w.take src.width).length = src.width := by rw [List.length_take]; omega
  have hAl : A.length = w.length := by
    rw [hAdef, List.length_append, addTerms_length, List.length_take, List.length_drop]
    omega
  have hAc : ∀ x ∈ A, x.Canon := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact addTerms_canon _ _ (fun z hz => hw z (List.mem_of_mem_take hz)) x h
    · exact hw x (List.mem_of_mem_drop h)
  have hA : dotK U A y = dotK U w y
      + ∑ j ∈ range src.width, ((ts.map (amtF sc eps point)).map fun m => (termAmt j m).toK U).sum * y j := by
    have hw' : dotK U w y = dotK U (w.take src.width) y
        + dotK U (w.drop src.width) (fun n => y ((w.take src.width).length + n)) := by
      conv_lhs => rw [← List.take_append_drop src.width w]
      rw [dotK_append]
    rw [hAdef, dotK_append, addTerms_length, dotK_addTerms U _ _ (fun z hz => hw z (List.mem_of_mem_take hz))
      (fun m hm' => by obtain ⟨m0, -, rfl⟩ := List.mem_map.mp hm'; exact amtF_canon sc eps point m0), hw', htw]
    ring
  have htl : (A.take (src.width + src.pads)).length = src.width + src.pads := by rw [List.length_take]; omega
  have hdrop : ∀ x ∈ A.drop (src.width + src.pads), x.Canon := fun x hx => hAc x (List.mem_of_mem_drop hx)
  have hml : (maskTargetAdd point sc).length ≤ (A.drop (src.width + src.pads)).length := by
    rw [maskTargetAdd_length, List.length_drop]
    omega
  have hsplit : dotK U A y = dotK U (A.take (src.width + src.pads)) y
      + dotK U (A.drop (src.width + src.pads)) (fun n => y (src.width + src.pads + n)) := by
    conv_lhs => rw [← List.take_append_drop (src.width + src.pads) A]
    rw [dotK_append, htl]
  rw [firstW_eq, ← hAdef, dotK_append, dotK_addPrefix U _ _ hml hdrop (maskTargetAdd_canon point sc hsc), htl,
    ← add_assoc, ← hsplit, hA, dotK_maskTargetAdd U hU]

/-- **A well-formed term's contribution in `K`**: inside its span `[column, column + 2^log)`, its amount times `eqP`
at its point on the offset `j − column` (a point-free term: its amount); zero outside. -/
theorem termAmt_toK (j : ℕ) (t : WTerm) (hok : WTerm.ok t = true)
    (hpc : ∀ pt, t.2.2.2.1 = some pt → ∀ x ∈ pt, x.Canon) :
    (termAmt j t).toK U = if t.2.1 ≤ j ∧ j < t.2.1 + 2 ^ t.2.2.1 then
      t.2.2.2.2.toK U * (match t.2.2.2.1 with
        | some pt => eqP (fun i => (pt.getD i Fp2.zero).toK U) t.2.2.1 (j - t.2.1)
        | none => 1)
      else 0 := by
  obtain ⟨r, c, lg, opt, a⟩ := t
  unfold termAmt
  dsimp only
  split_ifs with hs
  · rcases opt with _ | pt
    · dsimp only
      rw [mul_one]
    · dsimp only
      have hl : pt.length = lg := by
        have h' : (pt.length == lg) = true := hok
        exact beq_iff_eq.mp h'
      rw [Fp2.toK_mul U hU, eqW_eqP U hU pt (hpc pt rfl), hl]
  · exact toK_zero U

end DotW

/-! ## Fixtures -/

/-- A point-free term of span one (`log = 0`) at row 0, column 0, amount one. -/
def nvTerm : WTerm := (0, 0, 0, none, Fp2.one)

/-- The component's non-vacuity (gate convention): `addTerms` on one zero word and `nvTerm` adds the amount at column
0 (the result is `[0 + 1]`, not the zero word); `nvTerm` contributes zero at column 1 (outside its span). The module
proves identities, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := WTerm.ok nvTerm = true
  honestAccepts _ := addTerms [Fp2.zero] [nvTerm] = [Fp2.zero.add Fp2.one]
    ∧ addTerms [Fp2.zero] [nvTerm] ≠ [Fp2.zero] ∧ termAmt 1 nvTerm = Fp2.zero

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstW
