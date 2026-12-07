/-
Honest completeness of the B6b tower, part 7: the prover's dense initial weights (`ProverTower.initialWeights`).

The first rungs' honest prover folds the DENSE coefficient vector `initialWeights g ts` (every term's span written
into its row), while the verifier's first-rung BAT adds the SPARSE terms with `addTerms` (`FirstW.dotK_firstW`).
Here, in every `K` with `U² = 7`:

* `dotK_modify`, `modify_canon`: one `Array.modify` adds one word's claim;
* `foldl_spanStep`, `foldl_termStep`, **`dotK_initialWeights`**: the dense weights' claim on a cell reading `y` is the
  sum over the terms of `Σ_{j < 2^log} termAmt (column + j)·y(row·width + column + j)`;
* `sum_rows_cols`: a row-major double sum is one sum over the cells;
* **`dense_fold`**: the row-weighted dense columns (`LaterWeights.coeff_padded_toK`'s form) paired with a column
  reading are the terms' spans weighted by `eqP` at their rows;
* **`sparse_span`**: a term's contributions over a row of width `W` are those over its span.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBase
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstW

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerDense

open Finset
open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (termAmt_canon)

/-- One span step of `initialWeights`: add the term's contribution at column `column + j` of its row. -/
def spanStep (w : ℕ) (t : WTerm) (vec : Array Fp2) (j : ℕ) : Array Fp2 :=
  vec.modify (t.1 * w + (t.2.1 + j)) (fun x => x.add (termAmt (t.2.1 + j) t))

/-- One term step of `initialWeights`: its whole span. -/
def termStep (w : ℕ) (vec : Array Fp2) (t : WTerm) : Array Fp2 := (List.range (2 ^ t.2.2.1)).foldl (spanStep w t) vec

theorem toList_getD (a : Array Fp2) (n : ℕ) : a.toList.getD n Fp2.zero = a[n]?.getD Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem modify_canon (a : Array Fp2) (i : ℕ) (x : Fp2) (hc : ∀ z ∈ a.toList, z.Canon) :
    ∀ z ∈ (a.modify i (fun z => z.add x)).toList, z.Canon := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
  rw [Array.getElem_toList, Array.getElem_modify]
  split_ifs
  · exact Fp2.canon_add _ _
  · exact hc _ (Array.getElem_mem_toList _)

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- One `modify` adds one word's claim. -/
theorem dotK_modify (a : Array Fp2) (i : ℕ) (x : Fp2) (hi : i < a.size) (ha : ∀ z ∈ a.toList, z.Canon)
    (hx : x.Canon) (y : ℕ → K) :
    dotK U (a.modify i (fun z => z.add x)).toList y = dotK U a.toList y + x.toK U * y i := by
  have hc : (a[i]'hi).Canon := ha _ (Array.getElem_mem_toList hi)
  unfold dotK
  rw [Array.length_toList, Array.length_toList, Array.size_modify]
  have hs : ∀ n ∈ range a.size, ((a.modify i (fun z => z.add x)).toList.getD n Fp2.zero).toK U * y n =
      (a.toList.getD n Fp2.zero).toK U * y n + if i = n then x.toK U * y n else 0 := by
    intro n _
    rw [toList_getD, toList_getD, Array.getElem?_modify]
    split_ifs with h1
    · subst h1
      rw [Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some,
        Fp2.toK_add U _ _ hc hx]
      ring
    · ring
  rw [sum_congr rfl hs, sum_add_distrib, sum_ite_eq (range a.size) i, if_pos (mem_range.mpr hi)]

/-- A term's claim: its span's contributions on the cell reading. -/
def termSum (w : ℕ) (y : ℕ → K) (t : WTerm) : K :=
  ∑ j ∈ range (2 ^ t.2.2.1), (termAmt (t.2.1 + j) t).toK U * y (t.1 * w + (t.2.1 + j))

theorem foldl_spanStep (w : ℕ) (t : WTerm) (ht : t.2.2.2.2.Canon) (y : ℕ → K) :
    ∀ (l : List ℕ) (a : Array Fp2), (∀ j ∈ l, t.1 * w + (t.2.1 + j) < a.size) → (∀ z ∈ a.toList, z.Canon) →
      (l.foldl (spanStep w t) a).size = a.size ∧ (∀ z ∈ (l.foldl (spanStep w t) a).toList, z.Canon) ∧
      dotK U (l.foldl (spanStep w t) a).toList y =
        dotK U a.toList y + (l.map fun j => (termAmt (t.2.1 + j) t).toK U * y (t.1 * w + (t.2.1 + j))).sum
  | [], a, _, hc => ⟨rfl, hc, by simp⟩
  | j :: l, a, hl, hc => by
    have hj := hl j List.mem_cons_self
    have hsz : (spanStep w t a j).size = a.size := Array.size_modify
    have hc' := modify_canon a (t.1 * w + (t.2.1 + j)) (termAmt (t.2.1 + j) t) hc
    obtain ⟨h1, h2, h3⟩ := foldl_spanStep w t ht y l (spanStep w t a j)
      (fun j' hj' => by rw [hsz]; exact hl j' (List.mem_cons_of_mem _ hj')) hc'
    refine ⟨by rw [List.foldl_cons, h1, hsz], by rw [List.foldl_cons]; exact h2, ?_⟩
    rw [List.foldl_cons, h3]
    unfold spanStep
    rw [dotK_modify U a _ _ hj hc (termAmt_canon _ _ ht) y, List.map_cons, List.sum_cons]
    ring

theorem foldl_termStep (w R : ℕ) (y : ℕ → K) :
    ∀ (ts : List WTerm) (a : Array Fp2), a.size = R * w → (∀ t ∈ ts, t.1 < R ∧ t.2.1 + 2 ^ t.2.2.1 ≤ w) →
      (∀ t ∈ ts, t.2.2.2.2.Canon) → (∀ z ∈ a.toList, z.Canon) →
      (ts.foldl (termStep w) a).size = R * w ∧ (∀ z ∈ (ts.foldl (termStep w) a).toList, z.Canon) ∧
      dotK U (ts.foldl (termStep w) a).toList y = dotK U a.toList y + (ts.map (termSum U w y)).sum
  | [], a, hs, _, _, hc => ⟨hs, hc, by simp⟩
  | t :: ts, a, hs, hb, hts, hc => by
    obtain ⟨hr, hcw⟩ := hb t List.mem_cons_self
    have hidx : ∀ j ∈ List.range (2 ^ t.2.2.1), t.1 * w + (t.2.1 + j) < a.size := by
      intro j hj
      have hj' := List.mem_range.mp hj
      have hle : (t.1 + 1) * w ≤ R * w := Nat.mul_le_mul_right _ hr
      rw [hs]
      nlinarith
    obtain ⟨g1, g2, g3⟩ := foldl_spanStep U w t (hts t List.mem_cons_self) y _ a hidx hc
    obtain ⟨h1, h2, h3⟩ := foldl_termStep w R y ts (termStep w a t) (by unfold termStep; rw [g1, hs])
      (fun t' ht' => hb t' (List.mem_cons_of_mem _ ht')) (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) g2
    refine ⟨by rw [List.foldl_cons]; exact h1, by rw [List.foldl_cons]; exact h2, ?_⟩
    rw [List.foldl_cons, h3]
    unfold termStep
    rw [g3, List.map_cons, List.sum_cons, list_sum_range]
    unfold termSum
    ring

/-- **The dense initial weights' claim** on a cell reading `y`: the sum over the terms of their spans'
contributions; `rows·width` canonical words. -/
theorem dotK_initialWeights (g : Shp) (ts : List WTerm) (w : List Fp2)
    (h : ProverTower.initialWeights g ts = some w) (hts : ∀ t ∈ ts, t.2.2.2.2.Canon) (y : ℕ → K) :
    w.length = g.rows * g.width ∧ (∀ z ∈ w, z.Canon) ∧ dotK U w y = (ts.map (termSum U g.width y)).sum := by
  have hall : (ts.all fun t => decide (t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width)) = true := by
    cases hc : (ts.all fun t => decide (t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width))
    · exfalso
      unfold ProverTower.initialWeights at h
      rw [hc] at h
      simp [guard] at h
    · rfl
  have hb : ∀ t ∈ ts, t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp hall t ht)
  have he : ProverTower.initialWeights g ts =
      some (ts.foldl (termStep g.width) (Array.replicate (g.rows * g.width) Fp2.zero)).toList := by
    unfold ProverTower.initialWeights
    rw [hall]
    rfl
  have hw : w = (ts.foldl (termStep g.width) (Array.replicate (g.rows * g.width) Fp2.zero)).toList :=
    Option.some.inj (h.symm.trans he)
  have hz : ∀ z ∈ (Array.replicate (g.rows * g.width) Fp2.zero).toList, z.Canon := by
    intro z hz
    rw [Array.toList_replicate, List.mem_replicate] at hz
    rw [hz.2]
    exact Fp2.canon_zero
  obtain ⟨h1, h2, h3⟩ := foldl_termStep U g.width g.rows y ts _ (Array.size_replicate) hb hts hz
  subst hw
  refine ⟨by rw [Array.length_toList, h1], h2, ?_⟩
  rw [h3, Array.toList_replicate, dotK_replicate, zero_add]

/-- A row-major double sum is one sum over the cells. -/
theorem sum_rows_cols (W : ℕ) (f : ℕ → K) : ∀ R : ℕ,
    ∑ r ∈ range R, ∑ i ∈ range W, f (r * W + i) = ∑ n ∈ range (R * W), f n
  | 0 => by simp
  | R + 1 => by
    rw [sum_range_succ, sum_rows_cols W f R, Nat.succ_mul, sum_range_add]

/-- **The row-weighted dense columns**, paired with a column reading `y'`, are the terms' spans weighted by `eqP` at
their rows. -/
theorem dense_fold (g : Shp) (ts : List WTerm) (w : List Fp2) (h : ProverTower.initialWeights g ts = some w)
    (hts : ∀ t ∈ ts, t.2.2.2.2.Canon) (hb : ∀ t ∈ ts, t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width)
    (ρ : ℕ → K) (k : ℕ) (y' : ℕ → K) :
    ∑ i ∈ range g.width, (∑ r ∈ range g.rows, eqP ρ k r * (w.getD (r * g.width + i) Fp2.zero).toK U) * y' i =
      (ts.map fun t => eqP ρ k t.1 *
        ∑ j ∈ range (2 ^ t.2.2.1), (termAmt (t.2.1 + j) t).toK U * y' (t.2.1 + j)).sum := by
  set yh : ℕ → K := fun n => eqP ρ k (n / g.width) * y' (n % g.width) with hyh
  obtain ⟨hl, -, hd⟩ := dotK_initialWeights U g ts w h hts yh
  have lhs : ∑ i ∈ range g.width, (∑ r ∈ range g.rows, eqP ρ k r * (w.getD (r * g.width + i) Fp2.zero).toK U) * y' i
      = dotK U w yh := by
    unfold dotK
    rw [hl, ← sum_rows_cols g.width _ g.rows]
    simp only [sum_mul]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hWp : 0 < g.width := by omega
    have hdiv : (r * g.width + i) / g.width = r := by
      rw [show r * g.width + i = i + g.width * r by ring, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hi',
        Nat.zero_add]
    have hmod : (r * g.width + i) % g.width = i := by
      rw [show r * g.width + i = i + g.width * r by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
    simp only [hyh, hdiv, hmod]
    ring
  rw [lhs, hd]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨-, hcw⟩ := hb t ht
  unfold termSum
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hlt : t.2.1 + j < g.width := by omega
  have hWp : 0 < g.width := by omega
  have hdiv : (t.1 * g.width + (t.2.1 + j)) / g.width = t.1 := by
    rw [show t.1 * g.width + (t.2.1 + j) = (t.2.1 + j) + g.width * t.1 by ring, Nat.add_mul_div_left _ _ hWp,
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (t.1 * g.width + (t.2.1 + j)) % g.width = t.2.1 + j := by
    rw [show t.1 * g.width + (t.2.1 + j) = (t.2.1 + j) + g.width * t.1 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
  simp only [hyh, hdiv, hmod]
  ring

/-- **A term's contributions over a row of width `W`** are those over its span (`termAmt` is zero outside). -/
theorem sparse_span (t : WTerm) (W : ℕ) (hcw : t.2.1 + 2 ^ t.2.2.1 ≤ W) (y : ℕ → K) :
    ∑ j ∈ range W, (termAmt j t).toK U * y j =
      ∑ j ∈ range (2 ^ t.2.2.1), (termAmt (t.2.1 + j) t).toK U * y (t.2.1 + j) := by
  have h1 : ∑ j ∈ Ico t.2.1 (t.2.1 + 2 ^ t.2.2.1), (termAmt j t).toK U * y j =
      ∑ j ∈ range (2 ^ t.2.2.1), (termAmt (t.2.1 + j) t).toK U * y (t.2.1 + j) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [← h1]
  symm
  refine sum_subset (fun j hj => ?_) (fun j hj hn => ?_)
  · have := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  · have hout : ¬ (t.2.1 ≤ j ∧ j < t.2.1 + 2 ^ t.2.2.1) := fun h' => hn (mem_Ico.mpr h')
    have hz : termAmt j t = Fp2.zero := by
      unfold termAmt
      rw [if_neg hout]
    rw [hz, Fp2.toK_zero U, zero_mul]

end K

/-! ## Non-vacuity: one point-free term of span one, written densely -/

private def tdTerm : WTerm := (1, 0, 0, none, Fp2.one)
private def tdS : Shp := ⟨.joint, 2, 2, 1, 1, 3⟩

theorem initialWeights_fixture :
    ProverTower.initialWeights tdS [tdTerm] = some [Fp2.zero, Fp2.zero, Fp2.one, Fp2.zero] := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tdTerm.1 < tdS.rows ∧ tdTerm.2.1 + 2 ^ tdTerm.2.2.1 ≤ tdS.width
  honestAccepts _ := ProverTower.initialWeights tdS [tdTerm] = some [Fp2.zero, Fp2.zero, Fp2.one, Fp2.zero]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), ⟨by decide, by decide⟩, initialWeights_fixture⟩

end ZK60.Lib.SegmentRun.JHonest.TowerDense
