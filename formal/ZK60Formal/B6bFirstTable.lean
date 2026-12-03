/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 4, item (c) of the M3 record, in part:
**the bind's source table and U's row built from the opened (extracted) columns, and the code's folded column value
equal to the model's `folded ρ V`**.

The code (paths under `ops/zkp-mvp/gpu-metal/`): at each drawn position the block reads A's column then H's column
(`native.rs:1523-1534`, `B6bFirstExec.lean`'s `oldCols`): `srcCol` on `A.words ++ H.words` with the row weights
`eq(ρ, i)` for `i < a.rows + h.rows` (`fold_source_column`, `joint.rs:181-184` for J's single source): the folded value
`Σ_i eq(ρ, i)·row_i` and U's two lanes (H's last two words). `eq(point, i)` weighs the TOP bit of `i` with `point[0]`
(`wide_claim.rs:259-264`, `B6bTowerExec.lean`'s `eqW`). The model (`binLaterRung`, `B6bTowerSound.lean`) indexes the
rows by `b : Fin k → Bool` and weighs them by `L ρ b = ∏_j bitW (ρ j) (b j)`.

**What is proved.**
* `rowIdx`, `rowIdx_lt`: the row index of `b`, top bit first: `b 0` is the bit `2^(k−1)`.
* `cwB`, `cwB_low`, `cwB_high`, **`sum_cwB`**: the code's weights read through `Nat.testBit`, summed over the
  `2^k` indices, are the model's `L ρ b` summed over the cube at `rowIdx b`.
* **`eqW_toK_cwB`**: `eq(point, i)` read in `K` is `cwB` at `ρ n = point[n]`.
* `colRow`, `srcTab`, `srcURow`: the source table (row `rowIdx b` of the column's words, zero beyond the real rows) and
  U's row (the last two lanes), from any column family `w` (the extracted columns: A's words followed by H's).
* **`srcCol_folded`**, **`srcCol_folded_tab`**: when the code's column read `srcCol` succeeds on `w j` with `rows ≤ 2^k`
  rows, `k = point.length`, the folded value it computes is `(binLaterRung …).folded ρ (srcTab w) j` and its U value
  is `srcURow w j`.

**Not here.** The extracted columns at EVERY position (the table on all of `ι`, from `B6bFirstAH.lean`'s extraction at
the drawn positions and the extractor's columns elsewhere); the coefficient tables `coef` identified with the claims'
terms (`claimTerms`); `xtE`'s planes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstExecSpec

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec
open ZK60.Circuit (gP GF)
open Finset

/-! ## Row indices, top bit first -/

/-- **The row index of `b`**, top bit first: `b 0` weighs `2^(k − 1)`. -/
def rowIdx : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => (if b 0 then 2 ^ k else 0) + rowIdx k (Fin.tail b)

theorem rowIdx_lt : ∀ (k : ℕ) (b : Fin k → Bool), rowIdx k b < 2 ^ k
  | 0, _ => by simp [rowIdx]
  | k + 1, b => by
    have := rowIdx_lt k (Fin.tail b)
    rw [rowIdx, pow_succ]
    split <;> omega

theorem rowIdx_cons (k : ℕ) (a : Bool) (b : Fin k → Bool) :
    rowIdx (k + 1) (Fin.cons a b) = (if a then 2 ^ k else 0) + rowIdx k b := by
  rw [rowIdx, Fin.cons_zero, Fin.tail_cons]

theorem rowIdx_consEquiv (k : ℕ) (a : Bool) (b : Fin k → Bool) :
    rowIdx (k + 1) ((Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) (a, b)) = (if a then 2 ^ k else 0) + rowIdx k b :=
  rowIdx_cons k a b

/-! ## The code's weights, summed over the cube -/

section Weights

variable {K : Type} [Field K]

/-- **The code's row weight of index `i`**: `∏_j bitW (ρ j) (bit k−1−j of i)`. -/
def cwB (ρ : ℕ → K) (k i : ℕ) : K := ∏ j : Fin k, ZK60.B6b.bitW (ρ j) (i.testBit (k - 1 - j))

theorem cwB_low (ρ : ℕ → K) (k i : ℕ) (hi : i < 2 ^ k) :
    cwB ρ (k + 1) i = ZK60.B6b.bitW (ρ 0) false * cwB (fun n => ρ (n + 1)) k i := by
  unfold cwB
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Nat.testBit_lt_two_pow hi]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    have e : k + 1 - 1 - ((Fin.succ j : Fin (k + 1)) : ℕ) = k - 1 - (j : ℕ) := by rw [Fin.val_succ]; omega
    rw [e, Fin.val_succ]

theorem cwB_high (ρ : ℕ → K) (k i : ℕ) (hi : i < 2 ^ k) :
    cwB ρ (k + 1) (2 ^ k + i) = ZK60.B6b.bitW (ρ 0) true * cwB (fun n => ρ (n + 1)) k i := by
  unfold cwB
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    have e : k + 1 - 1 - ((Fin.succ j : Fin (k + 1)) : ℕ) = k - 1 - (j : ℕ) := by rw [Fin.val_succ]; omega
    rw [e, Fin.val_succ, Nat.testBit_two_pow_add_gt (by omega)]

/-- **The code's weights over the `2^k` indices are the model's `L ρ b` over the cube**, at `rowIdx b`. -/
theorem sum_cwB : ∀ (k : ℕ) (ρ : ℕ → K) (f : ℕ → K),
    ∑ i ∈ range (2 ^ k), cwB ρ k i * f i
      = ∑ b : Fin k → Bool, (∏ j : Fin k, ZK60.B6b.bitW (ρ j) (b j)) * f (rowIdx k b)
  | 0, ρ, f => by simp [cwB, rowIdx]
  | k + 1, ρ, f => by
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ i ∈ range (2 ^ k), cwB ρ (k + 1) i * f i
        = ZK60.B6b.bitW (ρ 0) false * ∑ i ∈ range (2 ^ k), cwB (fun n => ρ (n + 1)) k i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [cwB_low ρ k i (Finset.mem_range.mp hi), mul_assoc]
    have h2 : ∑ i ∈ range (2 ^ k), cwB ρ (k + 1) (2 ^ k + i) * f (2 ^ k + i)
        = ZK60.B6b.bitW (ρ 0) true
          * ∑ i ∈ range (2 ^ k), cwB (fun n => ρ (n + 1)) k i * f (2 ^ k + i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [cwB_high ρ k i (Finset.mem_range.mp hi), mul_assoc]
    rw [h1, h2, sum_cwB k (fun n => ρ (n + 1)) f, sum_cwB k (fun n => ρ (n + 1)) (fun i => f (2 ^ k + i)),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.mul_sum, Finset.mul_sum]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, rowIdx_consEquiv, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
        Fin.val_zero, ↓reduceIte, Bool.false_eq_true, zero_add]
      ring
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, rowIdx_consEquiv, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
        Fin.val_zero, ↓reduceIte, Bool.false_eq_true, zero_add]
      ring

end Weights

/-! ## The code's row weight and column read, in `K` -/

section Code

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`eq(point, i)` read in `K` is `cwB`** at `ρ n = point[n]` (`eqW_toK`). -/
theorem eqW_toK_cwB (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (index : ℕ) :
    (eqW point index).toK U = cwB (fun n => (point.getD n Fp2.zero).toK U) point.length index := by
  rw [eqW_toK U hU point hp index, cwB, ← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  have hi : i < point.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
  congr 1
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Fin.val_mk]
    rw [show point.length - 1 - i = point.length - i - 1 by omega]

/-- **Row `r` of an opened column, read in `K`**: its `r`-th base word below `rows`, zero beyond (the cube's zero rows). -/
noncomputable def colRow (rows : ℕ) (words : List Fp) (r : ℕ) : K :=
  if r < rows then ptK (K := K) (words.getD r Fp.zero) else 0

/-- **The source table from a column family** (the extracted columns): row `b` at position `j` is row `rowIdx b` of
`w j`. -/
noncomputable def srcTab {ι : Type} (k rows : ℕ) (w : ι → List Fp) : (Fin k → Bool) → ι → K :=
  fun b j => colRow (K := K) rows (w j) (rowIdx k b)

/-- **U's row from a column family**: the column's two lanes after the real rows. -/
noncomputable def srcURow {ι : Type} (rows : ℕ) (w : ι → List Fp) : ι → K :=
  fun j => (⟨(w j).getD rows Fp.zero, (w j).getD (rows + 1) Fp.zero⟩ : Fp2).toK U

/-- A sum over a zip with `range n`, as a range sum. -/
theorem zip_range_sum (g : ℕ → Fp2) (n : ℕ) (l : List Fp) (hl : l.length = n) (F : Fp2 × Fp → K) :
    ((List.zip ((List.range n).map g) l).map F).sum = ∑ i ∈ range n, F (g i, l.getD i Fp.zero) := by
  have h : (List.zip ((List.range n).map g) l).map F = List.ofFn (fun i : Fin n => F (g i, l.getD i Fp.zero)) := by
    refine List.ext_getElem (by simp [hl]) (fun i h1 h2 => ?_)
    have hi : i < n := by simpa using h2
    simp [List.getD_eq_getElem?_getD, hl, hi]
  rw [h, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => F (g i, l.getD i Fp.zero))]

include hU in
/-- **The code's folded value of one column is the model's sum over the cube**: when `srcCol` succeeds on `words`
with `rows ≤ 2^k` rows and the row weights `eq(point, i)`, `k = point.length`, its folded value is
`Σ_b L ρ b · colRow (rowIdx b)` at `ρ n = point[n]`. -/
theorem srcCol_folded (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ point.length)
    (words : List Fp) (fs u : Fp2) (h : srcCol ((List.range rows).map (eqW point)) rows words = some (fs, u)) :
    fs.toK U = ∑ b : Fin point.length → Bool,
      (∏ j : Fin point.length, ZK60.B6b.bitW ((point.getD j Fp2.zero).toK U) (b j))
        * colRow (K := K) rows words (rowIdx point.length b) := by
  obtain ⟨hlen, hfs, -⟩ := srcCol_toK U ((List.range rows).map (eqW point)) rows words fs u h
  rw [hfs, zip_range_sum (eqW point) rows (words.take rows) (by rw [List.length_take, hlen]; omega)
    (fun p => p.1.toK U * ptK (K := K) p.2)]
  refine Eq.trans ?_ (sum_cwB point.length (fun n => (point.getD n Fp2.zero).toK U) (colRow (K := K) rows words))
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_subset_range.mpr hrows) (fun i _ hni => ?_))
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < rows := Finset.mem_range.mp hi
    rw [eqW_toK_cwB U hU point hp i]
    simp [colRow, hi', List.getD_eq_getElem?_getD, List.getElem?_take]
  · have hni' : ¬ i < rows := fun h' => hni (Finset.mem_range.mpr h')
    simp [colRow, hni']

include hU in
/-- **The code's column read is the model's folded source and U row** (`binLaterRung`'s `folded`, `L ρ b =
∏ bitW (ρ j) (b j)`): at the position `j` of a column family `w`, a successful `srcCol` gives the folded value
`folded ρ (srcTab w) j` and the U value `srcURow w j`. -/
theorem srcCol_folded_tab {ι μ ν : Type} [Fintype ι] [Fintype μ] (point : List Fp2) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin point.length → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ point.length) (w : ι → List Fp)
    (j : ι) (fs u : Fp2) (h : srcCol ((List.range rows).map (eqW point)) rows (w j) = some (fs, u)) :
    fs.toK U = (ZK60.B6b.binLaterRung enc e point.length W uw src upart).folded
        (fun n => (point.getD n Fp2.zero).toK U) (srcTab (K := K) point.length rows w) j
      ∧ u.toK U = srcURow U rows w j := by
  obtain ⟨-, -, hu⟩ := srcCol_toK U ((List.range rows).map (eqW point)) rows (w j) fs u h
  refine ⟨?_, by rw [hu]; rfl⟩
  rw [srcCol_folded U hU point hp rows hrows (w j) fs u h]
  simp only [ZK60.B6b.LaterRung.folded, ZK60.B6b.binLaterRung, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, srcTab]

end Code

end ZK60.B6b.TowerExec
