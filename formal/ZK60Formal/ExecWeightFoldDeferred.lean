/-
The verifier's folds of a public `int8` weight matrix (`zkp-core/src/mle.rs`, `fold_rows_i8` lines 157–180 and
`fold_cols_i8` lines 182–200): the default form (`fold_rows_deferred` lines 245–280, `fold_cols_deferred` lines
295–319: exact integer sums of the raw coefficient words, one reduction per output) is the per-element field form
(lines 165–179 and 190–199) as `Fp2` WORDS, for every shape and with the switch on or off.

* §1 the models: one output (`wfDeferredOut`, `wfFieldOut`) and the two matrix-level functions (`wfFoldRows`,
  `wfFoldCols`), the switch a `Bool` argument and the `None` fall-through modelled;
* §2 no overflow: every product and every partial sum lies in `[-2^127, 2^127)` (`wf_term_bound`,
  `wf_partial_bound`), and the argument of `from_u128` is below `2^128` (`wf_reduce_arg_bound`);
* §3 the core theorem `wf_out_eq` (one output);
* §4 the matrix-level theorems `wf_foldRows_eq`, `wf_foldCols_eq`;
* §5 a bridge toward `foldTab`'s form, `wf_fieldOut_wsumF`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecMle
import ZK60Formal.ExecOpeningSparse
import ZK60Formal.BlockHostPub

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Circuit (gP GF)
open ZK60.Exec.Block.Join.W16 (wordGF wsumF)

/-! ## 1. The models

One output is a function of the list of `(matrix value, coefficient word)` pairs in the Rust's order: the value is the
`i8` read as an integer (the closure `|v| v as i64`, then `as i128`), the word the `Fp2` it multiplies. -/

/-- **One step of the integer accumulation** (`fold_rows_deferred` lines 268–273, `fold_cols_deferred` lines
311–316): `if v == 0 { continue; }`, else `sum.0 += wi.c0.0 as i128 * v; sum.1 += wi.c1.0 as i128 * v`. The raw `u64`
word of each component is read by `.v.toNat` (no reduction, no canonicity). The Rust adds in `i128`; this model adds
in `ℤ`. They agree because no product and no partial sum leaves `[-2^127, 2^127)` (§2: `wf_term_bound`,
`wf_partial_bound`), so no `i128` operation wraps. -/
def wfDefStep (s : ℤ × ℤ) (p : ℤ × Fp2) : ℤ × ℤ :=
  if p.1 = 0 then s else (s.1 + (p.2.c0.v.toNat : ℤ) * p.1, s.2 + (p.2.c1.v.toNat : ℤ) * p.1)

/-- The two sums of one output, from `(0i128, 0i128)` (line 265 `[(0i128, 0i128); 256]`, line 310), over the pairs
in order. -/
def wfDefSums (L : List (ℤ × Fp2)) : ℤ × ℤ := L.foldl wfDefStep (0, 0)

/-- **`reduce`** (lines 253–259 and 303–307), as written: `Fp::ZERO` when `s == 0`; else
`m = Fp::from_u128(s.unsigned_abs())` (`s.natAbs`, below `2^128` by `wf_reduce_arg_bound`), and `Fp::ZERO.sub(m)`
when `s < 0`, else `m`. -/
def wfReduce (s : ℤ) : Fp :=
  if s = 0 then Fp.zero
  else
    let m := Fp.fromU128 s.natAbs
    if s < 0 then Fp.zero.sub m else m

/-- **The deferred form of one output** (line 276 / line 317): `Fp2::new(reduce(s0), reduce(s1))`. -/
def wfDeferredOut (L : List (ℤ × Fp2)) : Fp2 := ⟨wfReduce (wfDefSums L).1, wfReduce (wfDefSums L).2⟩

/-- One step of the per-element field form (lines 173–175 and 194–196): `if v == 0 { continue; }`, else
`acc.add(c.mul_base(Fp::from_i64(v)))`. -/
def wfFieldStep (a : Fp2) (p : ℤ × Fp2) : Fp2 :=
  if p.1 = 0 then a else a.add (p.2.mulBase (Fp.fromI64 p.1))

/-- **The per-element field form of one output** (lines 166–177 for one column, 192–198 for one row): from
`Fp2::ZERO`, over the pairs in order. -/
def wfFieldOut (L : List (ℤ × Fp2)) : Fp2 := L.foldl wfFieldStep Fp2.zero

/-- **The tested bound** (lines 250 and 300): `i128::MAX as u128 / (u64::MAX as u128 * max_abs as u128)` with
`max_abs = 128` (both `int8` callers, lines 161 and 186), natural-number division (`u128`; the product
`(2^64 - 1) * 128 < 2^128` does not wrap). -/
def wfBound : ℕ := (2 ^ 127 - 1) / ((2 ^ 64 - 1) * 128)

/-- **Output `i` of `fold_cols_i8`** (one row): the row's values `m[i * cols .. (i + 1) * cols]` (lines 191 and 309),
here `(m.drop (i * cols)).take cols`, zipped with `c` (lines 193 and 311, `row.iter().zip(c.iter())`). -/
def wfColsRow (m : List ℤ) (cols i : ℕ) (c : List Fp2) : List (ℤ × Fp2) := ((m.drop (i * cols)).take cols).zip c

/-- **`fold_cols_i8`** (lines 182–200) on a row-major matrix `m` (`rows * cols` integers), the switch `on`
(`deferred_cols()`, lines 284–287: on unless `HL_FSP_COL_FOLD` is `"0"`): when `on` and `cols ≤ wfBound` (the test of
line 300 fails, `Some`), every row's deferred form; otherwise (the switch off, or `None` and the fall-through of line
186 to line 190) every row's field form. Both forms map the rows with rayon's `into_par_iter` (lines 190 and 308);
each output is computed from its own row only and `collect` keeps the order, which is `List.map` over
`List.range rows`.

The model is total: a slice out of range reads fewer values (`drop`/`take`) where the Rust would panic. The asserts of
lines 183–184 (`m.len() == rows * cols`, `c.len() == cols`) abort the process when they fail (the release profile
aborts on panic); when they hold, every slice is in range and the model's lists are the Rust's slices. The verifier's
caller `fold_with_mode` (`accuracy_fold.rs` lines 1052–1061) returns an error before the call unless
`rows * cols == matrix.len()` (checked multiplication) and `cols == eq.len()` for the column axis, and `weighted`
(lines 1076–1080) has `eq`'s length (zipped with `coefficients`, of the same length by line 1056); so the asserts hold
on that path. The theorems need no length hypothesis for this axis: both forms read the same lists. -/
def wfFoldCols (on : Bool) (m : List ℤ) (rows cols : ℕ) (c : List Fp2) : List Fp2 :=
  if on = true ∧ cols ≤ wfBound then
    (List.range rows).map fun i => wfDeferredOut (wfColsRow m cols i c)
  else
    (List.range rows).map fun i => wfFieldOut (wfColsRow m cols i c)

/-- **Output `j` of `fold_rows_i8`** (one column) over the first `n` rows: the pairs `(m[i * cols + j], w[i])` for
`i = 0 … n − 1` in order (`m.getD _ 0`, `w.getD _ Fp2.zero`: total; in range whenever the asserts hold). -/
def wfRowsCol (m : List ℤ) (cols n : ℕ) (w : List Fp2) (j : ℕ) : List (ℤ × Fp2) :=
  (List.range n).map fun i => (m.getD (i * cols + j) 0, w.getD i Fp2.zero)

/-- **`fold_rows_i8`** (lines 157–180), the switch `on` (`deferred_rows()`, lines 229–232: on unless
`HL_FSP_ROW_FOLD` is `"0"`): when `on` and `rows ≤ wfBound` (line 250 fails, `Some`), every column's deferred form
over `w.iter().enumerate()` (line 266: `w.length` rows); otherwise (switch off, or `None` and the fall-through of
line 161 to line 165) every column's field form over `0..rows` (line 169).

The chunked walk: both forms split the `cols` outputs into chunks of `chunk = min(256, cols)` columns
(`par_chunks_mut`, lines 165–167 and 260–262), chunk `ci` holding the columns `c0 = ci * chunk … c0 + oc.len() − 1`.
Inside a chunk the row loop runs over `i` in increasing order and, for each `i`, adds to the accumulator of column
`c0 + t` (`sums[t]` at line 268, `oc[t]` at line 172) the term of `(m[i * cols + c0 + t], w[i])`; the accumulator of
`t` is touched by no other column, and `sums[t]` is written to `oc[t]` at line 275 (the zip stops at `oc.len()`). So
output `j` is the fold, in increasing `i`, over exactly the pairs of `wfRowsCol` for column `j`: the chunking and the
parallel tasks change which task computes which column and how the columns interleave, not the terms or the order of
any column. Every column lies in exactly one chunk, and `out` is in column order, which is `List.map` over
`List.range cols`. (For `cols = 0`, `chunk = 0` and rayon's `par_chunks_mut(0)` panics; the caller's `cols` is a
power of two, `accuracy_fold.rs` line 1054.)

Totality and the asserts of lines 158–159 (`m.len() == rows * cols`, `w.len() == rows`) as for `wfFoldCols`; the
caller checks `rows * cols == matrix.len()` and `rows == eq.len()` for the row axis (lines 1055–1057). The theorem
`wf_foldRows_eq` takes `w.length = rows` as a hypothesis: the deferred form walks `w` (line 266) and the field form
`0..rows` (line 169), which are the same rows exactly when that assert holds. -/
def wfFoldRows (on : Bool) (m : List ℤ) (rows cols : ℕ) (w : List Fp2) : List Fp2 :=
  if on = true ∧ rows ≤ wfBound then
    (List.range cols).map fun j => wfDeferredOut (wfRowsCol m cols w.length w j)
  else
    (List.range cols).map fun j => wfFieldOut (wfRowsCol m cols rows w j)

/-! ## 2. No overflow -/

theorem wf_if_pos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem wf_if_neg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-- The integer accumulation is the start plus the two integer sums over all pairs (the zero skip adds `c * 0 = 0`). -/
theorem wf_defStep_foldl : ∀ (L : List (ℤ × Fp2)) (acc : ℤ × ℤ),
    L.foldl wfDefStep acc = (acc.1 + (L.map fun p => (p.2.c0.v.toNat : ℤ) * p.1).sum,
                             acc.2 + (L.map fun p => (p.2.c1.v.toNat : ℤ) * p.1).sum)
  | [], acc => by simp
  | p :: L, acc => by
    rw [List.foldl_cons, wf_defStep_foldl L]
    by_cases hp : p.1 = 0
    · have e : wfDefStep acc p = acc := by
        unfold wfDefStep
        rw [wf_if_pos hp]
      rw [e]
      simp only [List.map_cons, List.sum_cons, hp, mul_zero, zero_add]
    · have e : wfDefStep acc p = (acc.1 + (p.2.c0.v.toNat : ℤ) * p.1, acc.2 + (p.2.c1.v.toNat : ℤ) * p.1) := by
        unfold wfDefStep
        rw [wf_if_neg hp]
      rw [e]
      simp only [List.map_cons, List.sum_cons, add_assoc]

theorem wf_defSums_eq (L : List (ℤ × Fp2)) :
    wfDefSums L = ((L.map fun p => (p.2.c0.v.toNat : ℤ) * p.1).sum, (L.map fun p => (p.2.c1.v.toNat : ℤ) * p.1).sum) := by
  unfold wfDefSums
  rw [wf_defStep_foldl]
  simp only [zero_add]

/-- **Each product** `c as i128 * v` (lines 271–272, 314–315) of ANY 64-bit word `c` and a value `|v| ≤ 128` lies in
`[-(2^64 - 1)·128, (2^64 - 1)·128]`, inside `[-2^127, 2^127)`. -/
theorem wf_term_bound (c : UInt64) (v : ℤ) (hv : -128 ≤ v ∧ v ≤ 128) :
    -((2 ^ 64 - 1) * 128) ≤ (c.toNat : ℤ) * v ∧ (c.toNat : ℤ) * v ≤ (2 ^ 64 - 1) * 128
      ∧ -2 ^ 127 ≤ (c.toNat : ℤ) * v ∧ (c.toNat : ℤ) * v < 2 ^ 127 := by
  have hc : (c.toNat : ℤ) < 2 ^ 64 := by exact_mod_cast c.toNat_lt
  have hc' : (c.toNat : ℤ) ≤ 2 ^ 64 - 1 := Int.le_sub_one_of_lt hc
  have hc0 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
  obtain ⟨h1, h2⟩ := hv
  have a1 : (c.toNat : ℤ) * v ≤ (2 ^ 64 - 1) * 128 := by
    nlinarith [mul_nonneg hc0 (show (0 : ℤ) ≤ 128 - v by linarith)]
  have a2 : -((2 ^ 64 - 1) * 128) ≤ (c.toNat : ℤ) * v := by
    nlinarith [mul_nonneg hc0 (show (0 : ℤ) ≤ v + 128 by linarith)]
  exact ⟨a2, a1, by linarith, by linarith⟩

theorem wf_sum_bound (g : Fp2 → UInt64) : ∀ (L : List (ℤ × Fp2)), (∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) →
    -((L.length : ℤ) * ((2 ^ 64 - 1) * 128)) ≤ (L.map fun p => ((g p.2).toNat : ℤ) * p.1).sum
      ∧ (L.map fun p => ((g p.2).toNat : ℤ) * p.1).sum ≤ (L.length : ℤ) * ((2 ^ 64 - 1) * 128)
  | [], _ => by simp
  | p :: L, h => by
    have ih := wf_sum_bound g L (fun q hq => h q (List.mem_cons_of_mem p hq))
    have ht := wf_term_bound (g p.2) p.1 (h p List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith [ih.1, ih.2, ht.1, ht.2.1]

/-- The tested bound times the largest term fits `i128::MAX` (`(a / b) * b ≤ a`). -/
theorem wf_bound_mul : (wfBound : ℤ) * ((2 ^ 64 - 1) * 128) ≤ 2 ^ 127 - 1 := by
  have h : wfBound * ((2 ^ 64 - 1) * 128) ≤ 2 ^ 127 - 1 := Nat.div_mul_le_self _ _
  have h' : ((wfBound * ((2 ^ 64 - 1) * 128) : ℕ) : ℤ) ≤ ((2 ^ 127 - 1 : ℕ) : ℤ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2 ^ 64 by norm_num),
    Nat.cast_sub (show 1 ≤ 2 ^ 127 by norm_num)] at h'
  push_cast at h'
  linarith

/-- **No `i128` accumulator ever wraps** (lines 266–274 and 311–316): for values `|v| ≤ 128` (the `int8` range,
`-128` included), ANY 64-bit coefficient words and at most `wfBound` pairs (the tested bound), after the first `k`
pairs (every `k`: every partial sum, not only the last) each of the two accumulators lies in `[-2^127, 2^127)`. Each
`+=` changes one accumulator to its next partial sum, so every intermediate state of the Rust is of this form; with
`wf_term_bound` (each product), no `i128` operation wraps and the `i128` sums are the integer sums. -/
theorem wf_partial_bound (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) (hn : L.length ≤ wfBound)
    (k : ℕ) :
    let s := (L.take k).foldl wfDefStep (0, 0)
    (-2 ^ 127 ≤ s.1 ∧ s.1 < 2 ^ 127) ∧ (-2 ^ 127 ≤ s.2 ∧ s.2 < 2 ^ 127) := by
  intro s
  have hs : s = _ := wf_defStep_foldl _ _
  set M := L.take k with hM
  have hlen : M.length ≤ wfBound := by
    have : M.length ≤ L.length := by rw [hM, List.length_take]; exact Nat.min_le_right _ _
    omega
  have hmem : ∀ p ∈ M, -128 ≤ p.1 ∧ p.1 ≤ 128 := fun p hp => hv p (List.mem_of_mem_take hp)
  have hB := wf_bound_mul
  have hlenZ : (M.length : ℤ) ≤ wfBound := by exact_mod_cast hlen
  have hT : (0 : ℤ) ≤ (2 ^ 64 - 1) * 128 := by norm_num
  have hm1 : (M.length : ℤ) * ((2 ^ 64 - 1) * 128) ≤ (wfBound : ℤ) * ((2 ^ 64 - 1) * 128) :=
    mul_le_mul_of_nonneg_right hlenZ hT
  have b0 := wf_sum_bound (fun c => c.c0.v) M hmem
  have b1 := wf_sum_bound (fun c => c.c1.v) M hmem
  beta_reduce at b0 b1
  rw [hs]
  simp only [zero_add]
  exact ⟨⟨by linarith [b0.1], by linarith [b0.2]⟩, ⟨by linarith [b1.1], by linarith [b1.2]⟩⟩

theorem wf_natAbs_lt (x : ℤ) (h1 : -2 ^ 127 ≤ x) (h2 : x < 2 ^ 127) : x.natAbs < 2 ^ 128 := by
  have : ((x.natAbs : ℕ) : ℤ) < 2 ^ 128 := by
    rw [Int.natCast_natAbs, abs_lt]
    constructor <;> linarith
  exact_mod_cast this

/-- **The argument of `from_u128` is below `2^128`** (lines 257 and 305, `s.unsigned_abs()`), for both final sums,
under the hypotheses of `wf_partial_bound`. -/
theorem wf_reduce_arg_bound (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) (hn : L.length ≤ wfBound) :
    (wfDefSums L).1.natAbs < 2 ^ 128 ∧ (wfDefSums L).2.natAbs < 2 ^ 128 := by
  have h := wf_partial_bound L hv hn L.length
  rw [List.take_of_length_le (le_refl _)] at h
  exact ⟨wf_natAbs_lt _ h.1.1 h.1.2, wf_natAbs_lt _ h.2.1 h.2.2⟩

/-! ## 3. The deferred form is the field form, word for word -/

theorem wf_fp_zero_canon : Fp.zero.Canon := by decide

theorem wf_fp_zero_toGF : Fp.zero.toGF = 0 := by simp [Fp.zero, Fp.toGF]

theorem wf_zero_c0_toGF : Fp2.zero.c0.toGF = 0 := wf_fp_zero_toGF

theorem wf_zero_c1_toGF : Fp2.zero.c1.toGF = 0 := wf_fp_zero_toGF

/-- `reduce` gives a canonical word whose reading is the integer `s` (for `from_u128`'s argument below `2^128`); the
`s == 0` shortcut gives `Fp::ZERO`, the canonical word of `0`. -/
theorem wf_reduce_spec (s : ℤ) (h : s.natAbs < 2 ^ 128) :
    (wfReduce s).Canon ∧ (wfReduce s).toGF = ((s : ℤ) : GF) := by
  have hm := Fp.toGF_reduce128 _ h
  unfold wfReduce Fp.fromU128
  by_cases h0 : s = 0
  · rw [wf_if_pos h0, h0, Int.cast_zero]
    exact ⟨wf_fp_zero_canon, wf_fp_zero_toGF⟩
  · rw [wf_if_neg h0]
    dsimp only
    by_cases hs : s < 0
    · rw [wf_if_pos hs]
      refine ⟨Fp.sub_canon _ _ wf_fp_zero_canon (Fp.reduce128_canon _), ?_⟩
      rw [Fp.toGF_sub _ _ wf_fp_zero_canon (Fp.reduce128_canon _), hm, wf_fp_zero_toGF]
      have e : ((s.natAbs : ℕ) : GF) = -((s : ℤ) : GF) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hs.le, Int.cast_neg]
      rw [e, zero_sub, neg_neg]
    · rw [wf_if_neg hs]
      refine ⟨Fp.reduce128_canon _, ?_⟩
      rw [hm, ← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hs)]

/-- One component of the per-element field form, zero skip included: canonical, and its reading is the start's plus
the integer sum of `c * v` over ALL pairs (`c` the raw word of the component; a skipped pair has `v = 0`). -/
theorem wf_field_comp (pr : Fp2 → Fp) (hadd : ∀ a b : Fp2, pr (a.add b) = (pr a).add (pr b))
    (hmul : ∀ (c : Fp2) (r : Fp), pr (c.mulBase r) = (pr c).mul r) :
    ∀ (L : List (ℤ × Fp2)) (acc : Fp2), (pr acc).Canon → (∀ p ∈ L, -2 ^ 64 < p.1 ∧ p.1 < 2 ^ 64) →
      (pr (L.foldl wfFieldStep acc)).Canon
        ∧ (pr (L.foldl wfFieldStep acc)).toGF
          = (pr acc).toGF + (((L.map fun p => ((pr p.2).v.toNat : ℤ) * p.1).sum : ℤ) : GF)
  | [], acc, h, _ => by
    rw [List.foldl_nil, List.map_nil, List.sum_nil, Int.cast_zero, add_zero]
    exact ⟨h, rfl⟩
  | p :: L, acc, h, hb => by
    have hp := hb p List.mem_cons_self
    have hb' : ∀ q ∈ L, -2 ^ 64 < q.1 ∧ q.1 < 2 ^ 64 := fun q hq => hb q (List.mem_cons_of_mem p hq)
    rw [List.foldl_cons]
    by_cases h0 : p.1 = 0
    · have e : wfFieldStep acc p = acc := by
        unfold wfFieldStep
        rw [wf_if_pos h0]
      rw [e]
      obtain ⟨ih1, ih2⟩ := wf_field_comp pr hadd hmul L acc h hb'
      refine ⟨ih1, ?_⟩
      rw [ih2]
      simp only [List.map_cons, List.sum_cons, h0, mul_zero, zero_add]
    · have e : wfFieldStep acc p = acc.add (p.2.mulBase (Fp.fromI64 p.1)) := by
        unfold wfFieldStep
        rw [wf_if_neg h0]
      rw [e]
      have hc : (pr (acc.add (p.2.mulBase (Fp.fromI64 p.1)))).Canon := by
        rw [hadd]
        exact Fp.add_canon _ _
      obtain ⟨ih1, ih2⟩ := wf_field_comp pr hadd hmul L _ hc hb'
      refine ⟨ih1, ?_⟩
      rw [ih2, hadd, hmul, Fp.toGF_add _ _ h (Fp.mul_canon _ _), Fp.toGF_mul, Fp.toGF_fromI64 _ hp.1 hp.2]
      simp only [List.map_cons, List.sum_cons]
      push_cast
      rw [show (pr p.2).toGF = (((pr p.2).v.toNat : ℕ) : GF) from rfl]
      ring

theorem wf_fp2_ext {a b : Fp} {X : Fp2} (h0 : a = X.c0) (h1 : b = X.c1) : (⟨a, b⟩ : Fp2) = X := by
  cases X
  simp only at h0 h1
  rw [h0, h1]

/-- **THE DEFERRED FORM IS THE PER-ELEMENT FIELD FORM, AS `Fp2` WORDS** (one output): for values `|v| ≤ 128` and at
most `wfBound` pairs. No hypothesis on the coefficient words (neither canonicity nor a range: both forms reduce the
same integer of the raw words, `Fp::mul` being exact on every word). -/
theorem wf_out_eq (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) (hn : L.length ≤ wfBound) :
    wfDeferredOut L = wfFieldOut L := by
  obtain ⟨hA0, hA1⟩ := wf_reduce_arg_bound L hv hn
  rw [wf_defSums_eq] at hA0 hA1
  dsimp only at hA0 hA1
  have hR0 := wf_reduce_spec _ hA0
  have hR1 := wf_reduce_spec _ hA1
  have hb64 : ∀ p ∈ L, -2 ^ 64 < p.1 ∧ p.1 < 2 ^ 64 := fun p hp => by
    obtain ⟨h1, h2⟩ := hv p hp
    constructor <;> linarith
  have hF0 := wf_field_comp (fun a => a.c0) (fun _ _ => rfl) (fun _ _ => rfl) L Fp2.zero wf_fp_zero_canon hb64
  have hF1 := wf_field_comp (fun a => a.c1) (fun _ _ => rfl) (fun _ _ => rfl) L Fp2.zero wf_fp_zero_canon hb64
  beta_reduce at hF0 hF1
  unfold wfDeferredOut wfFieldOut
  rw [wf_defSums_eq]
  dsimp only
  apply wf_fp2_ext
  · refine Fp.toGF_injective hR0.1 hF0.1 ?_
    rw [hR0.2, hF0.2, wf_zero_c0_toGF, zero_add]
  · refine Fp.toGF_injective hR1.1 hF1.1 ?_
    rw [hR1.2, hF1.2, wf_zero_c1_toGF, zero_add]

/-! ## 4. The matrix-level folds -/

/-- **`fold_cols_i8` with the switch on is `fold_cols_i8` with the switch off**, for every shape and every `c`, for a
matrix with entries in `[-128, 128]` (every `int8`): when the test of line 300 passes, each row has at most `cols ≤
wfBound` pairs and `wf_out_eq` applies; when it fails, both sides are the field form. -/
theorem wf_foldCols_eq (m : List ℤ) (rows cols : ℕ) (c : List Fp2) (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128) :
    wfFoldCols true m rows cols c = wfFoldCols false m rows cols c := by
  have hrow : ∀ i, ∀ p ∈ wfColsRow m cols i c, -128 ≤ p.1 ∧ p.1 ≤ 128 := fun i p hp =>
    hm _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.of_mem_zip hp).1))
  have hlen : ∀ i, (wfColsRow m cols i c).length ≤ cols := fun i => by
    unfold wfColsRow
    rw [List.length_zip]
    exact le_trans (Nat.min_le_left _ _) (List.length_take_le _ _)
  unfold wfFoldCols
  rw [wf_if_neg (show ¬ (false = true ∧ cols ≤ wfBound) from fun h => Bool.false_ne_true h.1)]
  by_cases hb : cols ≤ wfBound
  · rw [wf_if_pos (show true = true ∧ cols ≤ wfBound from ⟨rfl, hb⟩)]
    have hf : (fun i => wfDeferredOut (wfColsRow m cols i c)) = (fun i => wfFieldOut (wfColsRow m cols i c)) :=
      funext fun i => wf_out_eq _ (hrow i) (le_trans (hlen i) hb)
    exact congrArg (fun f => List.map f (List.range rows)) hf
  · rw [wf_if_neg (show ¬ (true = true ∧ cols ≤ wfBound) from fun h => hb h.2)]

/-- **`fold_rows_i8` with the switch on is `fold_rows_i8` with the switch off**, for every shape, for a matrix with
entries in `[-128, 128]` and `w.length = rows` (the assert of line 159): when the test of line 250 passes, each
column has `rows ≤ wfBound` pairs and `wf_out_eq` applies; when it fails, both sides are the field form. -/
theorem wf_foldRows_eq (m : List ℤ) (rows cols : ℕ) (w : List Fp2) (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128)
    (hw : w.length = rows) :
    wfFoldRows true m rows cols w = wfFoldRows false m rows cols w := by
  have hval : ∀ n j, ∀ p ∈ wfRowsCol m cols n w j, -128 ≤ p.1 ∧ p.1 ≤ 128 := by
    intro n j p hp
    unfold wfRowsCol at hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases h : m[i * cols + j]? with
    | none => simp
    | some v => exact hm v (List.mem_of_getElem? h)
  have hlen : ∀ n j, (wfRowsCol m cols n w j).length = n := fun n j => by
    unfold wfRowsCol
    rw [List.length_map, List.length_range]
  unfold wfFoldRows
  rw [hw, wf_if_neg (show ¬ (false = true ∧ rows ≤ wfBound) from fun h => Bool.false_ne_true h.1)]
  by_cases hb : rows ≤ wfBound
  · rw [wf_if_pos (show true = true ∧ rows ≤ wfBound from ⟨rfl, hb⟩)]
    have hf : (fun j => wfDeferredOut (wfRowsCol m cols rows w j)) = (fun j => wfFieldOut (wfRowsCol m cols rows w j)) :=
      funext fun j => wf_out_eq _ (hval rows j) (by rw [hlen]; exact hb)
    exact congrArg (fun f => List.map f (List.range cols)) hf
  · rw [wf_if_neg (show ¬ (true = true ∧ rows ≤ wfBound) from fun h => hb h.2)]

/-! ## 5. A bridge toward `foldTab`'s form -/

theorem wf_fp_zero_add (a : Fp) (ha : a.Canon) : Fp.zero.add a = a :=
  Fp.toGF_injective (Fp.add_canon _ _) ha (by rw [Fp.toGF_add _ _ wf_fp_zero_canon ha, wf_fp_zero_toGF, zero_add])

theorem wf_fromI64_canon (v : ℤ) : (Fp.fromI64 v).Canon := by
  unfold Fp.fromI64
  split_ifs
  · exact Fp.new_canon _
  · exact Fp.new_canon _

theorem wf_fromI64_zero : Fp.fromI64 0 = Fp.zero := by decide

/-- `c.mul(wordGF v)` is `c.mul_base(from_i64(v))` as words, for every word `c` (no canonicity): `wordGF v` is
`⟨ofGF v, 0⟩`, `ofGF v` is the canonical word `from_i64(v)`, and the cross terms are zero words. -/
theorem wf_mul_wordGF (c : Fp2) (v : ℤ) (h1 : -2 ^ 64 < v) (h2 : v < 2 ^ 64) :
    c.mul (wordGF (v : GF)) = c.mulBase (Fp.fromI64 v) := by
  have hr : Fp.ofGF (v : GF) = Fp.fromI64 v :=
    Fp.toGF_injective (Fp.ofGF_canon _) (wf_fromI64_canon v)
      ((Fp.toGF_ofGF _).trans (Fp.toGF_fromI64 v h1 h2).symm)
  unfold wordGF Fp2.fromBase Fp2.mul Fp2.mulBase
  rw [hr]
  dsimp only
  rw [a26_fp_mul_zero c.c1, a26_fp_mul_zero c.c0, a26_fp_zero_mul seven, a26_fp_add_zero _ (Fp.mul_canon _ _),
    wf_fp_zero_add _ (Fp.mul_canon _ _)]

theorem wf_skip_foldl (g : ℤ × Fp2 → Fp2) : ∀ (L : List (ℤ × Fp2)) (acc : Fp2), acc.Canon →
    (∀ p ∈ L, g p = p.2.mulBase (Fp.fromI64 p.1)) →
    L.foldl wfFieldStep acc = (L.map g).foldl Fp2.add acc
  | [], acc, _, _ => by rw [List.foldl_nil, List.map_nil, List.foldl_nil]
  | p :: L, acc, h, hg => by
    have hg' : ∀ q ∈ L, g q = q.2.mulBase (Fp.fromI64 q.1) := fun q hq => hg q (List.mem_cons_of_mem p hq)
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, hg p List.mem_cons_self]
    by_cases h0 : p.1 = 0
    · have e : wfFieldStep acc p = acc := by
        unfold wfFieldStep
        rw [wf_if_pos h0]
      rw [e, h0, wf_fromI64_zero, a26_mulBase_zero, a26_add_zero acc h]
      exact wf_skip_foldl g L acc h hg'
    · have e : wfFieldStep acc p = acc.add (p.2.mulBase (Fp.fromI64 p.1)) := by
        unfold wfFieldStep
        rw [wf_if_neg h0]
      rw [e]
      exact wf_skip_foldl g L _ (Fp2.canon_add _ _) hg'

/-- **The per-element field form is `wsumF` of `c.mul (wordGF v)` terms** (the form of `foldTab`'s entries,
`BlockHostPub.lean` line 113), for values in `(-2^64, 2^64)` (every `int8`) and ANY coefficient words (no canonicity):
the zero skip changes nothing (a zero value's term is the zero word, and the accumulator is canonical). -/
theorem wf_fieldOut_wsumF (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -2 ^ 64 < p.1 ∧ p.1 < 2 ^ 64) :
    wfFieldOut L = wsumF (L.map fun p => p.2.mul (wordGF (p.1 : GF))) := by
  unfold wfFieldOut wsumF
  exact wf_skip_foldl _ L Fp2.zero Fp2.canon_zero (fun p hp => wf_mul_wordGF p.2 p.1 (hv p hp).1 (hv p hp).2)

end ZK60.Exec

#print axioms ZK60.Exec.wf_term_bound
#print axioms ZK60.Exec.wf_partial_bound
#print axioms ZK60.Exec.wf_reduce_arg_bound
#print axioms ZK60.Exec.wf_out_eq
#print axioms ZK60.Exec.wf_foldCols_eq
#print axioms ZK60.Exec.wf_foldRows_eq
#print axioms ZK60.Exec.wf_mul_wordGF
#print axioms ZK60.Exec.wf_fieldOut_wsumF
