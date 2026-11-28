/-
The verifier's weight fold, from its caller to the table of the Lean verifier model.

The caller is `fold_with_mode` (`hashline/src/private_block/accuracy_fold.rs` lines 1043–1086), reached on the
verifier's side with `fast = false` (`fold_checked`, lines 1147–1150). It checks the shape and the coefficients, refuses
a matrix holding `i8::MIN`, multiplies each public multiplier into its `eq` word (`weighted`), and calls
`fold_rows_i8` or `fold_cols_i8` (`zkp-core/src/mle.rs` lines 157–200, modelled by `wfFoldRows` and `wfFoldCols` in
`ExecWeightFoldDeferred.lean`). The Lean verifier model reads instead `foldTab` (`BlockHostPub.lean`), whose weight is
the matrix entry TIMES its multiplier as one field value. This file proves the two give the same `Fp2` words.

* the model `wtFoldWithMode` of `fold_with_mode` with `fast = false`, the axis a two-constructor inductive `wtAxis`;
* the word lemma `wt_word`: `(e·m)·v` in the code's base multiplications is `e·(v·m)` in `foldTab`'s form, for every
  word `e`;
* the fold-level theorems `wt_foldCols_tab`, `wt_foldRows_tab` (every `int8` value, `-128` included) and the caller
  theorems `wt_foldWithMode_columns`, `wt_foldWithMode_rows` (values in `[-127, 127]`: the caller refuses `-128`), for
  both settings of the deferred-fold switch;
* the same two caller theorems with the machine's wrapping folds (`ExecIntWrap.lean`), and the refusal theorem
  `wt_foldWithMode_refuses`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecWeightFoldDeferred
import ZK60Formal.ExecIntWrap
import ZK60Formal.BlockHostPub

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Circuit (gP GF)
open ZK60.Exec.Block.Join.W16 (wordGF wsumF foldTab)

/-! ## 1. The model of `fold_with_mode` on the verifier's path -/

/-- The two axes of the Rust's `Axis` (`Axis::Rows`, `Axis::Columns`), as a two-constructor inductive. -/
inductive wtAxis where
  | rows
  | columns

/-- `FOLD_ERR` (`accuracy_fold.rs` line 39), the one refusal message of `fold_with_mode`. -/
def wtFoldErr : String := "R13 matrix fold: matrix/axis/coefficients outside the declared class"

/-- `outputs` (line 1052): `rows` for `Axis::Rows`, `cols` for `Axis::Columns` (the length of the weight vector). -/
def wtOutputs (ax : wtAxis) (rows cols : ℕ) : ℕ :=
  match ax with
  | .rows => rows
  | .columns => cols

/-- `usize::is_power_of_two` (lines 1053–1054), modelled as "equal to `2 ^ k` for some `k`", in the decidable form
"for some `k ≤ n`" (no other `k` can give `n`, since `k < 2 ^ k`). False for `0`, as in the Rust. -/
def wtIsPow2 (n : ℕ) : Bool := (List.range (n + 1)).any fun k => 2 ^ k == n

/-- **The checks of lines 1053–1058**, the Rust's disjunction in its order: `!rows.is_power_of_two()`,
`!cols.is_power_of_two()`, `rows.checked_mul(cols) != Some(matrix.len())`, `outputs != coefficients.len()`,
`outputs != eq.len()`, `coefficients.iter().any(|&m| m > 1 << 14)`. The checked product is modelled by the natural
product: when `rows * cols` overflows `usize` the Rust refuses, and the natural product then exceeds every slice length,
so the model refuses too. The Rust's `||` short-circuits; every check is a pure test, so the order changes nothing but
the work done. -/
def wtRefuse (ax : wtAxis) (mat : List ℤ) (rows cols : ℕ) (coef : List ℕ) (eq : List Fp2) : Bool :=
  !wtIsPow2 rows || !wtIsPow2 cols || rows * cols != mat.length || wtOutputs ax rows cols != coef.length
    || wtOutputs ax rows cols != eq.length || coef.any fun m => decide (2 ^ 14 < m)

/-- **`has_i8_min(matrix)`** (line 45, used at lines 1073–1074): the matrix holds `i8::MIN = -128`. The Rust scans
1 MiB chunks in parallel with `any`; the predicate is membership. -/
def wtHasMin (mat : List ℤ) : Bool := decide ((-128 : ℤ) ∈ mat)

/-- **`weighted`** (lines 1076–1080): `eq.iter().zip(coefficients).map(|(&e, &m)| e.mul_base(Fp2::from_i64(m as
i64).c0))`. `Fp2::from_i64(v)` is `from_base(Fp::from_i64(v))` (`zkp-core/src/field.rs` line 153), whose `c0` is
`Fp::from_i64(v)`. The coefficient is a `u64`; when it passes the check of line 1058 it is at most `2 ^ 14`, so
`m as i64` is exact and is the integer `m`, which is what the model passes to `Fp.fromI64`. -/
def wtWeighted (eq : List Fp2) (coef : List ℕ) : List Fp2 :=
  (eq.zip coef).map fun p => p.1.mulBase (Fp.fromI64 (p.2 : ℤ))

/-- The call of lines 1081–1084: `fold_rows_i8` for `Axis::Rows`, `fold_cols_i8` for `Axis::Columns`, the
deferred-fold switch `on` passed to the fold. -/
def wtFoldAxis (ax : wtAxis) (on : Bool) (mat : List ℤ) (rows cols : ℕ) (w : List Fp2) : List Fp2 :=
  match ax with
  | .rows => wfFoldRows on mat rows cols w
  | .columns => wfFoldCols on mat rows cols w

/-- **`fold_with_mode(matrix, rows, cols, axis, coefficients, eq, false)`** (lines 1043–1086 with `fast = false`, the
verifier's path of lines 1147–1150; the `fast` branch of lines 1062–1072 is skipped): the shape and coefficient checks
(lines 1052–1061, `wtRefuse`), then the `i8::MIN` refusal (lines 1073–1075, `wtHasMin`), both with `FOLD_ERR`; then
`Ok` of the fold of `weighted` (lines 1076–1084). The matrix is the list of its `i8` values as integers, the
coefficients the `u64` values as natural numbers. -/
def wtFoldWithMode (ax : wtAxis) (on : Bool) (mat : List ℤ) (rows cols : ℕ) (coef : List ℕ) (eq : List Fp2) :
    Except String (List Fp2) :=
  if wtRefuse ax mat rows cols coef eq then .error wtFoldErr
  else if wtHasMin mat then .error wtFoldErr
  else .ok (wtFoldAxis ax on mat rows cols (wtWeighted eq coef))

/-- **The weight of `foldTab` for the column axis**: entry `(x, y)` of the row-major matrix (`x` the row, output of the
fold; `y` the column, summed) times the multiplier of column `y`, as a field value. -/
def wtWCols (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (x : Fin a → Bool) (y : Fin b → Bool) : GF :=
  ((mat.getD (msbIndex a x * 2 ^ b + msbIndex b y) 0 * (coef.getD (msbIndex b y) 0 : ℤ) : ℤ) : GF)

/-- **The weight of `foldTab` for the row axis**: output `x` is a column, summed over the rows `y`; entry `(y, x)` of
the row-major matrix times the multiplier of row `y`, as a field value. -/
def wtWRows (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (x : Fin b → Bool) (y : Fin a → Bool) : GF :=
  ((mat.getD (msbIndex a y * 2 ^ b + msbIndex b x) 0 * (coef.getD (msbIndex a y) 0 : ℤ) : ℤ) : GF)

/-! ## 2. The word lemma -/

/-- The base product, one component: `(x·m)·v = x·(v·m)` as words, from the readings (both canonical). -/
theorem wt_fp_mul_mul (x : Fp) (v m : ℤ) (hv1 : -2 ^ 64 < v) (hv2 : v < 2 ^ 64) (hm1 : -2 ^ 64 < m)
    (hm2 : m < 2 ^ 64) (hp1 : -2 ^ 64 < v * m) (hp2 : v * m < 2 ^ 64) :
    (x.mul (Fp.fromI64 m)).mul (Fp.fromI64 v) = x.mul (Fp.fromI64 (v * m)) := by
  refine Fp.toGF_injective (Fp.mul_canon _ _) (Fp.mul_canon _ _) ?_
  rw [Fp.toGF_mul, Fp.toGF_mul, Fp.toGF_mul, Fp.toGF_fromI64 m hm1 hm2, Fp.toGF_fromI64 v hv1 hv2,
    Fp.toGF_fromI64 (v * m) hp1 hp2, Int.cast_mul]
  ring

/-- **THE WORD LEMMA**: the code's term `(e.mul_base(from_i64(m))).mul_base(from_i64(v))` (the multiplier in the `eq`
word, then the matrix value in the fold) is `foldTab`'s term `e.mul(wordGF(v·m))`, as `Fp2` words, for every word `e`
(no canonicity), every `int8` value `v` and every multiplier `m ≤ 2 ^ 14`. -/
theorem wt_word (e : Fp2) (v : ℤ) (m : ℕ) (hv1 : -128 ≤ v) (hv2 : v ≤ 127) (hm : m ≤ 2 ^ 14) :
    (e.mulBase (Fp.fromI64 (m : ℤ))).mulBase (Fp.fromI64 v) = e.mul (wordGF ((v * (m : ℤ) : ℤ) : GF)) := by
  have hm' : (m : ℤ) ≤ 2 ^ 14 := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hp1 : -2 ^ 64 < v * (m : ℤ) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ v + 128 by linarith) hm0]
  have hp2 : v * (m : ℤ) < 2 ^ 64 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 127 - v by linarith) hm0]
  have hv1' : -2 ^ 64 < v := by linarith
  have hv2' : v < 2 ^ 64 := by linarith
  have hm1' : -2 ^ 64 < (m : ℤ) := by linarith
  have hm2' : (m : ℤ) < 2 ^ 64 := by linarith
  rw [wf_mul_wordGF e (v * (m : ℤ)) hp1 hp2]
  unfold Fp2.mulBase
  dsimp only
  rw [wt_fp_mul_mul e.c0 v m hv1' hv2' hm1' hm2' hp1 hp2, wt_fp_mul_mul e.c1 v m hv1' hv2' hm1' hm2' hp1 hp2]

/-! ## 3. List facts -/

theorem wt_getD_lt {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem wt_getD_int8 (l : List ℤ) (h : ∀ v ∈ l, -128 ≤ v ∧ v ≤ 127) (k : ℕ) :
    -128 ≤ l.getD k 0 ∧ l.getD k 0 ≤ 127 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? hk)

theorem wt_getD_coef (l : List ℕ) (h : ∀ m ∈ l, m ≤ 2 ^ 14) (k : ℕ) : l.getD k 0 ≤ 2 ^ 14 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? hk)

theorem wt_eqStep_length (len : ℕ) (ri : Fp2) (buf : List Fp2) (h : 2 * len ≤ buf.length) :
    (eqStep len ri buf).length = buf.length := by
  unfold eqStep
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

theorem wt_eqTableAux_length : ∀ (rs : List Fp2) (len : ℕ) (buf : List Fp2),
    len * 2 ^ rs.length ≤ buf.length → (eqTableAux rs len buf).length = buf.length
  | [], _, _, _ => rfl
  | ri :: rs, len, buf, h => by
    simp only [List.length_cons, pow_succ] at h
    unfold eqTableAux
    have h1 : 2 * len ≤ buf.length := by
      have hp : 1 ≤ 2 ^ rs.length := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    rw [wt_eqTableAux_length rs (len * 2) (eqStep len ri buf) (by rw [wt_eqStep_length len ri buf h1]; linarith),
      wt_eqStep_length len ri buf h1]

/-- `eq_table_msb` of a point of `n` words has `2 ^ n` entries (no canonicity). -/
theorem wt_eqTableMsb_length (r : List Fp2) : (eqTableMsb r).length = 2 ^ r.length := by
  unfold eqTableMsb eqTable
  rw [wt_eqTableAux_length r.reverse 1 _ (by rw [List.length_replicate, one_mul]),
    List.length_replicate, List.length_reverse]

theorem wt_weighted_length (eq : List Fp2) (coef : List ℕ) :
    (wtWeighted eq coef).length = min eq.length coef.length := by
  unfold wtWeighted
  rw [List.length_map, List.length_zip]

/-- Entry `j` of `weighted`: the `eq` word times the multiplier, for `j` in range of both lists. -/
theorem wt_weighted_getD (eq : List Fp2) (coef : List ℕ) (j : ℕ) (h1 : j < eq.length) (h2 : j < coef.length) :
    (wtWeighted eq coef).getD j Fp2.zero = (eq.getD j Fp2.zero).mulBase (Fp.fromI64 (coef.getD j 0 : ℤ)) := by
  have hl : j < (wtWeighted eq coef).length := by
    rw [wt_weighted_length]
    exact Nat.lt_min.mpr ⟨h1, h2⟩
  rw [wt_getD_lt _ _ _ hl, wt_getD_lt _ _ _ h1, wt_getD_lt _ _ _ h2]
  simp only [wtWeighted, List.getElem_map, List.getElem_zip]

/-- Output `i` of `fold_cols_i8` reads the pairs `(m[i·cols + j], c[j])` for `j < cols`, when the row is in range and
`c` has `cols` words. -/
theorem wt_colsRow_eq (m : List ℤ) (cols i : ℕ) (c : List Fp2) (hc : c.length = cols)
    (hm : i * cols + cols ≤ m.length) :
    wfColsRow m cols i c = (List.range cols).map fun j => (m.getD (i * cols + j) 0, c.getD j Fp2.zero) := by
  unfold wfColsRow
  generalize i * cols = t at hm ⊢
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · intro j h1 h2
    have hj : j < cols := by
      simp only [List.length_map, List.length_range] at h2
      exact h2
    simp only [List.getElem_zip, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [wt_getD_lt m _ 0 (by omega), wt_getD_lt c _ _ (by omega)]

/-! ## 4. The fold-level theorems (every `int8` value) -/

/-- **`fold_cols_i8` of `weighted` is `foldTab`**, for both settings of the switch: a row-major matrix of at least
`2 ^ a · 2 ^ b` values in `[-128, 127]`, `2 ^ b` multipliers each at most `2 ^ 14`, and the `eq` table of a point of
`b` words (no canonicity). Output `i` (a row) is `Σ_j eq_j · (m[i, j] · coef_j)`. -/
theorem wt_foldCols_tab (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : 2 ^ a * 2 ^ b ≤ mat.length) (hv : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ b)
    (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) (hr : r.length = b) :
    wfFoldCols on mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef) = foldTab a b (wtWCols a b mat coef) r := by
  have hel : (eqTableMsb r).length = 2 ^ b := by rw [wt_eqTableMsb_length, hr]
  have hwl : (wtWeighted (eqTableMsb r) coef).length = 2 ^ b := by
    rw [wt_weighted_length, hel, hcl, Nat.min_self]
  have hv' : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 128 := fun v hx => ⟨(hv v hx).1, by linarith [(hv v hx).2]⟩
  have hoff : wfFoldCols on mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef)
      = wfFoldCols false mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef) := by
    cases on
    · rfl
    · exact wf_foldCols_eq _ _ _ _ hv'
  rw [hoff]
  unfold wfFoldCols foldTab
  rw [wf_if_neg (show ¬ (false = true ∧ 2 ^ b ≤ wfBound) from fun h => Bool.false_ne_true h.1)]
  refine List.map_congr_left (fun i hi => ?_)
  have hi' : i < 2 ^ a := List.mem_range.mp hi
  have hrow : i * 2 ^ b + 2 ^ b ≤ mat.length := by
    rw [← Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right (2 ^ b) (Nat.succ_le_of_lt hi')) hmat
  rw [wt_colsRow_eq mat (2 ^ b) i _ hwl hrow]
  unfold wfFieldOut wsumF
  rw [wf_skip_foldl (fun p => p.2.mulBase (Fp.fromI64 p.1)) _ Fp2.zero Fp2.canon_zero (fun _ _ => rfl),
    List.map_map]
  refine congrArg (fun l => List.foldl Fp2.add Fp2.zero l) (List.map_congr_left (fun j hj => ?_))
  have hj' : j < 2 ^ b := List.mem_range.mp hj
  dsimp only [Function.comp_apply]
  rw [wt_weighted_getD _ _ j (by rw [hel]; exact hj') (by rw [hcl]; exact hj')]
  unfold wtWCols
  rw [msbIndex_msbBits a i hi', msbIndex_msbBits b j hj']
  exact wt_word _ _ _ (wt_getD_int8 mat hv _).1 (wt_getD_int8 mat hv _).2 (wt_getD_coef coef hcb j)

/-- **`fold_rows_i8` of `weighted` is `foldTab`**, for both settings of the switch: values in `[-128, 127]`, `2 ^ a`
multipliers (one per row) each at most `2 ^ 14`, and the `eq` table of a point of `a` words (no canonicity). Output `j`
(a column) is `Σ_i eq_i · (m[i, j] · coef_i)`. No length hypothesis on the matrix: both sides read it with the same
total `getD`. -/
theorem wt_foldRows_tab (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hv : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ a) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hr : r.length = a) :
    wfFoldRows on mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef) = foldTab b a (wtWRows a b mat coef) r := by
  have hel : (eqTableMsb r).length = 2 ^ a := by rw [wt_eqTableMsb_length, hr]
  have hwl : (wtWeighted (eqTableMsb r) coef).length = 2 ^ a := by
    rw [wt_weighted_length, hel, hcl, Nat.min_self]
  have hv' : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 128 := fun v hx => ⟨(hv v hx).1, by linarith [(hv v hx).2]⟩
  have hoff : wfFoldRows on mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef)
      = wfFoldRows false mat (2 ^ a) (2 ^ b) (wtWeighted (eqTableMsb r) coef) := by
    cases on
    · rfl
    · exact wf_foldRows_eq _ _ _ _ hv' hwl
  rw [hoff]
  unfold wfFoldRows foldTab
  rw [wf_if_neg (show ¬ (false = true ∧ 2 ^ a ≤ wfBound) from fun h => Bool.false_ne_true h.1)]
  refine List.map_congr_left (fun j hj => ?_)
  have hj' : j < 2 ^ b := List.mem_range.mp hj
  unfold wfFieldOut wfRowsCol wsumF
  rw [wf_skip_foldl (fun p => p.2.mulBase (Fp.fromI64 p.1)) _ Fp2.zero Fp2.canon_zero (fun _ _ => rfl),
    List.map_map]
  refine congrArg (fun l => List.foldl Fp2.add Fp2.zero l) (List.map_congr_left (fun i hi => ?_))
  have hi' : i < 2 ^ a := List.mem_range.mp hi
  dsimp only [Function.comp_apply]
  rw [wt_weighted_getD _ _ i (by rw [hel]; exact hi') (by rw [hcl]; exact hi')]
  unfold wtWRows
  rw [msbIndex_msbBits a i hi', msbIndex_msbBits b j hj']
  exact wt_word _ _ _ (wt_getD_int8 mat hv _).1 (wt_getD_int8 mat hv _).2 (wt_getD_coef coef hcb i)

/-! ## 5. The caller: `fold_with_mode` returns `foldTab` -/

theorem wt_isPow2_pow (a : ℕ) : wtIsPow2 (2 ^ a) = true :=
  List.any_eq_true.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_lt Nat.lt_two_pow_self), beq_self_eq_true _⟩

theorem wt_coef_any_false (coef : List ℕ) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) :
    (coef.any fun m => decide (2 ^ 14 < m)) = false :=
  List.any_eq_false.mpr fun m hm h => absurd (hcb m hm) (Nat.not_le.mpr (of_decide_eq_true h))

theorem wt_hasMin_false (mat : List ℤ) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127) : wtHasMin mat = false :=
  decide_eq_false fun h => by
    have := (hv _ h).1
    norm_num at this

/-- The checks of lines 1053–1058 pass on the column axis. -/
theorem wt_refuse_columns (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hcl : coef.length = 2 ^ b) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hr : r.length = b) :
    wtRefuse wtAxis.columns mat (2 ^ a) (2 ^ b) coef (eqTableMsb r) = false := by
  have hel : (eqTableMsb r).length = 2 ^ b := by rw [wt_eqTableMsb_length, hr]
  unfold wtRefuse
  rw [show wtOutputs wtAxis.columns (2 ^ a) (2 ^ b) = 2 ^ b from rfl, wt_isPow2_pow a, wt_isPow2_pow b, hmat, hcl,
    hel, wt_coef_any_false coef hcb, bne_self_eq_false, bne_self_eq_false]
  simp only [Bool.not_true, Bool.or_false]

/-- The checks of lines 1053–1058 pass on the row axis. -/
theorem wt_refuse_rows (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hcl : coef.length = 2 ^ a) (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14)
    (hr : r.length = a) :
    wtRefuse wtAxis.rows mat (2 ^ a) (2 ^ b) coef (eqTableMsb r) = false := by
  have hel : (eqTableMsb r).length = 2 ^ a := by rw [wt_eqTableMsb_length, hr]
  unfold wtRefuse
  rw [show wtOutputs wtAxis.rows (2 ^ a) (2 ^ b) = 2 ^ a from rfl, wt_isPow2_pow a, wt_isPow2_pow b, hmat, hcl,
    hel, wt_coef_any_false coef hcb, bne_self_eq_false, bne_self_eq_false]
  simp only [Bool.not_true, Bool.or_false]

/-- **THE COLUMN AXIS**: `fold_with_mode(matrix, 2^a, 2^b, Axis::Columns, coefficients, eq_table_msb(r), false)` is
`Ok(foldTab a b wtWCols r)`, for both settings of the deferred-fold switch, word for word. -/
theorem wt_foldWithMode_columns (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ b)
    (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) (hr : r.length = b) :
    wtFoldWithMode wtAxis.columns on mat (2 ^ a) (2 ^ b) coef (eqTableMsb r)
      = .ok (foldTab a b (wtWCols a b mat coef) r) := by
  have hv8 : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127 := fun v hx => ⟨by linarith [(hv v hx).1], (hv v hx).2⟩
  unfold wtFoldWithMode
  rw [wt_refuse_columns a b mat coef r hmat hcl hcb hr, wt_hasMin_false mat hv, wf_if_neg Bool.false_ne_true,
    wf_if_neg Bool.false_ne_true]
  exact congrArg Except.ok (wt_foldCols_tab on a b mat coef r (le_of_eq hmat.symm) hv8 hcl hcb hr)

/-- **THE ROW AXIS**: `fold_with_mode(matrix, 2^a, 2^b, Axis::Rows, coefficients, eq_table_msb(r), false)` is
`Ok(foldTab b a wtWRows r)`, for both settings of the deferred-fold switch, word for word. -/
theorem wt_foldWithMode_rows (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ a)
    (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) (hr : r.length = a) :
    wtFoldWithMode wtAxis.rows on mat (2 ^ a) (2 ^ b) coef (eqTableMsb r)
      = .ok (foldTab b a (wtWRows a b mat coef) r) := by
  have hv8 : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127 := fun v hx => ⟨by linarith [(hv v hx).1], (hv v hx).2⟩
  unfold wtFoldWithMode
  rw [wt_refuse_rows a b mat coef r hmat hcl hcb hr, wt_hasMin_false mat hv, wf_if_neg Bool.false_ne_true,
    wf_if_neg Bool.false_ne_true]
  exact congrArg Except.ok (wt_foldRows_tab on a b mat coef r hv8 hcl hcb hr)

/-! ## 6. The machine's wrapping folds, and the refusals -/

/-- The call of lines 1081–1084 with the machine's wrapping folds of `ExecIntWrap.lean`. -/
def wtFoldAxisIw (ax : wtAxis) (on : Bool) (mat : List ℤ) (rows cols : ℕ) (w : List Fp2) : List Fp2 :=
  match ax with
  | .rows => iwWfFoldRows on mat rows cols w
  | .columns => iwWfFoldCols on mat rows cols w

/-- `fold_with_mode` with `fast = false` as `wtFoldWithMode`, the folds' `i128` accumulators wrapping as the machine's
do. -/
def wtFoldWithModeIw (ax : wtAxis) (on : Bool) (mat : List ℤ) (rows cols : ℕ) (coef : List ℕ) (eq : List Fp2) :
    Except String (List Fp2) :=
  if wtRefuse ax mat rows cols coef eq then .error wtFoldErr
  else if wtHasMin mat then .error wtFoldErr
  else .ok (wtFoldAxisIw ax on mat rows cols (wtWeighted eq coef))

/-- **The column axis on the machine's folds.** -/
theorem wt_foldWithModeIw_columns (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ b)
    (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) (hr : r.length = b) :
    wtFoldWithModeIw wtAxis.columns on mat (2 ^ a) (2 ^ b) coef (eqTableMsb r)
      = .ok (foldTab a b (wtWCols a b mat coef) r) := by
  have hv8 : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127 := fun v hx => ⟨by linarith [(hv v hx).1], (hv v hx).2⟩
  have hv' : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 128 := fun v hx => ⟨(hv8 v hx).1, by linarith [(hv8 v hx).2]⟩
  unfold wtFoldWithModeIw
  rw [wt_refuse_columns a b mat coef r hmat hcl hcb hr, wt_hasMin_false mat hv, wf_if_neg Bool.false_ne_true,
    wf_if_neg Bool.false_ne_true]
  exact congrArg Except.ok ((iwWfFoldCols_eq_model on mat _ _ _ hv').trans
    (wt_foldCols_tab on a b mat coef r (le_of_eq hmat.symm) hv8 hcl hcb hr))

/-- **The row axis on the machine's folds.** -/
theorem wt_foldWithModeIw_rows (on : Bool) (a b : ℕ) (mat : List ℤ) (coef : List ℕ) (r : List Fp2)
    (hmat : mat.length = 2 ^ a * 2 ^ b) (hv : ∀ v ∈ mat, -127 ≤ v ∧ v ≤ 127) (hcl : coef.length = 2 ^ a)
    (hcb : ∀ m ∈ coef, m ≤ 2 ^ 14) (hr : r.length = a) :
    wtFoldWithModeIw wtAxis.rows on mat (2 ^ a) (2 ^ b) coef (eqTableMsb r)
      = .ok (foldTab b a (wtWRows a b mat coef) r) := by
  have hv8 : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 127 := fun v hx => ⟨by linarith [(hv v hx).1], (hv v hx).2⟩
  have hv' : ∀ v ∈ mat, -128 ≤ v ∧ v ≤ 128 := fun v hx => ⟨(hv8 v hx).1, by linarith [(hv8 v hx).2]⟩
  have hwl : (wtWeighted (eqTableMsb r) coef).length = 2 ^ a := by
    rw [wt_weighted_length, wt_eqTableMsb_length, hr, hcl, Nat.min_self]
  unfold wtFoldWithModeIw
  rw [wt_refuse_rows a b mat coef r hmat hcl hcb hr, wt_hasMin_false mat hv, wf_if_neg Bool.false_ne_true,
    wf_if_neg Bool.false_ne_true]
  exact congrArg Except.ok ((iwWfFoldRows_eq_model on mat _ _ _ hv' hwl).trans
    (wt_foldRows_tab on a b mat coef r hv8 hcl hcb hr))

theorem wt_isPow2_false (n : ℕ) (h : ∀ k, 2 ^ k ≠ n) : wtIsPow2 n = false :=
  List.any_eq_false.mpr fun k _ hk => h k (beq_iff_eq.mp hk)

/-- **The model refuses when any one check fails**: a dimension that is no power of two, a product other than the
matrix's length, a weight vector length other than the coefficients' or `eq`'s, a coefficient above `2 ^ 14`
(lines 1053–1060), or the value `-128` in the matrix (lines 1073–1075). -/
theorem wt_foldWithMode_refuses (ax : wtAxis) (on : Bool) (mat : List ℤ) (rows cols : ℕ) (coef : List ℕ)
    (eq : List Fp2)
    (h : (∀ k, 2 ^ k ≠ rows) ∨ (∀ k, 2 ^ k ≠ cols) ∨ rows * cols ≠ mat.length ∨ wtOutputs ax rows cols ≠ coef.length
      ∨ wtOutputs ax rows cols ≠ eq.length ∨ (∃ m ∈ coef, 2 ^ 14 < m) ∨ (-128 : ℤ) ∈ mat) :
    wtFoldWithMode ax on mat rows cols coef eq = .error wtFoldErr := by
  have key : wtRefuse ax mat rows cols coef eq = true ∨ wtHasMin mat = true := by
    rcases h with h | h | h | h | h | h | h
    · left
      unfold wtRefuse
      rw [wt_isPow2_false rows h]
      simp only [Bool.not_false, Bool.true_or]
    · left
      unfold wtRefuse
      rw [wt_isPow2_false cols h]
      simp only [Bool.not_false, Bool.true_or, Bool.or_true]
    · left
      unfold wtRefuse
      rw [show (rows * cols != mat.length) = true from bne_iff_ne.mpr h]
      simp only [Bool.true_or, Bool.or_true]
    · left
      unfold wtRefuse
      rw [show (wtOutputs ax rows cols != coef.length) = true from bne_iff_ne.mpr h]
      simp only [Bool.true_or, Bool.or_true]
    · left
      unfold wtRefuse
      rw [show (wtOutputs ax rows cols != eq.length) = true from bne_iff_ne.mpr h]
      simp only [Bool.true_or, Bool.or_true]
    · left
      unfold wtRefuse
      obtain ⟨m, hm, hlt⟩ := h
      rw [show (coef.any fun m => decide (2 ^ 14 < m)) = true from List.any_eq_true.mpr ⟨m, hm, decide_eq_true hlt⟩]
      simp only [Bool.or_true]
    · right
      exact decide_eq_true h
  unfold wtFoldWithMode
  by_cases hR : wtRefuse ax mat rows cols coef eq = true
  · rw [wf_if_pos hR]
  · rw [wf_if_neg hR, wf_if_pos (key.resolve_left hR)]

end ZK60.Exec

#print axioms ZK60.Exec.wt_word
#print axioms ZK60.Exec.wt_foldCols_tab
#print axioms ZK60.Exec.wt_foldRows_tab
#print axioms ZK60.Exec.wt_foldWithMode_columns
#print axioms ZK60.Exec.wt_foldWithMode_rows
#print axioms ZK60.Exec.wt_foldWithModeIw_columns
#print axioms ZK60.Exec.wt_foldWithModeIw_rows
#print axioms ZK60.Exec.wt_foldWithMode_refuses
