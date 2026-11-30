import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import ZK60Formal.KernelLaunch

/-!
# D84 First-Fold Metal & Dense Adapter Kernel Equivalence (`ZK60Formal.FirstFoldKernel`)

Per-kernel formalization of the final Batch 3 first-fold implementation
(`fd7b309b4`: `wide/row_fold.rs`, `wide/row_fold/round_kernel.rs`,
`wide/row_fold/dense.rs`, and `hashline/src/gpu/metal_first_fold.rs`) on top of
`ZK60Formal.KernelLaunch`:

1. **Column-tiled sparse `round` (`k_sparse_round_*` & `round_kernel.rs`)**:
   - MSB-first `eqMsb` two-level `hi ++ lo` product decomposition
     (`eqMsb_append_split`), matching `eval_eq_bits` and `round_kernel::row_pair`.
   - Column tiling of each weighted term into tiles of width `tCol`
     (`FIRST_FOLD_TILE_COLS = 4096`), linearity of `monomialsOfPair` in the
     left/right row-pair sums, and ascending tile reduction (`sparseRoundColTiled_eq_seq`,
     `sparseRoundColTiled_tile_indep`, `sparseRoundColTiled_eq_termTiled`).
   - Round-1 deferred-row common-factor scaling `(1 - x0)` applied once per
     tile in `finish_tile_reduce` (`deferredRow_round1_scale`).
2. **Race-free in-place `shrink` (`k_shrink_fp2` & `row_fold::shrink`)**:
   - Disjointness of thread write indices `[0, count)` from pairwise other
     threads and from the right-half read indices `[count, 2 * count)`
     (`shrink_tiled_write_indices_disjoint`, `shrink_write_disjoint_right_half`,
     `shrink_thread_isolation`).
   - Tiled and in-place equivalence to sequential `row_fold::shrink`
     (`shrinkTiled_eq_seq`, `shrinkTiled_tile_indep`).
3. **Dense adapter `round` / `fold` / `finish` and Metal 2-round shortcut**:
   - `CpuAdapterState` (`Base` / `Dense`, modeling `wide/row_fold/dense.rs`):
     `cpuAdapter_round_eq_seq`, `cpuAdapter_fold_eq_seq`, and
     `cpuAdapter_foldAll_finish_eq_seq` against the sequential dense fold
     `seqFoldAll` over the zero-padded base matrix.
   - Metal 2-round deferred structural-zero shortcut (`k_fold_r0_paired` +
     `k_fold_r1_mixed` + `k_shrink_fp2`): division-free algebraic identities
     valid for all `x0, x1` (including `x0 ∈ {0, 1}`), two-round buffer equality
     (`metalR1Mat_eq_twoSeqFolds`), and full multi-round `finish` equivalence
     (`metalFirstFold_finish_eq_seq`, `metalFirstFold_tile_indep`).

Models algorithmic tiling, buffer indexing, and exact commutative-ring
arithmetic only (never binaries, thread pools, or GPU hardware). All proofs use
structural list lemmas without `rfl` across distinct fold functions and depend
only on standard Lean axioms.
-/

namespace ZK60.Kernel.FirstFold

open ZK60.Kernel

/-! ## Shared Arithmetic & List Helpers -/

/-- One multilinear row-fold linear interpolation step `l + x * (r - l)`. -/
def rowFoldStep {R : Type*} [Ring R] (l r x : R) : R :=
  l + x * (r - l)

private lemma list_sum_map_mul_left {R : Type*} [NonUnitalNonAssocSemiring R]
    (c : R) (xs : List R) :
    (xs.map (fun v => c * v)).sum = c * xs.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-!
## 1. Column-Tiled Sparse `round` (`k_sparse_round_*` & `round_kernel.rs`)
-/

/-- MSB-first multilinear equality weight `eq(point, idx)`, matching
`wide/row_fold.rs::eq` and `metal_first_fold.rs::eval_eq_bits`. -/
def eqMsb {R : Type*} [Ring R] : List R → ℕ → R
  | [], _ => 1
  | x :: rest, idx =>
      let factor := if (idx / 2 ^ rest.length) % 2 = 0 then 1 - x else x
      factor * eqMsb rest idx

private lemma eqMsb_add_mul_pow {R : Type*} [Ring R] :
    ∀ (p : List R) (a b : ℕ),
      eqMsb p (a * 2 ^ p.length + b) = eqMsb p b
  | [], _, _ => by simp [eqMsb]
  | y :: ps, a, b => by
      simp only [eqMsb, List.length_cons]
      have hp : 2 ^ (ps.length + 1) = 2 ^ ps.length * 2 := pow_succ 2 ps.length
      have harg : a * 2 ^ (ps.length + 1) + b = 2 ^ ps.length * (a * 2) + b := by
        rw [hp]; ring
      have h1 : (a * 2 ^ (ps.length + 1) + b) / 2 ^ ps.length =
          a * 2 + b / 2 ^ ps.length := by
        rw [harg, Nat.mul_add_div (Nat.two_pow_pos _)]
      have h2 : ((a * 2 ^ (ps.length + 1) + b) / 2 ^ ps.length) % 2 =
          (b / 2 ^ ps.length) % 2 := by
        rw [h1, Nat.mul_comm a 2, Nat.mul_add_mod]
      simp only [h2]
      have h3 : a * 2 ^ (ps.length + 1) + b = (a * 2) * 2 ^ ps.length + b := by
        rw [hp]; ring
      rw [h3, eqMsb_add_mul_pow ps (a * 2) b]

/-- Two-level `hi ++ lo` decomposition of `eqMsb`: matches `round_kernel::row_pair`
(`hi`/`lo` split at `TABLE_LOG = 8`) and `k_sparse_round_*` (`hi_log`/`lo_log`). -/
theorem eqMsb_append_split {R : Type*} [CommRing R] :
    ∀ (hi lo : List R) (high low : ℕ),
      low < 2 ^ lo.length →
      eqMsb (hi ++ lo) (high * 2 ^ lo.length + low) = eqMsb hi high * eqMsb lo low
  | [], lo, high, low, _ => by
      simp only [List.nil_append, eqMsb, one_mul]
      exact eqMsb_add_mul_pow lo high low
  | x :: hi, lo, high, low, hlow => by
      simp only [List.cons_append, eqMsb, List.length_append]
      have hpow : 2 ^ (hi.length + lo.length) = 2 ^ hi.length * 2 ^ lo.length := pow_add 2 _ _
      have hdiv :
          (high * 2 ^ lo.length + low) / (2 ^ hi.length * 2 ^ lo.length) =
            high / 2 ^ hi.length := by
        rw [Nat.mul_comm (2 ^ hi.length) (2 ^ lo.length), ← Nat.div_div_eq_div_mul,
          Nat.mul_comm high (2 ^ lo.length), Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlow, Nat.add_zero]
      rw [hpow, hdiv, eqMsb_append_split hi lo high low hlow, ← mul_assoc]

/-- One weighted sparse claim term in `Batch::terms`, with column weight function
`weight k` (`1` for sum terms, `eqMsb point k` for eval terms). -/
structure FoldTerm (R : Type*) where
  row : ℕ
  colStart : ℕ
  len : ℕ
  coeff : R
  weight : ℕ → R

/-- Monomial triple `[c0, c1, c2]` produced from one `(left, right)` row-pair
sum for a term at `row` and `half`, scaled by `scale = coeff * eq(prefix, row / (2 * half))`.
Matches `round_kernel::round_tile` and `metal_first_fold::finish_tile_reduce`. -/
def monomialsOfPair {R : Type*} [Ring R]
    (row half : ℕ) (scale left right : R) : Fin 3 → R :=
  let delta := right - left
  if (row / half) % 2 = 0 then
    fun idx => match idx with
      | ⟨0, _⟩ => scale * left
      | ⟨1, _⟩ => scale * (delta - left)
      | ⟨2, _⟩ => scale * (-delta)
  else
    fun idx => match idx with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => scale * left
      | ⟨2, _⟩ => scale * delta

private lemma monomialsOfPair_zero {R : Type*} [Ring R] (row half : ℕ) (scale : R) :
    monomialsOfPair row half scale 0 0 = 0 := by
  funext ⟨idx, hidx⟩
  unfold monomialsOfPair
  split_ifs <;> match idx, hidx with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp

private lemma monomialsOfPair_add {R : Type*} [Ring R]
    (row half : ℕ) (scale l1 r1 l2 r2 : R) :
    monomialsOfPair row half scale (l1 + l2) (r1 + r2) =
      monomialsOfPair row half scale l1 r1 + monomialsOfPair row half scale l2 r2 := by
  funext ⟨idx, hidx⟩
  unfold monomialsOfPair
  split_ifs
  · match idx, hidx with
    | 0, _ => simp only [Pi.add_apply]; rw [mul_add]
    | 1, _ =>
      simp only [Pi.add_apply]
      have h : (r1 + r2 - (l1 + l2)) - (l1 + l2) = (r1 - l1 - l1) + (r2 - l2 - l2) := by abel
      rw [h, mul_add]
    | 2, _ =>
      simp only [Pi.add_apply]
      have h : -(r1 + r2 - (l1 + l2)) = -(r1 - l1) + -(r2 - l2) := by abel
      rw [h, mul_add]
  · match idx, hidx with
    | 0, _ => simp
    | 1, _ => simp only [Pi.add_apply]; rw [mul_add]
    | 2, _ =>
      simp only [Pi.add_apply]
      have h : r1 + r2 - (l1 + l2) = (r1 - l1) + (r2 - l2) := by abel
      rw [h, mul_add]

private lemma monomialsOfPair_sum {R : Type*} [Ring R]
    {α : Type*} (row half : ℕ) (scale : R) (fl fr : α → R) (xs : List α) :
    (xs.map (fun a => monomialsOfPair row half scale (fl a) (fr a))).sum =
      monomialsOfPair row half scale (xs.map fl).sum (xs.map fr).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (monomialsOfPair_zero row half scale).symm
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (monomialsOfPair_add row half scale (fl a) (fr a) _ _).symm

/-- Sequential row-pair `(left, right)` dot product for a single term over `[0, tm.len)`. -/
def termRowPairSeq {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (r0 r1 : ℕ) (tm : FoldTerm R) : R × R :=
  (((List.range tm.len).map (fun k => tm.weight k * read r0 (tm.colStart + k))).sum,
   ((List.range tm.len).map (fun k => tm.weight k * read r1 (tm.colStart + k))).sum)

/-- Column-tiled row-pair `(left, right)` reduction for a single term over tiles
of width `tCol` (`FIRST_FOLD_TILE_COLS = 4096`). -/
def termRowPairColTiled {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (r0 r1 : ℕ) (tm : FoldTerm R) (tCol : ℕ) : R × R :=
  (launchReduce (fun k => tm.weight k * read r0 (tm.colStart + k)) tm.len tCol,
   launchReduce (fun k => tm.weight k * read r1 (tm.colStart + k)) tm.len tCol)

/-- Column-tiled row-pair reduction equals the sequential dot product for any `tCol > 0`. -/
theorem termRowPairColTiled_eq_seq {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (r0 r1 : ℕ) (tm : FoldTerm R) (tCol : ℕ) (ht : 0 < tCol) :
    termRowPairColTiled read r0 r1 tm tCol = termRowPairSeq read r0 r1 tm := by
  unfold termRowPairColTiled termRowPairSeq
  rw [launchReduce_eq _ tm.len tCol ht, launchReduce_eq _ tm.len tCol ht]

/-- Column-tiled row-pair reduction is independent of the column tile size `tCol`. -/
theorem termRowPairColTiled_tile_indep {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (r0 r1 : ℕ) (tm : FoldTerm R) (tCol tCol' : ℕ)
    (ht : 0 < tCol) (ht' : 0 < tCol') :
    termRowPairColTiled read r0 r1 tm tCol = termRowPairColTiled read r0 r1 tm tCol' := by
  rw [termRowPairColTiled_eq_seq read r0 r1 tm tCol ht,
    termRowPairColTiled_eq_seq read r0 r1 tm tCol' ht']

/-- One term's full 3-monomial contribution for a round with `prefix` and `half`. -/
def termRoundContrib {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ) (tm : FoldTerm R) : Fin 3 → R :=
  let r0 := tm.row % half
  let r1 := r0 + half
  let scale := tm.coeff * eqMsb pref (tm.row / (2 * half))
  let pair := termRowPairSeq read r0 r1 tm
  monomialsOfPair tm.row half scale pair.1 pair.2

/-- Sequential sparse `Batch::round` monomial sum over `terms`. -/
def sparseRoundSeq {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ) (terms : List (FoldTerm R)) : Fin 3 → R :=
  (terms.map (termRoundContrib read pref half)).sum

/-- One column-tile's 3-monomial partial (`finish_tile_reduce` per work-tile). -/
def tileRoundPartial {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ)
    (tm : FoldTerm R) (tl : List ℕ) : Fin 3 → R :=
  let r0 := tm.row % half
  let r1 := r0 + half
  let scale := tm.coeff * eqMsb pref (tm.row / (2 * half))
  let left := (tl.map (fun k => tm.weight k * read r0 (tm.colStart + k))).sum
  let right := (tl.map (fun k => tm.weight k * read r1 (tm.colStart + k))).sum
  monomialsOfPair tm.row half scale left right

/-- Column-tiled sparse `round` (`metal_first_fold.rs::flatten_terms` +
`k_sparse_round_*` + ascending host summation over `partials`). Every term is
split into column tiles of width `tCol`, each tile emits a 3-monomial partial
through `finish_tile_reduce`, and all partials are summed in tile order. -/
def sparseRoundColTiled {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ)
    (terms : List (FoldTerm R)) (tCol : ℕ) : Fin 3 → R :=
  ((terms.map (fun tm =>
    (tiles tm.len tCol).map (tileRoundPartial read pref half tm))).flatten).sum

/-- Column-tiled sparse `round` equals the sequential `Batch::round` sum for
every positive column tile size `tCol`. -/
theorem sparseRoundColTiled_eq_seq {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ)
    (terms : List (FoldTerm R)) (tCol : ℕ) (ht : 0 < tCol) :
    sparseRoundColTiled read pref half terms tCol =
      sparseRoundSeq read pref half terms := by
  unfold sparseRoundColTiled sparseRoundSeq
  rw [List.sum_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tm _
  simp only [Function.comp_apply, termRoundContrib, termRowPairSeq]
  change ((tiles tm.len tCol).map (fun tl =>
    monomialsOfPair tm.row half (tm.coeff * eqMsb pref (tm.row / (2 * half)))
      ((tl.map (fun k => tm.weight k * read (tm.row % half) (tm.colStart + k))).sum)
      ((tl.map (fun k => tm.weight k * read (tm.row % half + half) (tm.colStart + k))).sum))).sum = _
  rw [monomialsOfPair_sum]
  have hL :
      ((tiles tm.len tCol).map (fun tl =>
        (tl.map (fun k => tm.weight k * read (tm.row % half) (tm.colStart + k))).sum)).sum =
      ((List.range tm.len).map (fun k => tm.weight k * read (tm.row % half) (tm.colStart + k))).sum :=
    launchReduce_eq _ tm.len tCol ht
  have hR :
      ((tiles tm.len tCol).map (fun tl =>
        (tl.map (fun k => tm.weight k * read (tm.row % half + half) (tm.colStart + k))).sum)).sum =
      ((List.range tm.len).map (fun k => tm.weight k * read (tm.row % half + half) (tm.colStart + k))).sum :=
    launchReduce_eq _ tm.len tCol ht
  rw [hL, hR]

/-- Tile-size independence for column-tiled sparse `round` (any two column tile
widths `tCol`, `tCol'` give the exact same 3-monomial vector). -/
theorem sparseRoundColTiled_tile_indep {R : Type*} [Ring R]
    (read : ℕ → ℕ → R) (pref : List R) (half : ℕ)
    (terms : List (FoldTerm R)) (tCol tCol' : ℕ) (ht : 0 < tCol) (ht' : 0 < tCol') :
    sparseRoundColTiled read pref half terms tCol =
      sparseRoundColTiled read pref half terms tCol' := by
  rw [sparseRoundColTiled_eq_seq read pref half terms tCol ht,
    sparseRoundColTiled_eq_seq read pref half terms tCol' ht']

/-- Equivalence between Metal's column-tiled sparse `round` (`sparseRoundColTiled`)
and CPU's term-tiled `Batch::round` (`KernelLaunch.batchRoundTiled`, `round_kernel.rs`). -/
theorem sparseRoundColTiled_eq_termTiled {R : Type*} [Ring R]
    (d0 : FoldTerm R) (read : ℕ → ℕ → R) (pref : List R) (half : ℕ)
    (terms : List (FoldTerm R)) (tCol tTerm : ℕ) (hCol : 0 < tCol) (hTerm : 0 < tTerm) :
    sparseRoundColTiled read pref half terms tCol =
      batchRoundTiled (fun i => termRoundContrib read pref half (terms.getD i d0))
        terms.length tTerm := by
  rw [sparseRoundColTiled_eq_seq read pref half terms tCol hCol,
    batchRound_tiled_eq_seq _ terms.length tTerm hTerm]
  unfold sparseRoundSeq batchRoundSeq
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, Option.getD_some]

/-- Round-1 structural-zero shortcut in `k_sparse_round_r1_mixed` / `finish_tile_reduce`:
for a deferred row (`row >= paired0`, right partner `0`), scaling the raw base-field
column sum once by `(1 - x0)` equals summing the Round-0 folded values `v + x0 * (0 - v)`
at each column. -/
theorem deferredRow_round1_scale {R : Type*} [CommRing R]
    (weight readBase : ℕ → R) (x0 : R) (cols : List ℕ) :
    (1 - x0) * (cols.map (fun k => weight k * readBase k)).sum =
      (cols.map (fun k => weight k * rowFoldStep (readBase k) 0 x0)).sum := by
  rw [← list_sum_map_mul_left (1 - x0)]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, rowFoldStep]
  ring

/-!
## 2. Race-Free In-Place `shrink` (Disjoint Halves)

Models `k_shrink_fp2` (`metal_first_fold.rs`) and `row_fold::shrink`
(`wide/row_fold.rs`): a buffer of `2 * count` words is shrunk to `count` words
by assigning thread `gid ∈ [0, count)` to read `(buf[gid], buf[gid + count])`
and write `buf[gid]`.
-/

/-- Pairwise disjointness of tiled write indices across distinct `(tile, lane)`
coordinates in `tiles count t` (`lane₁ < t`, `lane₂ < t`). -/
theorem shrink_tiled_write_indices_disjoint (t tile₁ lane₁ tile₂ lane₂ : ℕ)
    (hl₁ : lane₁ < t) (hl₂ : lane₂ < t)
    (hne : tile₁ ≠ tile₂ ∨ lane₁ ≠ lane₂) :
    tile₁ * t + lane₁ ≠ tile₂ * t + lane₂ := by
  intro heq
  have ht : 0 < t := by omega
  have hdiv : tile₁ = tile₂ := by
    have h1 : (tile₁ * t + lane₁) / t = tile₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hl₁, Nat.add_zero]
    have h2 : (tile₂ * t + lane₂) / t = tile₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hl₂, Nat.add_zero]
    rw [← h1, ← h2, heq]
  have hmod : lane₁ = lane₂ := by
    have h1 : (tile₁ * t + lane₁) % t = lane₁ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl₁]
    have h2 : (tile₂ * t + lane₂) % t = lane₂ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl₂]
    rw [← h1, ← h2, heq]
  rcases hne with h | h
  · exact h hdiv
  · exact h hmod

/-- Every write index in the left half `[0, count)` is disjoint from every
right-half read index in `[count, 2 * count)`. -/
theorem shrink_write_disjoint_right_half (count i₁ i₂ : ℕ) (h₁ : i₁ < count) :
    i₁ ≠ i₂ + count := by
  omega

/-- Complete thread-level data-race freedom for in-place `k_shrink_fp2`:
for any two distinct threads `i₁ ≠ i₂` in `[0, count)`, thread `i₂`'s write
target `i₂` collides with neither of thread `i₁`'s read locations (`i₁` and
`i₁ + count`), and all reads/writes remain inside `[0, 2 * count)`. -/
theorem shrink_thread_isolation (count i₁ i₂ : ℕ)
    (h₁ : i₁ < count) (h₂ : i₂ < count) (hne : i₁ ≠ i₂) :
    i₂ ≠ i₁ ∧ i₂ ≠ i₁ + count ∧ i₁ + count < 2 * count ∧ i₂ < 2 * count := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Sequential `row_fold::shrink` (`wide/row_fold.rs:639`): splits `buf` into
left half `buf.take count` and right half `buf.drop count` and zips with
`rowFoldStep`. -/
def shrinkSeq {R : Type*} [Ring R] (buf : List R) (x : R) (count : ℕ) : List R :=
  List.zipWith (fun l r => rowFoldStep l r x) (buf.take count) (buf.drop count)

/-- Tiled `k_shrink_fp2` over `[0, count)` via `Kernel.launchMap`. -/
def shrinkTiled {R : Type*} [Ring R]
    (buf : List R) (x : R) (count t : ℕ) : List R :=
  launchMap (fun gid => rowFoldStep (buf.getD gid 0) (buf.getD (gid + count) 0) x) count t

/-- Sequential in-place update of indices `0, 1, ..., k - 1` of `buf` in
ascending order (`buf[i] := rowFoldStep buf[i] buf[i + count] x`), modeling
an in-place buffer mutated without a ping-pong copy. -/
def shrinkInPlacePrefix {R : Type*} [Ring R]
    (x : R) (count : ℕ) : ℕ → List R → List R
  | 0, buf => buf
  | k + 1, buf =>
      let prev := shrinkInPlacePrefix x count k buf
      prev.set k (rowFoldStep (prev.getD k 0) (prev.getD (k + count) 0) x)

/-- Full in-place `shrink`: updates `[0, count)` in place then truncates to `count`. -/
def shrinkInPlace {R : Type*} [Ring R] (buf : List R) (x : R) (count : ℕ) : List R :=
  (shrinkInPlacePrefix x count count buf).take count

private lemma shrinkInPlacePrefix_length {R : Type*} [Ring R]
    (x : R) (count : ℕ) :
    ∀ (k : ℕ) (buf : List R), (shrinkInPlacePrefix x count k buf).length = buf.length
  | 0, _ => rfl
  | k + 1, buf => by
    simp only [shrinkInPlacePrefix, List.length_set]
    exact shrinkInPlacePrefix_length x count k buf

private lemma shrinkInPlacePrefix_getD_ge {R : Type*} [Ring R]
    (x : R) (count : ℕ) :
    ∀ (k : ℕ) (buf : List R) (j : ℕ),
      k ≤ j → (shrinkInPlacePrefix x count k buf).getD j 0 = buf.getD j 0
  | 0, _, _, _ => rfl
  | k + 1, buf, j, hkj => by
    simp only [shrinkInPlacePrefix]
    have hne : k ≠ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    simp only [hne, ite_false, ← List.getD_eq_getElem?_getD]
    exact shrinkInPlacePrefix_getD_ge x count k buf j (by omega)

private lemma shrinkInPlacePrefix_getD_lt {R : Type*} [Ring R]
    (x : R) (count : ℕ) :
    ∀ (k : ℕ) (buf : List R) (j : ℕ),
      k ≤ count → 2 * count ≤ buf.length → j < k →
      (shrinkInPlacePrefix x count k buf).getD j 0 =
        rowFoldStep (buf.getD j 0) (buf.getD (j + count) 0) x
  | 0, _, _, _, _, hj => by omega
  | k + 1, buf, j, hk, hlen, hj => by
    simp only [shrinkInPlacePrefix]
    by_cases hkj : k = j
    · subst hkj
      have hplen : k < (shrinkInPlacePrefix x count k buf).length := by
        rw [shrinkInPlacePrefix_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      simp only [ite_true, hplen, Option.getD_some]
      rw [shrinkInPlacePrefix_getD_ge x count k buf k (le_refl _),
        shrinkInPlacePrefix_getD_ge x count k buf (k + count) (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      simp only [hkj, ite_false, ← List.getD_eq_getElem?_getD]
      exact shrinkInPlacePrefix_getD_lt x count k buf j (by omega) hlen (by omega)

/-- Tiled `k_shrink_fp2` equals sequential `row_fold::shrink` when `buf.length = 2 * count`. -/
theorem shrinkTiled_eq_seq {R : Type*} [Ring R]
    (buf : List R) (x : R) (count t : ℕ) (ht : 0 < t) (hlen : buf.length = 2 * count) :
    shrinkTiled buf x count t = shrinkSeq buf x count := by
  unfold shrinkTiled shrinkSeq
  rw [launchMap_eq _ count t ht]
  apply List.ext_getElem
  · simp [List.length_zipWith, hlen]; omega
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    have hi_buf : i < buf.length := by omega
    have hi_r : i + count < buf.length := by omega
    have htake : i < (buf.take count).length := by simp [hlen]; omega
    have hdrop : i < (buf.drop count).length := by simp [hlen]; omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_buf,
      List.getElem?_eq_getElem hi_r, Option.getD_some, Nat.add_comm count i]

/-- Tile-size independence for `k_shrink_fp2`. -/
theorem shrinkTiled_tile_indep {R : Type*} [Ring R]
    (buf : List R) (x : R) (count t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') (hlen : buf.length = 2 * count) :
    shrinkTiled buf x count t = shrinkTiled buf x count t' := by
  rw [shrinkTiled_eq_seq buf x count t ht hlen,
    shrinkTiled_eq_seq buf x count t' ht' hlen]

/-- In-place mutation of `[0, count)` followed by truncation equals sequential
`row_fold::shrink` (no ping-pong copy needed). -/
theorem shrinkInPlace_eq_seq {R : Type*} [Ring R]
    (buf : List R) (x : R) (count : ℕ) (hlen : buf.length = 2 * count) :
    shrinkInPlace buf x count = shrinkSeq buf x count := by
  unfold shrinkInPlace shrinkSeq
  apply List.ext_getElem
  · simp [shrinkInPlacePrefix_length, List.length_zipWith, hlen]; omega
  · intro i hi1 _
    have hi : i < count := by
      simp only [List.length_take, shrinkInPlacePrefix_length, hlen] at hi1
      omega
    have hplen : i < (shrinkInPlacePrefix x count count buf).length := by
      rw [shrinkInPlacePrefix_length]; omega
    have hi_buf : i < buf.length := by omega
    have hi_r : i + count < buf.length := by omega
    have hres := shrinkInPlacePrefix_getD_lt x count count buf i (le_refl _) (by omega) hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen,
      List.getElem?_eq_getElem hi_buf, List.getElem?_eq_getElem hi_r, Option.getD_some] at hres
    simp only [List.getElem_take, List.getElem_zipWith, List.getElem_drop, Nat.add_comm count i]
    exact hres

/-!
## 3. Dense Adapter (`wide/row_fold/dense.rs`) & Metal 2-Round Shortcut Equivalence
-/

/-- Zero-padded dense row-major matrix of shape `(extent, width)` built from
`readBase row col` for `row < totalRows` and `0` for `row ≥ totalRows`. -/
def padBaseMat {R : Type*} [Zero R]
    (readBase : ℕ → ℕ → R) (totalRows extent width : ℕ) : List R :=
  (List.range (extent * width)).map (fun idx =>
    let row := idx / width
    let col := idx % width
    if row < totalRows then readBase row col else 0)

/-- Lookup word `(row, col)` from a row-major flat buffer of stride `width`. -/
def denseRead {R : Type*} [Zero R] (buf : List R) (width row col : ℕ) : R :=
  buf.getD (row * width + col) 0

/-- Virtual lookup word `(row, col)` from `BaseRows` (`wide/row_fold/dense.rs:21`),
returning `0` for rows `≥ totalRows`. -/
def baseRead {R : Type*} [Zero R]
    (readBase : ℕ → ℕ → R) (totalRows row col : ℕ) : R :=
  if row < totalRows then readBase row col else 0

private lemma padBaseMat_length {R : Type*} [Zero R]
    (readBase : ℕ → ℕ → R) (totalRows extent width : ℕ) :
    (padBaseMat readBase totalRows extent width).length = extent * width := by
  simp [padBaseMat]

private lemma denseRead_padBaseMat {R : Type*} [Zero R]
    (readBase : ℕ → ℕ → R) (totalRows extent width row col : ℕ)
    (hrow : row < extent) (hcol : col < width) :
    denseRead (padBaseMat readBase totalRows extent width) width row col =
      baseRead readBase totalRows row col := by
  unfold denseRead padBaseMat baseRead
  have hlt : row * width + col < extent * width := by
    calc row * width + col < row * width + width := Nat.add_lt_add_left hcol _
      _ = (row + 1) * width := by rw [Nat.succ_mul]
      _ ≤ extent * width := Nat.mul_le_mul_right width hrow
  have hlen : row * width + col <
      ((List.range (extent * width)).map (fun idx =>
        if idx / width < totalRows then readBase (idx / width) (idx % width) else 0)).length := by
    simp [hlt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]
  have hw : 0 < width := by omega
  have hdiv : (row * width + col) / width = row := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hcol, Nat.add_zero]
  have hmod : (row * width + col) % width = col := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
  rw [hdiv, hmod]

/-- One sequential dense fold step (halving `buf` via `shrinkSeq`). -/
def seqFoldStep {R : Type*} [Ring R] (buf : List R) (x : R) : List R :=
  shrinkSeq buf x (buf.length / 2)

/-- Sequential dense fold over a sequence of round challenges `xs`. -/
def seqFoldAll {R : Type*} [Ring R] (buf : List R) (xs : List R) : List R :=
  xs.foldl seqFoldStep buf

private lemma seqFoldStep_length {R : Type*} [Ring R] (buf : List R) (x : R)
    (heven : ∃ m, buf.length = 2 * m) :
    (seqFoldStep buf x).length = buf.length / 2 := by
  rcases heven with ⟨m, hm⟩
  unfold seqFoldStep shrinkSeq
  simp [List.length_zipWith, hm]; omega

private lemma seqFoldStep_getD {R : Type*} [Ring R]
    (buf : List R) (x : R) (half width row col : ℕ)
    (hlen : buf.length = 2 * (half * width))
    (hrow : row < half) (hcol : col < width) :
    denseRead (seqFoldStep buf x) width row col =
      rowFoldStep (denseRead buf width row col) (denseRead buf width (row + half) col) x := by
  unfold denseRead seqFoldStep shrinkSeq
  have hdiv : buf.length / 2 = half * width := by omega
  rw [hdiv]
  have hidx : row * width + col < half * width := by
    calc row * width + col < row * width + width := Nat.add_lt_add_left hcol _
      _ = (row + 1) * width := by rw [Nat.succ_mul]
      _ ≤ half * width := Nat.mul_le_mul_right width hrow
  have hzlen : row * width + col <
      (List.zipWith (fun l r => rowFoldStep l r x)
        (buf.take (half * width)) (buf.drop (half * width))).length := by
    simp [List.length_zipWith, hlen, hidx]; omega
  have hblen1 : row * width + col < buf.length := by omega
  have hblen2 : (row + half) * width + col < buf.length := by
    have : (row + half) * width + col = half * width + (row * width + col) := by ring
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hzlen, Option.getD_some,
    List.getElem_zipWith, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblen1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblen2, Option.getD_some]
  have heq : half * width + (row * width + col) = (row + half) * width + col := by ring
  simp only [heq]

/-- Model of `wide/row_fold/dense.rs::CpuMessage`: either the unmaterialized
`base` base-field planes or the materialized `dense` extension-field buffer. -/
inductive CpuAdapterState (R : Type*) where
  | base (readBase : ℕ → ℕ → R) (totalRows extent width : ℕ)
  | dense (words : List R) (width : ℕ)

/-- Logical dense buffer represented by a `CpuAdapterState`. -/
def CpuAdapterState.materialize {R : Type*} [Zero R] : CpuAdapterState R → List R
  | .base readBase totalRows extent width => padBaseMat readBase totalRows extent width
  | .dense words _ => words

/-- `CpuMessage::round` (`wide/row_fold/dense.rs:37`). -/
def cpuAdapterRound {R : Type*} [Ring R]
    (st : CpuAdapterState R) (pref : List R) (half : ℕ)
    (terms : List (FoldTerm R)) : Fin 3 → R :=
  match st with
  | .base readBase totalRows _ _ =>
      sparseRoundSeq (baseRead readBase totalRows) pref half terms
  | .dense words width =>
      sparseRoundSeq (denseRead words width) pref half terms

/-- `CpuMessage::fold` (`wide/row_fold/dense.rs:44`): materializes the first
folded half from `Base`, and runs `shrinkSeq` on `Dense`. -/
def cpuAdapterFold {R : Type*} [Ring R] (st : CpuAdapterState R) (x : R) :
    CpuAdapterState R :=
  match st with
  | .base readBase totalRows extent width =>
      let half := extent / 2
      let words :=
        ((List.range half).map (fun i =>
          (List.range width).map (fun j =>
            rowFoldStep (baseRead readBase totalRows i j)
              (baseRead readBase totalRows (i + half) j) x))).flatten
      .dense words width
  | .dense words width =>
      .dense (seqFoldStep words x) width

/-- `CpuMessage::finish` (`wide/row_fold/dense.rs:65`). -/
def cpuAdapterFinish {R : Type*} [Zero R] : CpuAdapterState R → List R
  | .dense words _ => words
  | .base readBase totalRows extent width => padBaseMat readBase totalRows extent width

/-- Multi-round fold through the dense adapter (`for x in xs { msg = msg.fold(x) }`). -/
def cpuAdapterFoldAll {R : Type*} [Ring R]
    (st : CpuAdapterState R) (xs : List R) : CpuAdapterState R :=
  xs.foldl cpuAdapterFold st

/-- `CpuMessage::round` equals `sparseRoundSeq` on the materialized dense state
(for any active round `0 < half` with in-bounds term column spans). -/
theorem cpuAdapter_round_eq_seq {R : Type*} [Ring R]
    (st : CpuAdapterState R) (pref : List R) (half : ℕ) (hhalf : 0 < half)
    (terms : List (FoldTerm R))
    (hbounds : match st with
      | .base _ _ extent width => 2 * half = extent ∧ ∀ tm ∈ terms, tm.colStart + tm.len ≤ width
      | .dense _ _ => True) :
    cpuAdapterRound st pref half terms =
      sparseRoundSeq
        (denseRead st.materialize (match st with | .base _ _ _ w => w | .dense _ w => w))
        pref half terms := by
  cases st with
  | dense words width =>
      simp only [cpuAdapterRound, CpuAdapterState.materialize]
  | base readBase totalRows extent width =>
      rcases hbounds with ⟨h2, hcols⟩
      simp only [cpuAdapterRound, sparseRoundSeq, CpuAdapterState.materialize]
      congr 1
      apply List.map_congr_left
      intro tm htm
      have htm_col := hcols tm htm
      dsimp only [termRoundContrib, termRowPairSeq]
      have hr0 : tm.row % half < extent := by
        have := Nat.mod_lt tm.row hhalf; omega
      have hr1 : tm.row % half + half < extent := by
        have := Nat.mod_lt tm.row hhalf; omega
      have hL :
          (List.range tm.len).map (fun k =>
            tm.weight k * baseRead readBase totalRows (tm.row % half) (tm.colStart + k)) =
          (List.range tm.len).map (fun k =>
            tm.weight k * denseRead (padBaseMat readBase totalRows extent width) width
              (tm.row % half) (tm.colStart + k)) := by
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        rw [denseRead_padBaseMat readBase totalRows extent width _ _ hr0 (by omega)]
      have hR :
          (List.range tm.len).map (fun k =>
            tm.weight k * baseRead readBase totalRows (tm.row % half + half) (tm.colStart + k)) =
          (List.range tm.len).map (fun k =>
            tm.weight k * denseRead (padBaseMat readBase totalRows extent width) width
              (tm.row % half + half) (tm.colStart + k)) := by
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        rw [denseRead_padBaseMat readBase totalRows extent width _ _ hr1 (by omega)]
      rw [hL, hR]

private lemma range_add_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private lemma flatten_range_matrix {α : Type*} (rows width : ℕ) (f : ℕ → ℕ → α) :
    ((List.range rows).map (fun i => (List.range width).map (fun j => f i j))).flatten =
      (List.range (rows * width)).map (fun idx => f (idx / width) (idx % width)) := by
  induction rows with
  | zero => simp
  | succ rows ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, ih, Nat.succ_mul, range_add_split (rows * width) width,
      List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply]
    have hw : 0 < width := by omega
    rw [Nat.mul_comm rows width, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- `CpuMessage::fold` preserves materialization: folding `st` via `cpuAdapterFold`
and materializing produces the exact same buffer as `seqFoldStep st.materialize x`. -/
theorem cpuAdapter_fold_eq_seq {R : Type*} [Ring R]
    (st : CpuAdapterState R) (x : R)
    (heven : match st with | .base _ _ extent _ => 2 * (extent / 2) = extent | .dense _ _ => True) :
    (cpuAdapterFold st x).materialize = seqFoldStep st.materialize x := by
  cases st with
  | dense words width =>
      simp only [cpuAdapterFold, CpuAdapterState.materialize]
  | base readBase totalRows extent width =>
      simp only [cpuAdapterFold, CpuAdapterState.materialize]
      rw [flatten_range_matrix]
      unfold seqFoldStep shrinkSeq
      have hlen : (padBaseMat readBase totalRows extent width).length =
          2 * ((extent / 2) * width) := by
        rw [padBaseMat_length]
        have : 2 * ((extent / 2) * width) = (2 * (extent / 2)) * width := by ring
        rw [this, heven]
      have hdiv : (padBaseMat readBase totalRows extent width).length / 2 = (extent / 2) * width := by
        omega
      rw [hdiv]
      apply List.ext_getElem
      · simp [List.length_zipWith, hlen]; omega
      · intro idx hi1 _
        simp only [List.length_map, List.length_range] at hi1
        have hw : 0 < width := by
          by_contra h0
          have hw0 : width = 0 := by omega
          subst hw0
          simp at hi1
        have hrow : idx / width < extent / 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi1)
        have hcol : idx % width < width := Nat.mod_lt idx hw
        have hrow_l : idx / width < extent := by omega
        have hrow_r : idx / width + extent / 2 < extent := by omega
        have htake_i : idx < (padBaseMat readBase totalRows extent width).length := by omega
        have hdrop_i : (extent / 2) * width + idx < (padBaseMat readBase totalRows extent width).length := by
          omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
          List.getElem_take, List.getElem_drop]
        have hl := denseRead_padBaseMat readBase totalRows extent width (idx / width) (idx % width) hrow_l hcol
        have hr := denseRead_padBaseMat readBase totalRows extent width (idx / width + extent / 2) (idx % width) hrow_r hcol
        unfold denseRead at hl hr
        have hidx_eq : idx / width * width + idx % width = idx := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        have hidx_r_eq : (idx / width + extent / 2) * width + idx % width =
            (extent / 2) * width + idx := by
          have : (idx / width + extent / 2) * width + idx % width =
              (extent / 2) * width + (idx / width * width + idx % width) := by ring
          rw [this, hidx_eq]
        rw [hidx_eq] at hl
        rw [hidx_r_eq] at hr
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htake_i,
          List.getElem?_eq_getElem hdrop_i, Option.getD_some] at hl hr
        rw [← hl, ← hr]

private lemma cpuAdapterFoldAll_dense_materialize {R : Type*} [Ring R] :
    ∀ (xs : List R) (words : List R) (width : ℕ),
      (cpuAdapterFoldAll (.dense words width) xs).materialize = seqFoldAll words xs
  | [], words, width => by
      unfold cpuAdapterFoldAll seqFoldAll
      rw [List.foldl_nil, List.foldl_nil]
      simp only [CpuAdapterState.materialize]
  | x :: rest, words, width => by
      unfold cpuAdapterFoldAll seqFoldAll
      rw [List.foldl_cons, List.foldl_cons]
      simp only [cpuAdapterFold]
      exact cpuAdapterFoldAll_dense_materialize rest (seqFoldStep words x) width

/-- End-to-end dense adapter equivalence (`wide/row_fold/dense.rs`): starting
from `Base`, folding through any non-empty sequence of challenges `x :: xs` and
calling `finish` yields the exact same terminal row as `seqFoldAll` on the
padded dense base matrix. -/
theorem cpuAdapter_foldAll_finish_eq_seq {R : Type*} [Ring R]
    (readBase : ℕ → ℕ → R) (totalRows extent width : ℕ)
    (heven : 2 * (extent / 2) = extent) (x : R) (xs : List R) :
    cpuAdapterFinish (cpuAdapterFoldAll (.base readBase totalRows extent width) (x :: xs)) =
      seqFoldAll (padBaseMat readBase totalRows extent width) (x :: xs) := by
  have hfin : ∀ (st : CpuAdapterState R), cpuAdapterFinish st = st.materialize := by
    intro st; cases st <;> rfl
  rw [hfin]
  unfold cpuAdapterFoldAll seqFoldAll
  rw [List.foldl_cons, List.foldl_cons]
  have hstep :
      (cpuAdapterFold (.base readBase totalRows extent width) x).materialize =
        seqFoldStep (padBaseMat readBase totalRows extent width) x :=
    cpuAdapter_fold_eq_seq (.base readBase totalRows extent width) x heven
  cases hfold : cpuAdapterFold (.base readBase totalRows extent width) x with
  | base _ _ _ _ =>
      simp [cpuAdapterFold] at hfold
  | dense words w =>
      rw [hfold] at hstep
      simp only [CpuAdapterState.materialize] at hstep
      rw [← hstep]
      exact cpuAdapterFoldAll_dense_materialize xs words w

/-!
### Metal 2-Round Deferred Structural-Zero Shortcut (`k_fold_r0_paired` + `k_fold_r1_mixed`)

Proves exact algebraic equivalence of Metal's Round-0/Round-1 deferred-zero fold
for every `(row, col)` with zero division (valid even at `x0 ∈ {0, 1}`).
-/

/-- Unpaired Round-0 row (`row ≥ paired0`, right partner `0`): `rowFoldStep l 0 x0 = (1 - x0) * l`. -/
theorem metalFoldR0_unpaired_eq {R : Type*} [CommRing R] (l x0 : R) :
    rowFoldStep l 0 x0 = (1 - x0) * l := by
  unfold rowFoldStep
  ring

/-- Round-1 mixed fold, case 2 (`row < paired0 ≤ row + half1`):
left is in `r0_paired`, right is deferred base-field `r_fp` with common factor `(1 - x0)`. -/
theorem metalFoldR1_case_left_paired {R : Type*} [CommRing R] (l r_fp x0 x1 : R) :
    (1 - x1) * l + (x1 * (1 - x0)) * r_fp =
      rowFoldStep l (rowFoldStep r_fp 0 x0) x1 := by
  unfold rowFoldStep
  ring

/-- Round-1 mixed fold, case 3 (`paired0 ≤ row`):
both left and right are deferred base-field rows with common factor `(1 - x0)`. -/
theorem metalFoldR1_case_both_deferred {R : Type*} [CommRing R] (l_fp r_fp x0 x1 : R) :
    ((1 - x1) * (1 - x0)) * l_fp + (x1 * (1 - x0)) * r_fp =
      rowFoldStep (rowFoldStep l_fp 0 x0) (rowFoldStep r_fp 0 x0) x1 := by
  unfold rowFoldStep
  ring

/-- `k_fold_r0_paired` output entry `(row, col)` for `row < paired0`. -/
def metalR0PairedWord {R : Type*} [Ring R]
    (readBase : ℕ → ℕ → R) (totalRows half0 : ℕ) (x0 : R) (row col : ℕ) : R :=
  rowFoldStep (baseRead readBase totalRows row col)
    (baseRead readBase totalRows (row + half0) col) x0

/-- `k_fold_r1_mixed` output buffer (`quarter * width` words) directly into `msg_buf`. -/
def metalR1Mat {R : Type*} [CommRing R]
    (readBase : ℕ → ℕ → R) (totalRows quarter width : ℕ) (x0 x1 : R) : List R :=
  let half0 := 2 * quarter
  let paired0 := totalRows - half0
  let oneMinusX0 := 1 - x0
  let oneMinusX1 := 1 - x1
  let leftBase := oneMinusX1 * oneMinusX0
  let rightBase := x1 * oneMinusX0
  (List.range (quarter * width)).map (fun gid =>
    let row := gid / width
    let col := gid % width
    let rRow := row + quarter
    if rRow < paired0 then
      let l := metalR0PairedWord readBase totalRows half0 x0 row col
      let r := metalR0PairedWord readBase totalRows half0 x0 rRow col
      rowFoldStep l r x1
    else if row < paired0 then
      let l := metalR0PairedWord readBase totalRows half0 x0 row col
      let rFp := baseRead readBase totalRows rRow col
      oneMinusX1 * l + rightBase * rFp
    else
      let lFp := baseRead readBase totalRows row col
      let rFp := baseRead readBase totalRows rRow col
      leftBase * lFp + rightBase * rFp)

/-- Exact two-round buffer equality: Metal's `k_fold_r0_paired` followed by
`k_fold_r1_mixed` (`metalR1Mat`) produces the exact same `quarter * width`
extension-field buffer as two sequential dense folds (`seqFoldStep` twice)
over `padBaseMat`, for all `x0, x1` (including `x0 ∈ {0, 1}`). -/
theorem metalR1Mat_eq_twoSeqFolds {R : Type*} [CommRing R]
    (readBase : ℕ → ℕ → R) (totalRows quarter width : ℕ) (x0 x1 : R)
    (hlo : 2 * quarter ≤ totalRows) :
    metalR1Mat readBase totalRows quarter width x0 x1 =
      seqFoldStep (seqFoldStep (padBaseMat readBase totalRows (4 * quarter) width) x0) x1 := by
  set buf0 := padBaseMat readBase totalRows (4 * quarter) width
  set buf1 := seqFoldStep buf0 x0
  set buf2 := seqFoldStep buf1 x1
  have hlen0 : buf0.length = 2 * ((2 * quarter) * width) := by
    change (padBaseMat readBase totalRows (4 * quarter) width).length = _
    rw [padBaseMat_length]; ring
  have hlen1 : buf1.length = 2 * (quarter * width) := by
    have h1 : buf1.length = buf0.length / 2 :=
      seqFoldStep_length buf0 x0 ⟨(2 * quarter) * width, hlen0⟩
    have hmul : (2 * quarter) * width = 2 * (quarter * width) := by ring
    omega
  have hlen2 : buf2.length = quarter * width := by
    have h2 : buf2.length = buf1.length / 2 :=
      seqFoldStep_length buf1 x1 ⟨quarter * width, hlen1⟩
    omega
  apply List.ext_getElem
  · simp [metalR1Mat, hlen2]
  · intro gid hgid _
    simp only [metalR1Mat, List.length_map, List.length_range] at hgid
    have hw : 0 < width := by
      by_contra h0
      have hw0 : width = 0 := by omega
      subst hw0
      simp at hgid
    have hrow : gid / width < quarter := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hgid)
    have hcol : gid % width < width := Nat.mod_lt gid hw
    have hgid_eq : gid / width * width + gid % width = gid := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hbuf2_gid : gid < buf2.length := by omega
    have hstep2 := seqFoldStep_getD buf1 x1 quarter width (gid / width) (gid % width) hlen1 hrow hcol
    have hstep1_l := seqFoldStep_getD buf0 x0 (2 * quarter) width (gid / width) (gid % width) hlen0 (by omega) hcol
    have hstep1_r := seqFoldStep_getD buf0 x0 (2 * quarter) width (gid / width + quarter) (gid % width) hlen0 (by omega) hcol
    have hread0_ll := denseRead_padBaseMat readBase totalRows (4 * quarter) width (gid / width) (gid % width) (by omega) hcol
    have hread0_lr := denseRead_padBaseMat readBase totalRows (4 * quarter) width (gid / width + 2 * quarter) (gid % width) (by omega) hcol
    have hread0_rl := denseRead_padBaseMat readBase totalRows (4 * quarter) width (gid / width + quarter) (gid % width) (by omega) hcol
    have hread0_rr := denseRead_padBaseMat readBase totalRows (4 * quarter) width (gid / width + quarter + 2 * quarter) (gid % width) (by omega) hcol
    have hbuf2_val :
        buf2[gid] =
          rowFoldStep
            (rowFoldStep (baseRead readBase totalRows (gid / width) (gid % width))
              (baseRead readBase totalRows (gid / width + 2 * quarter) (gid % width)) x0)
            (rowFoldStep (baseRead readBase totalRows (gid / width + quarter) (gid % width))
              (baseRead readBase totalRows (gid / width + quarter + 2 * quarter) (gid % width)) x0)
            x1 := by
      have hd : denseRead buf2 width (gid / width) (gid % width) = buf2[gid] := by
        unfold denseRead
        rw [hgid_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbuf2_gid, Option.getD_some]
      rw [← hd, hstep2, hstep1_l, hstep1_r, hread0_ll, hread0_lr, hread0_rl, hread0_rr]
    rw [hbuf2_val]
    simp only [metalR1Mat, List.getElem_map, List.getElem_range]
    split_ifs with h1 h2
    · simp only [metalR0PairedWord]
    · have hr_zero : baseRead readBase totalRows (gid / width + quarter + 2 * quarter) (gid % width) = 0 := by
        unfold baseRead
        have : ¬ (gid / width + quarter + 2 * quarter < totalRows) := by omega
        simp [this]
      rw [hr_zero]
      exact metalFoldR1_case_left_paired _ _ x0 x1
    · have hl_zero : baseRead readBase totalRows (gid / width + 2 * quarter) (gid % width) = 0 := by
        unfold baseRead
        have : ¬ (gid / width + 2 * quarter < totalRows) := by omega
        simp [this]
      have hr_zero : baseRead readBase totalRows (gid / width + quarter + 2 * quarter) (gid % width) = 0 := by
        unfold baseRead
        have : ¬ (gid / width + quarter + 2 * quarter < totalRows) := by omega
        simp [this]
      rw [hl_zero, hr_zero]
      exact metalFoldR1_case_both_deferred _ _ x0 x1

/-- Tiled in-place shrink pass over remaining rounds `2..k-1` (`k_shrink_fp2`). -/
def metalRemainingShrinks {R : Type*} [Ring R]
    (t : ℕ) (buf : List R) (xs : List R) : List R :=
  xs.foldl (fun b x => shrinkTiled b x (b.length / 2) t) buf

private lemma metalRemainingShrinks_eq_seq {R : Type*} [Ring R] (t : ℕ) (ht : 0 < t) :
    ∀ (xs : List R) (m : ℕ) (buf : List R),
      buf.length = 2 ^ xs.length * m →
      metalRemainingShrinks t buf xs = seqFoldAll buf xs
  | [], m, buf, _ => by
      unfold metalRemainingShrinks seqFoldAll
      rw [List.foldl_nil, List.foldl_nil]
  | x :: rest, m, buf, hlen => by
      unfold metalRemainingShrinks seqFoldAll
      rw [List.foldl_cons, List.foldl_cons]
      have hlen2 : buf.length = 2 * (2 ^ rest.length * m) := by
        simp only [List.length_cons, pow_succ] at hlen
        calc buf.length = 2 ^ rest.length * 2 * m := hlen
          _ = 2 * (2 ^ rest.length * m) := by ring
      have hdiv : buf.length / 2 = 2 ^ rest.length * m := by omega
      have hstep : shrinkTiled buf x (buf.length / 2) t = seqFoldStep buf x := by
        rw [hdiv]
        unfold seqFoldStep
        rw [hdiv]
        exact shrinkTiled_eq_seq buf x (2 ^ rest.length * m) t ht hlen2
      rw [hstep]
      have hnext_len : (seqFoldStep buf x).length = 2 ^ rest.length * m := by
        have hs := seqFoldStep_length buf x ⟨2 ^ rest.length * m, hlen2⟩
        omega
      exact metalRemainingShrinks_eq_seq t ht rest m (seqFoldStep buf x) hnext_len

/-- Full Metal first-fold backend (`metal_first_fold.rs`):
`k_fold_r0_paired` -> `k_fold_r1_mixed` -> `k_shrink_fp2`^`xs.length` -> `finish`. -/
def metalFirstFoldFinish {R : Type*} [CommRing R]
    (readBase : ℕ → ℕ → R) (totalRows width t : ℕ) (x0 x1 : R) (xs : List R) : List R :=
  let quarter := 2 ^ xs.length
  let msgBuf := metalR1Mat readBase totalRows quarter width x0 x1
  metalRemainingShrinks t msgBuf xs

/-- End-to-end Metal first-fold equivalence: for `extent = 2 ^ (xs.length + 2)`
and `extent / 2 ≤ totalRows`, the Metal first-fold state machine
produces the exact same `width`-word terminal vector as `seqFoldAll` over the
padded base matrix (and therefore matches `CpuMessage::finish`). -/
theorem metalFirstFold_finish_eq_seq {R : Type*} [CommRing R]
    (readBase : ℕ → ℕ → R) (totalRows width t : ℕ) (ht : 0 < t)
    (x0 x1 : R) (xs : List R)
    (hlo : 2 * 2 ^ xs.length ≤ totalRows) :
    metalFirstFoldFinish readBase totalRows width t x0 x1 xs =
      seqFoldAll (padBaseMat readBase totalRows (4 * 2 ^ xs.length) width) (x0 :: x1 :: xs) := by
  dsimp only [metalFirstFoldFinish]
  rw [metalR1Mat_eq_twoSeqFolds readBase totalRows (2 ^ xs.length) width x0 x1 hlo]
  have hbuf1_len :
      (seqFoldStep (seqFoldStep (padBaseMat readBase totalRows (4 * 2 ^ xs.length) width) x0) x1).length =
        2 ^ xs.length * width := by
    have hlen0 : (padBaseMat readBase totalRows (4 * 2 ^ xs.length) width).length =
        2 * ((2 * 2 ^ xs.length) * width) := by
      rw [padBaseMat_length]; ring
    have h1 := seqFoldStep_length _ x0 ⟨(2 * 2 ^ xs.length) * width, hlen0⟩
    have hmul : (2 * 2 ^ xs.length) * width = 2 * (2 ^ xs.length * width) := by ring
    have hlen1 : (seqFoldStep (padBaseMat readBase totalRows (4 * 2 ^ xs.length) width) x0).length =
        2 * (2 ^ xs.length * width) := by omega
    have h2 := seqFoldStep_length _ x1 ⟨2 ^ xs.length * width, hlen1⟩
    omega
  rw [metalRemainingShrinks_eq_seq t ht xs width _ hbuf1_len]
  unfold seqFoldAll
  rw [List.foldl_cons, List.foldl_cons]

/-- Tile-size independence for the full Metal first-fold state machine. -/
theorem metalFirstFold_tile_indep {R : Type*} [CommRing R]
    (readBase : ℕ → ℕ → R) (totalRows width t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') (x0 x1 : R) (xs : List R)
    (hlo : 2 * 2 ^ xs.length ≤ totalRows) :
    metalFirstFoldFinish readBase totalRows width t x0 x1 xs =
      metalFirstFoldFinish readBase totalRows width t' x0 x1 xs := by
  rw [metalFirstFold_finish_eq_seq readBase totalRows width t ht x0 x1 xs hlo,
    metalFirstFold_finish_eq_seq readBase totalRows width t' ht' x0 x1 xs hlo]

end ZK60.Kernel.FirstFold
