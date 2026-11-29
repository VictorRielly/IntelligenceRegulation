import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.List.Basic
import ZK60Formal.KernelLaunch

/-!
# D84 Tiled BAT `batch_next` Kernel Equivalence (`ZK60Formal.BatKernel`)

Per-kernel formalization of `wide/row_fold/native/bat.rs` and
`wide/row_fold/native/bat_kernel.rs` on top of `ZK60Formal.KernelLaunch`,
covering the D84 CPU kernel contract
(`docs/zkmatrix-poc/ZK60_CPU_KERNEL_CONTRACT_20261129.md`):

1. **Generator message (`bat_kernel::generator_message`)**:
   - Two-lane ordered duplicate-position sparse accumulation + per-lane
     forward transform (`generatorLanesTiled_eq_seq`).
   - Tiled coset writeback starting each tile at `coset ^ (tile * t)` and
     stepping by `* coset` (`generatorCosetTiled_eq_seq`,
     `generatorCosetTiled_tile_indep`).
2. **Subtree-pruning dyadic tensor recursion (`bat_kernel::add_eq_slice`)**:
   - Proves the exact index-splitting recursion (`split = min (mid - skip) len`,
     left branch on `skip`, right branch on `skip + split - mid`) equals direct
     MSB-first `eqWeight` evaluation on `[skip, skip + len)`
     (`eqSliceContrib_eq_map`).
3. **Term accumulation (`bat_kernel::add_terms`) — both contract patterns**:
   - **Disjoint output tiles** (the implemented `bat_kernel::add_terms` body):
     tiling the output domain `[0, width)` into disjoint slices of length `t`
     and intersecting every term with each tile equals sequential term-by-term
     updates (`addTermsDisjointTiles_eq_seq`,
     `addTermsDisjointTiles_tile_indep`).
   - **Bounded tile-local partials combined in order** (the contract rule 4
     reduction form via `launchReduce` and associative non-commutative
     `launchReduceFold`): equals both sequential `add_terms` and disjoint
     output tiles (`addTermsOrderedPartials_eq_seq`,
     `addTermsOrderedPartialsFold_eq_seq`,
     `addTermsDisjointTiles_eq_orderedPartials`).
4. **End-to-end `batch_next` message-range equivalence**:
   - Composes tiled generator message and tiled term accumulation
     (`batchNextMessage_tiled_eq_seq`, `batchNextMessage_tile_indep`).

Models the algorithmic tiling and exact ring arithmetic only (never binaries,
thread pools, or GPU hardware). All proofs use structural list lemmas without
`rfl` across distinct fold functions.
-/

namespace ZK60.Kernel.Bat

open ZK60.Kernel

/-! ## Tile Slice Helper -/

private lemma range_filter_lt_add (n a k : ℕ) :
    ((List.range k).map (fun j => a + j)).filter (· < n) =
      (List.range (min k (n - a))).map (fun j => a + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append, ih]
    by_cases hlt : a + k < n
    · have hmin : min (k + 1) (n - a) = k + 1 := by omega
      have hmink : min k (n - a) = k := by omega
      rw [hmin, hmink, List.range_succ, List.map_append, List.map_singleton]
      simp [hlt]
    · have hmin : min (k + 1) (n - a) = min k (n - a) := by omega
      rw [hmin]
      simp [hlt]

private lemma range_filter_lt_eq (n t i : ℕ) :
    ((List.range t).map (fun j => i * t + j)).filter (· < n) =
      (List.range (min t (n - i * t))).map (fun j => i * t + j) :=
  range_filter_lt_add n (i * t) t

private lemma range_split_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

/-!
## 1. Generator Message (`bat_kernel::generator_message`)

Models the two-lane ordered sparse accumulation + per-lane forward transform
and the tiled coset power writeback `re[start + i] * h, im[start + i] * h`
with tile-local power recurrence `h = coset ^ start`, `h' = h * coset`.
-/

/-- Pure ordered sparse accumulation for one lane (`0` = real, `1` = imag)
over `pairs : List (ℕ × (R × R))`, preserving exact duplicate-position order. -/
def laneAccum {R : Type*} [AddCommMonoid R]
    (pairs : List (ℕ × (R × R))) (lane : ℕ) : ℕ → R :=
  pairs.foldl
    (fun acc p => fun idx =>
      if idx = p.1 then acc idx + (if lane = 0 then p.2.1 else p.2.2) else acc idx)
    (fun _ => 0)

/-- Sequential two-lane accumulation followed by per-lane transform `forward`. -/
def generatorLanesSeq {R : Type*} [AddCommMonoid R]
    (pairs : List (ℕ × (R × R))) (forward : (ℕ → R) → (ℕ → R)) : List (ℕ → R) :=
  [forward (laneAccum pairs 0), forward (laneAccum pairs 1)]

/-- Tiled two-lane launcher (`launch_tiles(scratch, domain, ...)` = 2 tiles of 1 lane). -/
def generatorLanesTiled {R : Type*} [AddCommMonoid R]
    (pairs : List (ℕ × (R × R))) (forward : (ℕ → R) → (ℕ → R)) : List (ℕ → R) :=
  launchMap (fun lane => forward (laneAccum pairs lane)) 2 1

/-- Two-lane tiled accumulation and transform equals the sequential two-lane loop. -/
theorem generatorLanesTiled_eq_seq {R : Type*} [AddCommMonoid R]
    (pairs : List (ℕ × (R × R))) (forward : (ℕ → R) → (ℕ → R)) :
    generatorLanesTiled pairs forward = generatorLanesSeq pairs forward := by
  unfold generatorLanesTiled generatorLanesSeq
  rw [launchMap_eq _ 2 1 (by omega)]
  rfl

/-- Stepping coset writeback starting at index `idx` with running power `h` for
`len` consecutive words. Models the inner loop of `bat_kernel::generator_message`. -/
def cosetStepFrom {R : Type*} [Monoid R] (re im : ℕ → R) (coset : R) :
    ℕ → R → ℕ → List (R × R)
  | _, _, 0 => []
  | idx, h, k + 1 =>
      (re idx * h, im idx * h) :: cosetStepFrom re im coset (idx + 1) (h * coset) k

private lemma cosetStepFrom_eq_map {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) :
    ∀ (len start : ℕ),
      cosetStepFrom re im coset start (coset ^ start) len =
        ((List.range len).map (fun j => start + j)).map
          (fun k => (re k * coset ^ k, im k * coset ^ k)) := by
  intro len
  induction len with
  | zero =>
    intro start
    rfl
  | succ len ih =>
    intro start
    rw [cosetStepFrom, ← pow_succ, ih (start + 1)]
    have hrange :
        (List.range (len + 1)).map (fun j => start + j) =
          start :: (List.range len).map (fun j => (start + 1) + j) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      omega
    rw [hrange, List.map_cons]

/-- Frozen sequential coset writeback starting from `h = 1` over `[0, n)`. -/
def generatorCosetSeq {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) (n : ℕ) : List (R × R) :=
  cosetStepFrom re im coset 0 1 n

/-- Tiled coset writeback (`bat_kernel::generator_message`): each tile `i`
starts at `start = i * t` with `h = coset ^ start` and writes `min t (n - start)` words. -/
def generatorCosetTiled {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) (n t : ℕ) : List (R × R) :=
  ((List.range ((n + t - 1) / t)).map (fun i =>
    cosetStepFrom re im coset (i * t) (coset ^ (i * t)) (min t (n - i * t)))).flatten

/-- Tiled coset writeback equals `Kernel.launchMap` of the closed-form coset formula. -/
theorem generatorCosetTiled_eq_launchMap {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) (n t : ℕ) :
    generatorCosetTiled re im coset n t =
      launchMap (fun k => (re k * coset ^ k, im k * coset ^ k)) n t := by
  unfold generatorCosetTiled launchMap tiles
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [cosetStepFrom_eq_map, range_filter_lt_eq]

/-- Tiled coset writeback equals the frozen sequential coset writeback. -/
theorem generatorCosetTiled_eq_seq {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) (n t : ℕ) (ht : 0 < t) :
    generatorCosetTiled re im coset n t = generatorCosetSeq re im coset n := by
  rw [generatorCosetTiled_eq_launchMap, launchMap_eq _ n t ht]
  unfold generatorCosetSeq
  have h1 : (1 : R) = coset ^ 0 := (pow_zero coset).symm
  rw [h1, cosetStepFrom_eq_map]
  have h0 : (List.range n).map (fun j => 0 + j) = List.range n := by
    simp
  rw [h0]

/-- Tiled coset writeback is independent of tile size `t > 0`. -/
theorem generatorCosetTiled_tile_indep {R : Type*} [Monoid R]
    (re im : ℕ → R) (coset : R) (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    generatorCosetTiled re im coset n t = generatorCosetTiled re im coset n t' := by
  rw [generatorCosetTiled_eq_seq re im coset n t ht,
    generatorCosetTiled_eq_seq re im coset n t' ht']

/-!
## 2. Subtree-Pruning Dyadic Tensor Recursion (`bat_kernel::add_eq_slice`)

Models MSB-first `wide_claim::eq` and proves that Sol's `add_eq_slice`
subtree-pruning recursion computes the exact tensor slice on `[skip, skip + len)`.
-/

/-- Exact MSB-first multilinear equality weight `wide_claim::eq(point, idx)`. -/
def eqWeight {R : Type*} [Ring R] : List R → ℕ → R
  | [], _ => 1
  | x :: rest, idx =>
      let bit := (idx / 2 ^ rest.length) % 2
      (if bit = 0 then 1 - x else x) * eqWeight rest (idx % 2 ^ rest.length)

private lemma eqWeight_left {R : Type*} [Ring R]
    (x : R) (rest : List R) (idx : ℕ) (h : idx < 2 ^ rest.length) :
    eqWeight (x :: rest) idx = (1 - x) * eqWeight rest idx := by
  rw [eqWeight]
  have hdiv : idx / 2 ^ rest.length = 0 := Nat.div_eq_of_lt h
  have hmod : idx % 2 ^ rest.length = idx := Nat.mod_eq_of_lt h
  simp [hdiv, hmod]

private lemma eqWeight_right {R : Type*} [Ring R]
    (x : R) (rest : List R) (idx : ℕ)
    (hlo : 2 ^ rest.length ≤ idx) (hhi : idx < 2 * 2 ^ rest.length) :
    eqWeight (x :: rest) idx = x * eqWeight rest (idx - 2 ^ rest.length) := by
  rw [eqWeight]
  have hpos : 0 < 2 ^ rest.length := Nat.two_pow_pos rest.length
  have hdiv : idx / 2 ^ rest.length = 1 := by
    have h1 : idx = (idx - 2 ^ rest.length) + 1 * 2 ^ rest.length := by omega
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : idx % 2 ^ rest.length = idx - 2 ^ rest.length := by
    have hdm := Nat.div_add_mod idx (2 ^ rest.length)
    rw [hdiv, Nat.mul_one] at hdm
    omega
  simp [hdiv, hmod]

/-- Exact functional model of `bat_kernel::add_eq_slice`: computes the additive
contribution vector of length `len` for slice `[skip, skip + len)` of a
`2 ^ point.length`-element MSB-first dyadic tensor scaled by `scale`. -/
def eqSliceContrib {R : Type*} [Ring R] :
    List R → ℕ → ℕ → R → List R
  | [], _, len, scale => List.replicate len scale
  | x :: rest, skip, len, scale =>
      let mid := 2 ^ rest.length
      let split := min (mid - skip) len
      let left := if split = 0 then [] else eqSliceContrib rest skip split (scale * (1 - x))
      let right := if split = len then [] else
        eqSliceContrib rest (skip + split - mid) (len - split) (scale * x)
      left ++ right

/-- Sol's `add_eq_slice` subtree-pruning recursion equals direct `eqWeight`
evaluation at every coordinate `skip + k` in `[skip, skip + len)`. -/
theorem eqSliceContrib_eq_map {R : Type*} [Ring R]
    (point : List R) :
    ∀ (skip len : ℕ) (scale : R),
      skip + len ≤ 2 ^ point.length →
      eqSliceContrib point skip len scale =
        (List.range len).map (fun k => scale * eqWeight point (skip + k)) := by
  induction point with
  | nil =>
    intro skip len scale hbound
    simp only [List.length_nil, pow_zero] at hbound
    unfold eqSliceContrib eqWeight
    cases len with
    | zero => simp
    | succ len =>
      have hlen : len = 0 := by omega
      subst hlen
      simp [mul_one]
  | cons x rest ih =>
    intro skip len scale hbound
    simp only [List.length_cons, pow_succ, Nat.mul_comm _ 2] at hbound
    dsimp only [eqSliceContrib]
    set mid := 2 ^ rest.length
    set split := min (mid - skip) len
    have hsplit_le : split ≤ len := Nat.min_le_right _ _
    have hlen_eq : len = split + (len - split) := by omega
    have hleft :
        (if split = 0 then [] else eqSliceContrib rest skip split (scale * (1 - x))) =
          (List.range split).map (fun k => scale * eqWeight (x :: rest) (skip + k)) := by
      by_cases hs0 : split = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte]
        have hlt_mid : skip + split ≤ mid := by omega
        rw [ih skip split (scale * (1 - x)) hlt_mid]
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        rw [eqWeight_left x rest (skip + k) (by omega), mul_assoc]
    have hright :
        (if split = len then [] else
            eqSliceContrib rest (skip + split - mid) (len - split) (scale * x)) =
          (List.range (len - split)).map
            (fun k => scale * eqWeight (x :: rest) (skip + (split + k))) := by
      by_cases hsl : split = len
      · simp [hsl]
      · simp only [hsl, ↓reduceIte]
        have hge_mid : mid ≤ skip + split := by omega
        have hrbound : (skip + split - mid) + (len - split) ≤ mid := by omega
        rw [ih (skip + split - mid) (len - split) (scale * x) hrbound]
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        have hlo : mid ≤ skip + (split + k) := by omega
        have hhi : skip + (split + k) < 2 * mid := by omega
        have hidx : skip + (split + k) - mid = (skip + split - mid) + k := by omega
        rw [eqWeight_right x rest (skip + (split + k)) hlo hhi, hidx, mul_assoc]
    rw [hleft, hright]
    conv_rhs => rw [hlen_eq, range_split_add, List.map_append, List.map_map]
    rfl

theorem eqSliceContrib_length {R : Type*} [Ring R]
    (point : List R) (skip len : ℕ) (scale : R)
    (hbound : skip + len ≤ 2 ^ point.length) :
    (eqSliceContrib point skip len scale).length = len := by
  rw [eqSliceContrib_eq_map point skip len scale hbound, List.length_map, List.length_range]

/-- Updating slice `dst` in-place via `add_eq_slice` adds `scale * eqWeight point (skip + k)`
at each coordinate `k < dst.length`. -/
def addEqSlice {R : Type*} [Ring R]
    (dst : List R) (skip : ℕ) (point : List R) (scale : R) : List R :=
  List.zipWith (· + ·) dst (eqSliceContrib point skip dst.length scale)

theorem addEqSlice_eq {R : Type*} [Ring R]
    (dst : List R) (skip : ℕ) (point : List R) (scale : R)
    (hbound : skip + dst.length ≤ 2 ^ point.length) :
    addEqSlice dst skip point scale =
      (List.range dst.length).map
        (fun k => dst.getD k 0 + scale * eqWeight point (skip + k)) := by
  unfold addEqSlice
  rw [eqSliceContrib_eq_map point skip dst.length scale hbound]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]

/-!
## 3. Term Accumulation (`bat_kernel::add_terms`)

Proves equivalence to the frozen sequential term-by-term update for BOTH D84
contract patterns:
- **Form A (disjoint output tiles)**: the implemented `bat_kernel::add_terms`
  loop tiling `&mut weights[..width]` into fixed disjoint `TILE_WORDS` slices.
- **Form B (bounded tile-local partials combined in order)**: tiling `terms`
  into bounded tiles and combining tile-local partials in ascending tile order
  via `Kernel.launchReduce` and `Kernel.launchReduceFold`.
-/

/-- Formal model of `bat_kernel::Term`. -/
structure BatTerm (R : Type*) where
  column : ℕ
  len : ℕ
  point : Option (List R)
  amount : R

/-- Shape invariant enforced by `Layout::split` / `Batch::new`. -/
def BatTerm.valid {R : Type*} (width : ℕ) (tm : BatTerm R) : Prop :=
  tm.column + tm.len ≤ width ∧
    match tm.point with
    | some p => tm.len = 2 ^ p.length
    | none => True

/-- Exact additive contribution of term `tm` at weight coordinate `idx`. -/
def BatTerm.evalAt {R : Type*} [Ring R] (tm : BatTerm R) (idx : ℕ) : R :=
  if tm.column ≤ idx ∧ idx < tm.column + tm.len then
    match tm.point with
    | some p => tm.amount * eqWeight p (idx - tm.column)
    | none => tm.amount
  else 0

/-- Sequential application of one BAT term to the full weight function. -/
def applyTermSeq {R : Type*} [Ring R] (tm : BatTerm R) (w : ℕ → R) : ℕ → R :=
  fun idx => w idx + tm.evalAt idx

/-- Frozen sequential `batch_next` term loop (`bat.rs`, pre-D84). -/
def addTermsSeq {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width : ℕ) : List R :=
  (List.range width).map (terms.foldl (fun w tm => applyTermSeq tm w) init)

private lemma foldl_applyTermSeq_eq {R : Type*} [Ring R]
    (terms : List (BatTerm R)) :
    ∀ (init : ℕ → R) (idx : ℕ),
      terms.foldl (fun w tm => applyTermSeq tm w) init idx =
        init idx + (terms.map (fun tm => tm.evalAt idx)).sum := by
  induction terms with
  | nil =>
    intro init idx
    simp
  | cons tm rest ih =>
    intro init idx
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (applyTermSeq tm init) idx]
    unfold applyTermSeq
    rw [add_assoc]

/-! ### Form A: Disjoint Output Tiles (`bat_kernel::add_terms`) -/

/-- Apply one term strictly inside output tile `[start, start + dst.length)`
using `eqSliceContrib` on the intersection `[max start tm.column, min (start + dst.length) (tm.column + tm.len))`.
Models lines 584–598 of `wide/row_fold/native/bat_kernel.rs`. -/
def applyTermToTile {R : Type*} [Ring R]
    (start : ℕ) (dst : List R) (tm : BatTerm R) : List R :=
  let lo := max start tm.column
  let hi := min (start + dst.length) (tm.column + tm.len)
  if lo < hi then
    let pre := dst.take (lo - start)
    let mid := (dst.drop (lo - start)).take (hi - lo)
    let suf := dst.drop (hi - start)
    let delta := match tm.point with
      | some p => eqSliceContrib p (lo - tm.column) (hi - lo) tm.amount
      | none => List.replicate (hi - lo) tm.amount
    pre ++ List.zipWith (· + ·) mid delta ++ suf
  else
    dst

private lemma applyTermToTile_length {R : Type*} [Ring R]
    (width start : ℕ) (dst : List R) (tm : BatTerm R) (hvalid : tm.valid width) :
    (applyTermToTile start dst tm).length = dst.length := by
  unfold applyTermToTile
  set lo := max start tm.column
  set hi := min (start + dst.length) (tm.column + tm.len)
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte, List.length_append, List.length_take, List.length_drop,
      List.length_zipWith]
    have hdelta_len :
        (match tm.point with
          | some p => eqSliceContrib p (lo - tm.column) (hi - lo) tm.amount
          | none => List.replicate (hi - lo) tm.amount).length = hi - lo := by
      cases hp : tm.point with
      | none => simp
      | some p =>
        have hlen_p : tm.len = 2 ^ p.length := by
          have hv := hvalid.2
          rw [hp] at hv
          exact hv
        apply eqSliceContrib_length
        omega
    rw [hdelta_len]
    omega
  · simp [hlt]

private lemma applyTermToTile_getElem? {R : Type*} [Ring R]
    (width start : ℕ) (dst : List R) (tm : BatTerm R) (hvalid : tm.valid width)
    (k : ℕ) (hk : k < dst.length) :
    (applyTermToTile start dst tm)[k]? = some (dst[k] + tm.evalAt (start + k)) := by
  dsimp only [applyTermToTile]
  set lo := max start tm.column
  set hi := min (start + dst.length) (tm.column + tm.len)
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    set pre := dst.take (lo - start)
    set mid := (dst.drop (lo - start)).take (hi - lo)
    set suf := dst.drop (hi - start)
    set delta := match tm.point with
      | some p => eqSliceContrib p (lo - tm.column) (hi - lo) tm.amount
      | none => List.replicate (hi - lo) tm.amount
    have hpre_len : pre.length = lo - start := by
      simp only [pre, List.length_take]
      omega
    have hmid_len : mid.length = hi - lo := by
      simp only [mid, List.length_take, List.length_drop]
      omega
    have hdelta_len : delta.length = hi - lo := by
      dsimp only [delta]
      cases hp : tm.point with
      | none => simp
      | some p =>
        have hlen_p : tm.len = 2 ^ p.length := by
          have hv := hvalid.2
          rw [hp] at hv
          exact hv
        apply eqSliceContrib_length
        omega
    have hzip_len : (List.zipWith (· + ·) mid delta).length = hi - lo := by
      rw [List.length_zipWith, hmid_len, hdelta_len, Nat.min_self]
    have hpm_len : (pre ++ List.zipWith (· + ·) mid delta).length = hi - start := by
      rw [List.length_append, hpre_len, hzip_len]
      omega
    have hall_len : (pre ++ List.zipWith (· + ·) mid delta ++ suf).length = dst.length := by
      rw [List.length_append, hpm_len]
      simp only [suf, List.length_drop]
      omega
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    by_cases hk1 : k < lo - start
    · have hk_pm : k < (pre ++ List.zipWith (· + ·) mid delta).length := by omega
      rw [List.getElem_append_left hk_pm, List.getElem_append_left (by omega)]
      simp only [pre, List.getElem_take]
      have hout : ¬ (tm.column ≤ start + k ∧ start + k < tm.column + tm.len) := by omega
      simp [BatTerm.evalAt, hout]
    · by_cases hk2 : k < hi - start
      · have hk_pm : k < (pre ++ List.zipWith (· + ·) mid delta).length := by omega
        rw [List.getElem_append_left hk_pm, List.getElem_append_right (by omega)]
        simp only [hpre_len, List.getElem_zipWith]
        have hmid_val : mid[k - (lo - start)]'(by omega) = dst[k] := by
          simp only [mid, List.getElem_take, List.getElem_drop]
          congr 1
          omega
        have hdelta_eq : delta = (List.range (hi - lo)).map (fun j => tm.evalAt (lo + j)) := by
          dsimp only [delta]
          cases hp : tm.point with
          | none =>
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.length_replicate] at hj1
              simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
              have hjin : tm.column ≤ lo + j ∧ lo + j < tm.column + tm.len := by omega
              simp [BatTerm.evalAt, hjin, hp]
          | some p =>
            dsimp only
            have hlen_p : tm.len = 2 ^ p.length := by
              have hv := hvalid.2
              rw [hp] at hv
              exact hv
            rw [eqSliceContrib_eq_map p (lo - tm.column) (hi - lo) tm.amount (by omega)]
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            have hjin : tm.column ≤ lo + j ∧ lo + j < tm.column + tm.len := by omega
            have hsub : (lo - tm.column) + j = lo + j - tm.column := by omega
            simp [BatTerm.evalAt, hjin, hp, hsub]
        rw [hmid_val]
        congr 1
        simp only [hdelta_eq, List.getElem_map, List.getElem_range]
        congr 1
        omega
      · rw [List.getElem_append_right (by omega)]
        simp only [hpm_len, suf, List.getElem_drop]
        have hidx : (hi - start) + (k - (hi - start)) = k := by omega
        simp only [hidx]
        have hout : ¬ (tm.column ≤ start + k ∧ start + k < tm.column + tm.len) := by omega
        simp [BatTerm.evalAt, hout]
  · simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem hk]
    have hout : ¬ (tm.column ≤ start + k ∧ start + k < tm.column + tm.len) := by omega
    simp [BatTerm.evalAt, hout]

private lemma applyTermToTile_getElem {R : Type*} [Ring R]
    (width start : ℕ) (dst : List R) (tm : BatTerm R) (hvalid : tm.valid width)
    (k : ℕ) (hk : k < dst.length) :
    (applyTermToTile start dst tm)[k]'(by rw [applyTermToTile_length width start dst tm hvalid]; exact hk) =
      dst[k] + tm.evalAt (start + k) := by
  have h := applyTermToTile_getElem? width start dst tm hvalid k hk
  rw [List.getElem?_eq_getElem (by rw [applyTermToTile_length width start dst tm hvalid]; exact hk)] at h
  exact Option.some.inj h

private lemma foldl_applyTermToTile_eq {R : Type*} [Ring R]
    (width start : ℕ) (terms : List (BatTerm R))
    (hvalid : ∀ tm ∈ terms, tm.valid width) :
    ∀ (dst : List R),
      terms.foldl (applyTermToTile start) dst =
        (List.range dst.length).map (fun k =>
          dst.getD k 0 + (terms.map (fun tm => tm.evalAt (start + k))).sum) := by
  induction terms with
  | nil =>
    intro dst
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk : k < dst.length := by simpa using hk1
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, List.getElem_map,
        List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some]
  | cons tm rest ih =>
    intro dst
    have htm : tm.valid width := hvalid tm (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.valid width := fun x hx => hvalid x (List.mem_cons_of_mem tm hx)
    simp only [List.foldl_cons]
    rw [ih hrest (applyTermToTile start dst tm)]
    apply List.ext_getElem
    · simp [applyTermToTile_length width start dst tm htm]
    · intro k hk1 hk2
      have hk : k < dst.length := by
        simp only [List.length_map, List.length_range] at hk2
        exact hk2
      have hk' : k < (applyTermToTile start dst tm).length := by
        rw [applyTermToTile_length width start dst tm htm]
        exact hk
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk, Option.getD_some,
        List.map_cons, List.sum_cons]
      rw [applyTermToTile_getElem width start dst tm htm k hk, add_assoc]

/-- Disjoint output-tile `bat_kernel::add_terms`: partitions `[0, width)` into
disjoint tiles of size `t`, applies all intersecting terms strictly within each
tile via `applyTermToTile`, and concatenates tiles in tile order. -/
def addTermsDisjointTiles {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ) : List R :=
  ((List.range ((width + t - 1) / t)).map (fun i =>
    let start := i * t
    let tileLen := min t (width - start)
    let tileInit := (List.range tileLen).map (fun k => init (start + k))
    terms.foldl (applyTermToTile start) tileInit)).flatten

/-- Disjoint output-tile `add_terms` equals `Kernel.launchMap` of the per-index
final weight formula. -/
theorem addTermsDisjointTiles_eq_launchMap {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ)
    (hvalid : ∀ tm ∈ terms, tm.valid width) :
    addTermsDisjointTiles init terms width t =
      launchMap (fun idx => init idx + (terms.map (fun tm => tm.evalAt idx)).sum) width t := by
  unfold addTermsDisjointTiles launchMap tiles
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [foldl_applyTermToTile_eq width (i * t) terms hvalid, range_filter_lt_eq, List.map_map]
  simp only [List.length_map, List.length_range]
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
      List.getD_eq_getElem?_getD]
    have hget : (((List.range (min t (width - i * t))).map (fun j => init (i * t + j)))[k]?) =
        some (init (i * t + k)) := by
      rw [List.getElem?_eq_getElem (by simp; exact hk1), List.getElem_map, List.getElem_range]
    rw [hget, Option.getD_some]

/-- Disjoint output-tile `bat_kernel::add_terms` equals the frozen sequential
term-by-term update loop for every positive tile size `t`. -/
theorem addTermsDisjointTiles_eq_seq {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ)
    (ht : 0 < t) (hvalid : ∀ tm ∈ terms, tm.valid width) :
    addTermsDisjointTiles init terms width t = addTermsSeq init terms width := by
  rw [addTermsDisjointTiles_eq_launchMap init terms width t hvalid,
    launchMap_eq _ width t ht]
  unfold addTermsSeq
  apply List.map_congr_left
  intro idx _
  rw [foldl_applyTermSeq_eq]

/-- Disjoint output-tile `bat_kernel::add_terms` is independent of output tile size `t > 0`. -/
theorem addTermsDisjointTiles_tile_indep {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') (hvalid : ∀ tm ∈ terms, tm.valid width) :
    addTermsDisjointTiles init terms width t = addTermsDisjointTiles init terms width t' := by
  rw [addTermsDisjointTiles_eq_seq init terms width t ht hvalid,
    addTermsDisjointTiles_eq_seq init terms width t' ht' hvalid]

/-! ### Form B: Bounded Tile-Local Partials Combined in Order (Contract Rule 4) -/

/-- Additive contribution function of the `i`-th term in `terms` (zero if out of range). -/
def termFnAt {R : Type*} [Ring R] (terms : List (BatTerm R)) (i : ℕ) : ℕ → R :=
  match terms[i]? with
  | some tm => fun idx => tm.evalAt idx
  | none => fun _ => 0

private lemma range_map_termFnAt_sum {R : Type*} [Ring R]
    (terms : List (BatTerm R)) (idx : ℕ) :
    (((List.range terms.length).map (fun i => termFnAt terms i idx)).sum) =
      (terms.map (fun tm => tm.evalAt idx)).sum := by
  have hmap :
      (List.range terms.length).map (fun i => termFnAt terms i idx) =
        terms.map (fun tm => tm.evalAt idx) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, termFnAt,
        List.getElem?_eq_getElem hi1]
  rw [hmap]

private lemma sum_fn_apply {R : Type*} [AddCommMonoid R]
    (fs : List (ℕ → R)) (idx : ℕ) :
    fs.sum idx = (fs.map (fun f => f idx)).sum := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]

/-- Term-tiled `add_terms` using bounded tile-local partials combined in tile
order via `Kernel.launchReduce` (`AddCommMonoid (ℕ → R)`). -/
def addTermsOrderedPartials {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ) : List R :=
  let totalDelta : ℕ → R := launchReduce (termFnAt terms) terms.length t
  (List.range width).map (fun idx => init idx + totalDelta idx)

/-- Bounded tile-local partials combined in tile order via `Kernel.launchReduce`
equal the frozen sequential `add_terms` loop. -/
theorem addTermsOrderedPartials_eq_seq {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ) (ht : 0 < t) :
    addTermsOrderedPartials init terms width t = addTermsSeq init terms width := by
  dsimp only [addTermsOrderedPartials, addTermsSeq]
  rw [launchReduce_eq (termFnAt terms) terms.length t ht]
  apply List.map_congr_left
  intro idx _
  rw [sum_fn_apply, List.map_map, foldl_applyTermSeq_eq]
  simp only [Function.comp_def]
  exact congrArg (init idx + ·) (range_map_termFnAt_sum terms idx)

/-- Tile-size independence for bounded tile-local partials (`Kernel.launchReduce`). -/
theorem addTermsOrderedPartials_tile_indep {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') :
    addTermsOrderedPartials init terms width t = addTermsOrderedPartials init terms width t' := by
  rw [addTermsOrderedPartials_eq_seq init terms width t ht,
    addTermsOrderedPartials_eq_seq init terms width t' ht']

/-- Ordered-combine term-tiled `add_terms` via `Kernel.launchReduceFold`
(explicit associative left-to-right tile combine without invoking commutativity). -/
def addTermsOrderedPartialsFold {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ) : List R :=
  let combine : (ℕ → R) → (ℕ → R) → (ℕ → R) := fun f g idx => f idx + g idx
  let totalDelta : ℕ → R :=
    launchReduceFold combine (fun _ => 0) (termFnAt terms) terms.length t
  (List.range width).map (fun idx => init idx + totalDelta idx)

private lemma foldl_add_fn_eq_sum {R : Type*} [Ring R]
    (fs : List (ℕ → R)) :
    ∀ (acc : ℕ → R) (idx : ℕ),
      fs.foldl (fun f g j => f j + g j) acc idx =
        acc idx + (fs.map (fun f => f idx)).sum := by
  induction fs with
  | nil =>
    intro acc idx
    simp
  | cons f rest ih =>
    intro acc idx
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun j => acc j + f j) idx, add_assoc]

/-- Non-commutative ordered-combine tile partials (`Kernel.launchReduceFold`)
equal the frozen sequential `add_terms` loop. -/
theorem addTermsOrderedPartialsFold_eq_seq {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t : ℕ) (ht : 0 < t) :
    addTermsOrderedPartialsFold init terms width t = addTermsSeq init terms width := by
  dsimp only [addTermsOrderedPartialsFold, addTermsSeq]
  have hassoc : ∀ (a b c : ℕ → R),
      (fun idx => (a idx + b idx) + c idx) = (fun idx => a idx + (b idx + c idx)) := by
    intro a b c; funext idx; exact add_assoc _ _ _
  have hleft : ∀ (a : ℕ → R), (fun idx => (0 : R) + a idx) = a := by
    intro a; funext idx; exact zero_add _
  have hright : ∀ (a : ℕ → R), (fun idx => a idx + (0 : R)) = a := by
    intro a; funext idx; exact add_zero _
  rw [launchReduceFold_eq (fun f g idx => f idx + g idx) (fun _ => 0)
    hassoc hleft hright (termFnAt terms) terms.length t ht]
  apply List.map_congr_left
  intro idx _
  rw [foldl_add_fn_eq_sum, zero_add, List.map_map, foldl_applyTermSeq_eq]
  simp only [Function.comp_def]
  exact congrArg (init idx + ·) (range_map_termFnAt_sum terms idx)

/-- Tile-size independence for `Kernel.launchReduceFold` ordered partials. -/
theorem addTermsOrderedPartialsFold_tile_indep {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') :
    addTermsOrderedPartialsFold init terms width t =
      addTermsOrderedPartialsFold init terms width t' := by
  rw [addTermsOrderedPartialsFold_eq_seq init terms width t ht,
    addTermsOrderedPartialsFold_eq_seq init terms width t' ht']

/-- Equivalence between both D84 contract patterns for `bat_kernel::add_terms`:
disjoint output tiles (`tOut`) produce the exact same weight vector as bounded
tile-local partials combined in order (`tTerm`). -/
theorem addTermsDisjointTiles_eq_orderedPartials {R : Type*} [Ring R]
    (init : ℕ → R) (terms : List (BatTerm R)) (width tOut tTerm : ℕ)
    (hOut : 0 < tOut) (hTerm : 0 < tTerm) (hvalid : ∀ tm ∈ terms, tm.valid width) :
    addTermsDisjointTiles init terms width tOut =
      addTermsOrderedPartials init terms width tTerm := by
  rw [addTermsDisjointTiles_eq_seq init terms width tOut hOut hvalid,
    addTermsOrderedPartials_eq_seq init terms width tTerm hTerm]

/-!
## 4. End-to-End `batch_next` Message-Range Equivalence

Composes the generator message (two-lane accumulation + forward transform +
coset writeback) with the BAT term updates on `weights[..width]`.
-/

/-- Embed a `(c0, c1)` pair list (modeling `Fp2` over base ring `F`) into an
indexed function over extension ring `E` via `pairToExt`. -/
def listToFn {E : Type*} [Zero E] (xs : List E) : ℕ → E :=
  fun idx => xs.getD idx 0

/-- Sequential `batch_next` message-range weights: sequential generator coset
writeback followed by sequential `add_terms`. -/
def batchNextMessageSeq {F E : Type*} [Monoid F] [Ring E]
    (pairToExt : F × F → E) (re im : ℕ → F) (coset : F)
    (terms : List (BatTerm E)) (width : ℕ) : List E :=
  let genInit := listToFn ((generatorCosetSeq re im coset width).map pairToExt)
  addTermsSeq genInit terms width

/-- Tiled `batch_next` message-range weights (`bat_kernel.rs`): tiled generator
coset writeback (tile size `tCoset`) followed by disjoint output-tile `add_terms`
(tile size `tOut`). -/
def batchNextMessageTiled {F E : Type*} [Monoid F] [Ring E]
    (pairToExt : F × F → E) (re im : ℕ → F) (coset : F)
    (terms : List (BatTerm E)) (width tCoset tOut : ℕ) : List E :=
  let genInit := listToFn ((generatorCosetTiled re im coset width tCoset).map pairToExt)
  addTermsDisjointTiles genInit terms width tOut

/-- End-to-end equivalence: tiled `batch_next` message-range computation equals
the frozen sequential `batch_next` message-range computation. -/
theorem batchNextMessage_tiled_eq_seq {F E : Type*} [Monoid F] [Ring E]
    (pairToExt : F × F → E) (re im : ℕ → F) (coset : F)
    (terms : List (BatTerm E)) (width tCoset tOut : ℕ)
    (hCoset : 0 < tCoset) (hOut : 0 < tOut)
    (hvalid : ∀ tm ∈ terms, tm.valid width) :
    batchNextMessageTiled pairToExt re im coset terms width tCoset tOut =
      batchNextMessageSeq pairToExt re im coset terms width := by
  unfold batchNextMessageTiled batchNextMessageSeq
  rw [generatorCosetTiled_eq_seq re im coset width tCoset hCoset]
  exact addTermsDisjointTiles_eq_seq _ terms width tOut hOut hvalid

/-- Tile-size independence for end-to-end `batch_next` message-range weights. -/
theorem batchNextMessage_tile_indep {F E : Type*} [Monoid F] [Ring E]
    (pairToExt : F × F → E) (re im : ℕ → F) (coset : F)
    (terms : List (BatTerm E)) (width tCoset tOut tCoset' tOut' : ℕ)
    (hC : 0 < tCoset) (hO : 0 < tOut) (hC' : 0 < tCoset') (hO' : 0 < tOut')
    (hvalid : ∀ tm ∈ terms, tm.valid width) :
    batchNextMessageTiled pairToExt re im coset terms width tCoset tOut =
      batchNextMessageTiled pairToExt re im coset terms width tCoset' tOut' := by
  rw [batchNextMessage_tiled_eq_seq pairToExt re im coset terms width tCoset tOut hC hO hvalid,
    batchNextMessage_tiled_eq_seq pairToExt re im coset terms width tCoset' tOut' hC' hO' hvalid]

end ZK60.Kernel.Bat
