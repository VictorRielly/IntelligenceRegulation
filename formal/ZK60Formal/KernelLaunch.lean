import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.List.Basic

/-!
# D84 Tiled Kernel Launcher Equivalence (`ZK60Formal.KernelLaunch`)

Formal model of the D84 CPU kernel launcher contract
(`docs/zkmatrix-poc/ZK60_CPU_KERNEL_CONTRACT_20261129.md`).

Models the algorithmic tiling and ordered combine only (never binaries,
thread pools, or GPU hardware):
- `tiles n t`: fixed partition of `[0, n)` into contiguous tiles of length at
  most `t` (the last tile may be short), independent of any worker count.
- `launchMap`: runs a pure per-index body over every tile and concatenates
  outputs in tile order.
- `launchReduce`: computes one partial sum per tile (`AddCommMonoid`) and
  combines partials in tile order.
- `launchReduceFold`: general associative ordered-combine reduction with a
  two-sided identity (no commutativity assumed; models reproducible ordered
  reductions for hashing/serialization).
- `batchRoundTiled`: per-kernel specialization for `Batch::round`'s
  3-monomial sum over claim terms.

All proofs use structural list lemmas without `rfl` across distinct fold
functions and depend only on standard Lean axioms.
-/

namespace ZK60.Kernel

/-- The fixed tiling of the index range `[0, n)` into tiles of `t` consecutive
indices; the last tile may be short. Depends on `n` and `t` only, never on a
number of workers (D84 contract rule 3). -/
def tiles (n t : ℕ) : List (List ℕ) :=
  (List.range ((n + t - 1) / t)).map (fun i =>
    ((List.range t).map (fun j => i * t + j)).filter (· < n))

/-- The launcher, map form: each tile's outputs, placed in tile order. -/
def launchMap {α : Type*} (f : ℕ → α) (n t : ℕ) : List α :=
  ((tiles n t).map (fun tl => tl.map f)).flatten

/-- The launcher, reduce form: one partial per tile, combined in tile order
(D84 contract rule 4). -/
def launchReduce {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n t : ℕ) : β :=
  ((tiles n t).map (fun tl => (tl.map f).sum)).sum

/-- General associative ordered-combine launcher (no commutativity required):
each tile folds its mapped items left-to-right from `zero`, and tile partials
are combined in tile order. -/
def launchReduceFold {β : Type*} (combine : β → β → β) (zero : β)
    (f : ℕ → β) (n t : ℕ) : β :=
  ((tiles n t).map (fun tl => (tl.map f).foldl combine zero)).foldl combine zero

private lemma range_append_map_add (a b : ℕ) :
    List.range a ++ (List.range b).map (fun j => a + j) = List.range (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
      ih, ← Nat.add_assoc, List.range_succ]

private lemma range_mul_eq_flatten (m t : ℕ) :
    ((List.range m).map (fun i => (List.range t).map (fun j => i * t + j))).flatten =
      List.range (m * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, ih, range_append_map_add, Nat.succ_mul]

private lemma filter_flatten_map {α : Type*} (p : α → Bool) (xss : List (List α)) :
    (xss.map (List.filter p)).flatten = xss.flatten.filter p := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, ih]

private lemma range_filter_lt (n N : ℕ) (h : n ≤ N) :
    (List.range N).filter (· < n) = List.range n := by
  induction N with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : N < n
    · have hEq : n = N + 1 := by omega
      subst hEq
      have h1 : (List.range N).filter (· < N + 1) = List.range N := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [List.mem_range] at hx
        simp only [decide_eq_true_eq]
        omega
      rw [h1]
      simp [List.range_succ]
    · have hle : n ≤ N := by omega
      rw [ih hle]
      simp [hlt]

private lemma le_ceil_mul (n t : ℕ) (ht : 0 < t) :
    n ≤ ((n + t - 1) / t) * t := by
  have hmod : (n + t - 1) % t < t := Nat.mod_lt (n + t - 1) ht
  have hdiv : t * ((n + t - 1) / t) + (n + t - 1) % t = n + t - 1 :=
    Nat.div_add_mod (n + t - 1) t
  rw [Nat.mul_comm] at hdiv
  omega

/-- Every tile produced by `tiles n t` has length at most `t`. -/
theorem tiles_length_le (n t : ℕ) :
    ∀ tl ∈ tiles n t, tl.length ≤ t := by
  intro tl htl
  unfold tiles at htl
  rw [List.mem_map] at htl
  rcases htl with ⟨i, _, rfl⟩
  calc
    (((List.range t).map (fun j => i * t + j)).filter (· < n)).length
        ≤ ((List.range t).map (fun j => i * t + j)).length := List.length_filter_le _ _
    _ = t := by simp

/-- The tiles cover `[0, n)` exactly once, in order. -/
theorem tiles_flatten (n t : ℕ) (ht : 0 < t) :
    (tiles n t).flatten = List.range n := by
  unfold tiles
  have hcomp :
      (List.range ((n + t - 1) / t)).map (fun i =>
        ((List.range t).map (fun j => i * t + j)).filter (· < n)) =
      ((List.range ((n + t - 1) / t)).map (fun i =>
        (List.range t).map (fun j => i * t + j))).map (List.filter (· < n)) := by
    rw [List.map_map]
    rfl
  rw [hcomp, filter_flatten_map, range_mul_eq_flatten]
  exact range_filter_lt n (((n + t - 1) / t) * t) (le_ceil_mul n t ht)

/-- Map form equals the sequential map over `[0, n)`. -/
theorem launchMap_eq {α : Type*} (f : ℕ → α) (n t : ℕ) (ht : 0 < t) :
    launchMap f n t = (List.range n).map f := by
  unfold launchMap
  rw [← List.map_flatten, tiles_flatten n t ht]

/-- Map form is independent of the tile size. -/
theorem launchMap_tile_indep {α : Type*} (f : ℕ → α) (n t t' : ℕ)
    (ht : 0 < t) (ht' : 0 < t') :
    launchMap f n t = launchMap f n t' := by
  rw [launchMap_eq f n t ht, launchMap_eq f n t' ht']

/-- Reduce form equals the sequential sum over `[0, n)`. -/
theorem launchReduce_eq {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n t : ℕ) (ht : 0 < t) :
    launchReduce f n t = ((List.range n).map f).sum := by
  unfold launchReduce
  have hsum :
      ((tiles n t).map (fun tl => (tl.map f).sum)).sum =
        (((tiles n t).map (fun tl => tl.map f)).flatten).sum := by
    rw [List.sum_flatten, List.map_map]
    rfl
  rw [hsum, ← List.map_flatten, tiles_flatten n t ht]

/-- Independence of the tile size: any two tilings give the same reduced sum
(the 1/3/N determinism test's statement). -/
theorem launchReduce_tile_indep {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    launchReduce f n t = launchReduce f n t' := by
  rw [launchReduce_eq f n t ht, launchReduce_eq f n t' ht']

private lemma foldl_shift {β : Type*} (op : β → β → β) (e : β)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_left : ∀ a, op e a = a)
    (h_right : ∀ a, op a e = a) :
    ∀ (xs : List β) (acc : β), xs.foldl op acc = op acc (xs.foldl op e) := by
  intro xs
  induction xs with
  | nil =>
    intro acc
    simp [h_right]
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (op acc x), ih (op e x), h_left x, h_assoc]

private lemma foldl_flatten {β : Type*} (op : β → β → β) (e : β)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_left : ∀ a, op e a = a)
    (h_right : ∀ a, op a e = a) :
    ∀ (xss : List (List β)) (acc : β),
      (xss.map (fun xs => xs.foldl op e)).foldl op acc = xss.flatten.foldl op acc := by
  intro xss
  induction xss with
  | nil =>
    intro acc
    simp
  | cons xs rest ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.foldl_append]
    rw [ih (op acc (xs.foldl op e)), foldl_shift op e h_assoc h_left h_right xs acc]

/-- Ordered tile-fold reduction equals the sequential left fold for any
associative combine operation with two-sided identity `zero` (no commutativity
required). -/
theorem launchReduceFold_eq {β : Type*} (combine : β → β → β) (zero : β)
    (h_assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (h_left : ∀ a, combine zero a = a)
    (h_right : ∀ a, combine a zero = a)
    (f : ℕ → β) (n t : ℕ) (ht : 0 < t) :
    launchReduceFold combine zero f n t = ((List.range n).map f).foldl combine zero := by
  unfold launchReduceFold
  have hcomp :
      (tiles n t).map (fun tl => (tl.map f).foldl combine zero) =
        ((tiles n t).map (fun tl => tl.map f)).map (fun xs => xs.foldl combine zero) := by
    rw [List.map_map]
    rfl
  rw [hcomp, foldl_flatten combine zero h_assoc h_left h_right, ← List.map_flatten, tiles_flatten n t ht]

/-- Tile-size independence for general associative ordered-combine reductions. -/
theorem launchReduceFold_tile_indep {β : Type*} (combine : β → β → β) (zero : β)
    (h_assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (h_left : ∀ a, combine zero a = a)
    (h_right : ∀ a, combine a zero = a)
    (f : ℕ → β) (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    launchReduceFold combine zero f n t = launchReduceFold combine zero f n t' := by
  rw [launchReduceFold_eq combine zero h_assoc h_left h_right f n t ht,
    launchReduceFold_eq combine zero h_assoc h_left h_right f n t' ht']

/-!
## Per-Kernel Specialization: `Batch::round` Monomial Sum

Models `wide/row_fold.rs` `Batch::round` as a tiled reduction over `n` claim
terms, where each term `i` contributes a 3-monomial vector `Fin 3 → β`
(`[constant, linear, quadratic]` over any `AddCommMonoid β`, e.g. `Fp2`).
-/

/-- Sequential `Batch::round` monomial sum over `n` claim terms. -/
def batchRoundSeq {β : Type*} [AddCommMonoid β]
    (termContribution : ℕ → (Fin 3 → β)) (n : ℕ) : Fin 3 → β :=
  ((List.range n).map termContribution).sum

/-- Tiled `Batch::round` monomial sum over tiles of size `t`. -/
def batchRoundTiled {β : Type*} [AddCommMonoid β]
    (termContribution : ℕ → (Fin 3 → β)) (n t : ℕ) : Fin 3 → β :=
  launchReduce termContribution n t

/-- Tiled `Batch::round` equals the sequential sum over all claim terms. -/
theorem batchRound_tiled_eq_seq {β : Type*} [AddCommMonoid β]
    (termContribution : ℕ → (Fin 3 → β)) (n t : ℕ) (ht : 0 < t) :
    batchRoundTiled termContribution n t = batchRoundSeq termContribution n :=
  launchReduce_eq termContribution n t ht

/-- Tiled `Batch::round` is independent of the chosen tile size. -/
theorem batchRound_tile_indep {β : Type*} [AddCommMonoid β]
    (termContribution : ℕ → (Fin 3 → β)) (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    batchRoundTiled termContribution n t = batchRoundTiled termContribution n t' :=
  launchReduce_tile_indep termContribution n t t' ht ht'

#print axioms tiles_flatten
#print axioms launchMap_eq
#print axioms launchReduce_eq
#print axioms launchReduce_tile_indep
#print axioms launchReduceFold_eq
#print axioms batchRound_tiled_eq_seq

end ZK60.Kernel
