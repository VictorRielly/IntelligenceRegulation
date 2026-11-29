import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import ZK60Formal.KernelLaunch

/-!
# D84 Tiled `Oracle::commit` & Fallible Launcher Equivalence (`ZK60Formal.OracleKernel`)

Formal model of Sol's staged `Oracle::commit` and `W3` row-schedule conversions
(`prepare_oracle.py`, `prepare_w3_cpu.py`, `oracle-w3-on-v1.patch`) on top of
`ZK60Formal.KernelLaunch`, covering the D84 CPU kernel contract
(`docs/zkmatrix-poc/ZK60_CPU_KERNEL_CONTRACT_20261129.md`):

1. **Fallible tile launcher (`zkp-core/src/kernel.rs::launch_try_tiles`)**:
   - Models `launch_try_tiles` as per-tile fallible execution (`seqTryMapList`)
     whose outcomes are collected in ascending tile order (`collectTileOutcomes`).
   - Proves equivalence to the sequential short-circuiting first-failure loop
     for every positive tile size (`launchTryMap_eq_seq`, `launchTryMap_tile_indep`).
   - Explicitly proves lowest-failing-index / lowest-failing-tile determinism:
     if index `k` (or tile `ti`) is the earliest failure with error `e`, the
     launcher returns `Except.error e` regardless of any later failing indices
     or tile completion order (`launchTryMap_eq_error_of_first_fail`,
     `collectTileOutcomes_eq_error_of_first_fail`, `launchTryMapIndexed_eq_seq`).
   - Proves total-success recovery (`launchTryMap_eq_ok_of_all_ok`), matching
     `launch_tiles` implemented via `launch_try_tiles` with `Infallible`.
2. **Tiled row-coefficient preparation (`Oracle::commit_with` -> `prepare_coeffs`)**:
   - Proves `launch_try_tiles` over rows equals the sequential row loop on both
     success and first-failing-row error (`oraclePrepareRowsTiled_eq_seq`,
     `oraclePrepareRowsTiled_first_error`, `oraclePrepareRowsTiled_tile_indep`).
3. **Keyed column hashing (`pcs::hash_columns_keyed`, `tile = 64`) & contiguous
   pre-drawn salting (`salts.resize_with` + `SALT_TILE = 256`)**:
   - Proves tiled keyed column hashing equals sequential column hashing for any
     positive tile size (`hashColumnsKeyedTiled_eq_seq`,
     `hashColumnsKeyedTiled_tile_indep`).
   - Models the RNG state transition `stepRng : S → Salt × S` explicitly and
     proves that pre-drawing `salts` contiguously (`drawSalts`) followed by
     `launchMap` tiled salting produces the exact same salted leaves, salts list,
     and final RNG state as the pre-D84 interleaved loop
     (`saltLeavesTiled_eq_interleavedSeq`, `saltLeavesTiled_tile_indep`).
4. **Per-row CPU forward NTT schedule (`forward_cpu_tiles`, `CpuW3RowEncoder`)**:
   - Proves that both `one_row_per_tile = true` (`CpuW3RowEncoder`, `t = 1`) and
     `one_row_per_tile = false` (`CpuWideRowEncoder`, `t = max rows 1`) equal
     sequential per-row `ntt.forward` (`forwardRowsTiled_eq_seq`,
     `forwardRows_w3_eq_default`).
5. **End-to-end `Oracle::commit` composition**:
   - Composes fallible row preparation, per-row forward transform, keyed column
     hashing, pre-drawn contiguous salting, and Merkle tree construction
     (`oracleCommitTiled_eq_seq`, `oracleCommitTiled_tile_indep`).

Models the algorithmic tiling, error selection, and RNG draw stream only (never
binaries, thread pools, or GPU hardware). All proofs use structural list lemmas
without `rfl` across distinct fold functions and depend only on standard Lean
axioms.
-/

namespace ZK60.Kernel.Oracle

open ZK60.Kernel

private lemma range_append_shift (a b : ℕ) :
    List.range a ++ (List.range b).map (fun j => a + j) = List.range (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
      ih, ← Nat.add_assoc, List.range_succ]

/-!
## 1. Fallible Tile Launcher (`zkp-core/src/kernel.rs::launch_try_tiles`)
-/

/-- Sequential short-circuiting map over a list of indices: stops at the first
index `i` where `f i = Except.error e`, or returns `Except.ok` of all mapped
outputs in index order. -/
def seqTryMapList {ε α : Type*} (f : ℕ → Except ε α) : List ℕ → Except ε (List α)
  | [] => Except.ok []
  | i :: rest =>
      match f i with
      | Except.error e => Except.error e
      | Except.ok a =>
          match seqTryMapList f rest with
          | Except.error e => Except.error e
          | Except.ok as => Except.ok (a :: as)

/-- Sequential first-failure loop over `[0, n)`. -/
def seqTryMap {ε α : Type*} (f : ℕ → Except ε α) (n : ℕ) : Except ε (List α) :=
  seqTryMapList f (List.range n)

/-- Collect tile outcomes in ascending tile order: returns the error of the
lowest-index failing tile, or `Except.ok` of all tile outputs concatenated in
tile order. Models `outcomes.into_iter().collect()` in `launch_try_tiles`. -/
def collectTileOutcomes {ε α : Type*} : List (Except ε (List α)) → Except ε (List α)
  | [] => Except.ok []
  | Except.error e :: _ => Except.error e
  | Except.ok xs :: rest =>
      match collectTileOutcomes rest with
      | Except.error e => Except.error e
      | Except.ok ys => Except.ok (xs ++ ys)

/-- Fallible tile launcher (`launch_try_tiles`): evaluates every fixed tile in
`tiles n t` via `seqTryMapList f` and collects outcomes in ascending tile order. -/
def launchTryMap {ε α : Type*} (f : ℕ → Except ε α) (n t : ℕ) : Except ε (List α) :=
  collectTileOutcomes ((tiles n t).map (seqTryMapList f))

/-- Indexed-slot form modeling Rayon's indexed collect: each tile index `ti`
maps independently to its tile outcome (regardless of worker completion order)
and is collected in ascending tile order `0, 1, ..., numTiles - 1`. -/
def launchTryMapIndexed {ε α : Type*} (f : ℕ → Except ε α) (n t : ℕ) : Except ε (List α) :=
  collectTileOutcomes
    ((List.range (tiles n t).length).map (fun ti => seqTryMapList f ((tiles n t).getD ti [])))

private lemma seqTryMapList_append {ε α : Type*} (f : ℕ → Except ε α) :
    ∀ (xs ys : List ℕ),
      seqTryMapList f (xs ++ ys) =
        match seqTryMapList f xs with
        | Except.error e => Except.error e
        | Except.ok as =>
            match seqTryMapList f ys with
            | Except.error e => Except.error e
            | Except.ok bs => Except.ok (as ++ bs) := by
  intro xs ys
  induction xs with
  | nil =>
    simp only [List.nil_append, seqTryMapList]
    cases seqTryMapList f ys <;> rfl
  | cons i rest ih =>
    simp only [List.cons_append, seqTryMapList, ih]
    cases f i with
    | error e => rfl
    | ok a =>
      cases seqTryMapList f rest with
      | error e => rfl
      | ok as =>
        cases seqTryMapList f ys <;> rfl

private lemma collectTileOutcomes_map_eq_flatten {ε α : Type*}
    (f : ℕ → Except ε α) :
    ∀ (xss : List (List ℕ)),
      collectTileOutcomes (xss.map (seqTryMapList f)) = seqTryMapList f xss.flatten := by
  intro xss
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.map_cons, List.flatten_cons, seqTryMapList_append]
    cases seqTryMapList f xs with
    | error e => rfl
    | ok as =>
      simp only [collectTileOutcomes, ih]

/-- Fallible tile launcher equals the sequential first-failure loop for every
positive tile size `t`. -/
theorem launchTryMap_eq_seq {ε α : Type*} (f : ℕ → Except ε α) (n t : ℕ) (ht : 0 < t) :
    launchTryMap f n t = seqTryMap f n := by
  unfold launchTryMap seqTryMap
  rw [collectTileOutcomes_map_eq_flatten, tiles_flatten n t ht]

/-- Fallible tile launcher is independent of the chosen tile size `t > 0`. -/
theorem launchTryMap_tile_indep {ε α : Type*} (f : ℕ → Except ε α)
    (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    launchTryMap f n t = launchTryMap f n t' := by
  rw [launchTryMap_eq_seq f n t ht, launchTryMap_eq_seq f n t' ht']

private lemma range_map_getD_eq {α : Type*} (d : α) (xs : List α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Collecting tile outcomes from their fixed tile-index slots equals the
sequential first-failure loop, regardless of worker completion order. -/
theorem launchTryMapIndexed_eq_seq {ε α : Type*} (f : ℕ → Except ε α) (n t : ℕ) (ht : 0 < t) :
    launchTryMapIndexed f n t = seqTryMap f n := by
  unfold launchTryMapIndexed
  have hcomp :
      (List.range (tiles n t).length).map (fun ti => seqTryMapList f ((tiles n t).getD ti [])) =
        ((List.range (tiles n t).length).map (fun ti => (tiles n t).getD ti [])).map
          (seqTryMapList f) := by
    rw [List.map_map]
    rfl
  rw [hcomp, range_map_getD_eq [] (tiles n t)]
  exact launchTryMap_eq_seq f n t ht

private lemma seqTryMapList_ok_of_all_ok {ε α : Type*} (f : ℕ → Except ε α) :
    ∀ (xs : List ℕ), (∀ i ∈ xs, ∃ a, f i = Except.ok a) →
      ∃ ys, seqTryMapList f xs = Except.ok ys := by
  intro xs
  induction xs with
  | nil =>
    intro _
    exact ⟨[], rfl⟩
  | cons i rest ih =>
    intro hall
    rcases hall i (List.mem_cons_self ..) with ⟨a, ha⟩
    rcases ih (fun j hj => hall j (List.mem_cons_of_mem i hj)) with ⟨ys, hys⟩
    refine ⟨a :: ys, ?_⟩
    simp [seqTryMapList, ha, hys]

private lemma seqTryMapList_eq_map_of_all_ok {ε α : Type*}
    (f : ℕ → Except ε α) (g : ℕ → α) :
    ∀ (xs : List ℕ), (∀ i ∈ xs, f i = Except.ok (g i)) →
      seqTryMapList f xs = Except.ok (xs.map g) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    rfl
  | cons i rest ih =>
    intro hall
    have hi := hall i (List.mem_cons_self ..)
    have hrest := ih (fun j hj => hall j (List.mem_cons_of_mem i hj))
    simp [seqTryMapList, hi, hrest]

/-- When every index in `[0, n)` succeeds with `g i`, `launchTryMap` returns
`Except.ok (launchMap g n t)` (and `Except.ok ((List.range n).map g)`).
Models `launch_tiles` implemented via `launch_try_tiles` with `Infallible`. -/
theorem launchTryMap_eq_ok_of_all_ok {ε α : Type*}
    (f : ℕ → Except ε α) (g : ℕ → α) (n t : ℕ) (ht : 0 < t)
    (hall : ∀ i, i < n → f i = Except.ok (g i)) :
    launchTryMap f n t = Except.ok (launchMap g n t) := by
  rw [launchTryMap_eq_seq f n t ht, launchMap_eq g n t ht]
  unfold seqTryMap
  apply seqTryMapList_eq_map_of_all_ok
  intro i hi
  rw [List.mem_range] at hi
  exact hall i hi

/-- Lowest-failing-index theorem for `seqTryMap`: if `k < n` fails with `e` and
every earlier index `j < k` succeeds, then `seqTryMap f n = Except.error e`,
independently of whether any later index `m > k` also fails. -/
theorem seqTryMap_eq_error_of_first_fail {ε α : Type*}
    (f : ℕ → Except ε α) (n k : ℕ) (e : ε)
    (hk : k < n)
    (hprev : ∀ j, j < k → ∃ a, f j = Except.ok a)
    (hfail : f k = Except.error e) :
    seqTryMap f n = Except.error e := by
  unfold seqTryMap
  have hsplit :
      List.range n =
        List.range k ++ k :: (List.range (n - (k + 1))).map (fun j => (k + 1) + j) := by
    have hn : n = (k + 1) + (n - (k + 1)) := by omega
    conv_lhs => rw [hn]
    rw [← range_append_shift (k + 1) (n - (k + 1)), List.range_succ, List.append_assoc]
    rfl
  rw [hsplit, seqTryMapList_append]
  have hok_prefix : ∀ j ∈ List.range k, ∃ a, f j = Except.ok a := by
    intro j hj
    rw [List.mem_range] at hj
    exact hprev j hj
  rcases seqTryMapList_ok_of_all_ok f (List.range k) hok_prefix with ⟨pre, hpre⟩
  rw [hpre]
  simp [seqTryMapList, hfail]

/-- Lowest-failing-index theorem for `launchTryMap`: whichever tiles fail and
for any positive tile size `t`, the launcher returns the error of the lowest
failing index `k < n`. -/
theorem launchTryMap_eq_error_of_first_fail {ε α : Type*}
    (f : ℕ → Except ε α) (n t k : ℕ) (e : ε)
    (ht : 0 < t) (hk : k < n)
    (hprev : ∀ j, j < k → ∃ a, f j = Except.ok a)
    (hfail : f k = Except.error e) :
    launchTryMap f n t = Except.error e := by
  rw [launchTryMap_eq_seq f n t ht]
  exact seqTryMap_eq_error_of_first_fail f n k e hk hprev hfail

/-- Direct lowest-failing-tile theorem for `collectTileOutcomes`: if tile `ti`
returns `Except.error e` and every earlier tile `tj < ti` succeeds, then
`collectTileOutcomes outcomes = Except.error e`, regardless of all tiles `tk > ti`. -/
theorem collectTileOutcomes_eq_error_of_first_fail {ε α : Type*} :
    ∀ (outcomes : List (Except ε (List α))) (ti : ℕ) (e : ε),
      (∀ tj, tj < ti → ∃ ys, outcomes[tj]? = some (Except.ok ys)) →
      outcomes[ti]? = some (Except.error e) →
      collectTileOutcomes outcomes = Except.error e := by
  intro outcomes
  induction outcomes with
  | nil =>
    intro ti e _ hfail
    simp at hfail
  | cons hd rest ih =>
    intro ti e hprev hfail
    cases ti with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hfail
      rw [hfail]
      rfl
    | succ ti' =>
      rcases hprev 0 (Nat.zero_lt_succ ti') with ⟨ys, hhd⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhd
      rw [hhd]
      simp only [collectTileOutcomes]
      have hprev' : ∀ tj, tj < ti' → ∃ zs, rest[tj]? = some (Except.ok zs) := by
        intro tj htj
        exact hprev (tj + 1) (Nat.succ_lt_succ htj)
      simp only [List.getElem?_cons_succ] at hfail
      rw [ih ti' e hprev' hfail]

/-!
## 2. Tiled Row-Coefficient Preparation (`Oracle::commit_with` -> `prepare_coeffs`)
-/

/-- Sequential row preparation loop over `rows` rows (`for (row, codeword)`). -/
def oraclePrepareRowsSeq {ε Row : Type*}
    (prepareRow : ℕ → Except ε Row) (rows : ℕ) : Except ε (List Row) :=
  seqTryMap prepareRow rows

/-- Tiled row preparation (`launch_try_tiles(&mut encoded, size, ...)` = 1 row per tile
when `t = 1`, generalized to any positive tile size `t`). -/
def oraclePrepareRowsTiled {ε Row : Type*}
    (prepareRow : ℕ → Except ε Row) (rows t : ℕ) : Except ε (List Row) :=
  launchTryMap prepareRow rows t

/-- Tiled row-coefficient preparation equals the sequential row loop for any `t > 0`. -/
theorem oraclePrepareRowsTiled_eq_seq {ε Row : Type*}
    (prepareRow : ℕ → Except ε Row) (rows t : ℕ) (ht : 0 < t) :
    oraclePrepareRowsTiled prepareRow rows t = oraclePrepareRowsSeq prepareRow rows :=
  launchTryMap_eq_seq prepareRow rows t ht

/-- Tile-size independence for row-coefficient preparation (e.g. `t = 1` vs any `t' > 0`). -/
theorem oraclePrepareRowsTiled_tile_indep {ε Row : Type*}
    (prepareRow : ℕ → Except ε Row) (rows t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    oraclePrepareRowsTiled prepareRow rows t = oraclePrepareRowsTiled prepareRow rows t' :=
  launchTryMap_tile_indep prepareRow rows t t' ht ht'

/-- If row `r < rows` is the lowest failing row with error `e`, tiled row
preparation returns `Except.error e` regardless of later failing rows. -/
theorem oraclePrepareRowsTiled_first_error {ε Row : Type*}
    (prepareRow : ℕ → Except ε Row) (rows t r : ℕ) (e : ε)
    (ht : 0 < t) (hr : r < rows)
    (hprev : ∀ j, j < r → ∃ row, prepareRow j = Except.ok row)
    (hfail : prepareRow r = Except.error e) :
    oraclePrepareRowsTiled prepareRow rows t = Except.error e :=
  launchTryMap_eq_error_of_first_fail prepareRow rows t r e ht hr hprev hfail

/-!
## 3. Keyed Column Hashing (`tile = 64`) & Pre-Drawn Contiguous Salting (`SALT_TILE = 256`)
-/

/-- Sequential keyed column hashing over `[0, size)`. -/
def hashColumnsKeyedSeq {Digest : Type*} (hashCol : ℕ → Digest) (size : ℕ) : List Digest :=
  (List.range size).map hashCol

/-- Tiled keyed column hashing (`pcs::hash_columns_keyed` via `launch_tiles`, `tile = 64`). -/
def hashColumnsKeyedTiled {Digest : Type*}
    (hashCol : ℕ → Digest) (size t : ℕ) : List Digest :=
  launchMap hashCol size t

/-- Tiled keyed column hashing equals sequential column hashing for every `t > 0`. -/
theorem hashColumnsKeyedTiled_eq_seq {Digest : Type*}
    (hashCol : ℕ → Digest) (size t : ℕ) (ht : 0 < t) :
    hashColumnsKeyedTiled hashCol size t = hashColumnsKeyedSeq hashCol size :=
  launchMap_eq hashCol size t ht

/-- Tile-size independence for keyed column hashing. -/
theorem hashColumnsKeyedTiled_tile_indep {Digest : Type*}
    (hashCol : ℕ → Digest) (size t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    hashColumnsKeyedTiled hashCol size t = hashColumnsKeyedTiled hashCol size t' :=
  launchMap_tile_indep hashCol size t t' ht ht'

/-- Draw `k` salts contiguously from RNG state `s` via `stepRng : S → Salt × S`.
Models `salts.resize_with(size, || coins.salt())`. -/
def drawSalts {S Salt : Type*} (stepRng : S → Salt × S) : S → ℕ → List Salt × S
  | s, 0 => ([], s)
  | s, k + 1 =>
      let p := stepRng s
      let rest := drawSalts stepRng p.2 k
      (p.1 :: rest.1, rest.2)

theorem drawSalts_length {S Salt : Type*} (stepRng : S → Salt × S) :
    ∀ (k : ℕ) (s : S), (drawSalts stepRng s k).1.length = k := by
  intro k
  induction k with
  | zero =>
    intro s
    rfl
  | succ k ih =>
    intro s
    dsimp only [drawSalts]
    simp [ih]

/-- Pre-D84 interleaved salting loop: draws one salt per leaf in column order,
salts the leaf in place, and records the salt. Returns `(saltedLeaves, salts, finalRng)`. -/
def saltLeavesInterleavedSeq {Digest Salt S : Type*}
    (stepRng : S → Salt × S) (saltLeaf : Digest → Salt → Digest) :
    List Digest → S → List Digest × List Salt × S
  | [], s => ([], [], s)
  | d :: ds, s =>
      let p := stepRng s
      let rest := saltLeavesInterleavedSeq stepRng saltLeaf ds p.2
      (saltLeaf d p.1 :: rest.1, p.1 :: rest.2.1, rest.2.2)

private lemma saltLeavesInterleavedSeq_eq {Digest Salt S : Type*}
    (stepRng : S → Salt × S) (saltLeaf : Digest → Salt → Digest) :
    ∀ (leaves : List Digest) (s : S),
      saltLeavesInterleavedSeq stepRng saltLeaf leaves s =
        (List.zipWith saltLeaf leaves (drawSalts stepRng s leaves.length).1,
          (drawSalts stepRng s leaves.length).1,
          (drawSalts stepRng s leaves.length).2) := by
  intro leaves
  induction leaves with
  | nil =>
    intro s
    rfl
  | cons d ds ih =>
    intro s
    simp only [saltLeavesInterleavedSeq, List.length_cons, drawSalts, ih, List.zipWith]

/-- D84 pre-drawn contiguous salting + `launch_tiles` (`SALT_TILE = 256`):
first draws all `leaves.length` salts contiguously from `s`, then runs pure
tiled salting via `launchMap` reading the fixed pre-drawn `salts` sequence. -/
def saltLeavesTiled {Digest Salt S : Type*} (d0 : Digest) (s0 : Salt)
    (stepRng : S → Salt × S) (saltLeaf : Digest → Salt → Digest)
    (leaves : List Digest) (s : S) (t : ℕ) : List Digest × List Salt × S :=
  (launchMap
      (fun col =>
        saltLeaf (leaves.getD col d0) ((drawSalts stepRng s leaves.length).1.getD col s0))
      leaves.length t,
    (drawSalts stepRng s leaves.length).1,
    (drawSalts stepRng s leaves.length).2)

private lemma range_map_getD_zipWith {α β γ : Type*}
    (a0 : α) (b0 : β) (f : α → β → γ) (xs : List α) (ys : List β)
    (hlen : ys.length = xs.length) :
    (List.range xs.length).map (fun i => f (xs.getD i a0) (ys.getD i b0)) =
      List.zipWith f xs ys := by
  apply List.ext_getElem
  · simp [List.length_zipWith, hlen]
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    have hi_y : i < ys.length := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi_y, Option.getD_some]

/-- Pre-drawing salts contiguously (`salts.resize_with`) followed by pure tiled
salting (`launch_tiles(&mut leaves, SALT_TILE, ...)`) produces the exact same
salted leaves, salts list, and final RNG state as the pre-D84 interleaved loop. -/
theorem saltLeavesTiled_eq_interleavedSeq {Digest Salt S : Type*}
    (d0 : Digest) (s0 : Salt)
    (stepRng : S → Salt × S) (saltLeaf : Digest → Salt → Digest)
    (leaves : List Digest) (s : S) (t : ℕ) (ht : 0 < t) :
    saltLeavesTiled d0 s0 stepRng saltLeaf leaves s t =
      saltLeavesInterleavedSeq stepRng saltLeaf leaves s := by
  unfold saltLeavesTiled
  rw [launchMap_eq _ leaves.length t ht,
    range_map_getD_zipWith d0 s0 saltLeaf leaves _ (drawSalts_length stepRng leaves.length s),
    ← saltLeavesInterleavedSeq_eq]

/-- Tile-size independence for tiled leaf salting (`SALT_TILE`). -/
theorem saltLeavesTiled_tile_indep {Digest Salt S : Type*}
    (d0 : Digest) (s0 : Salt)
    (stepRng : S → Salt × S) (saltLeaf : Digest → Salt → Digest)
    (leaves : List Digest) (s : S) (t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    saltLeavesTiled d0 s0 stepRng saltLeaf leaves s t =
      saltLeavesTiled d0 s0 stepRng saltLeaf leaves s t' := by
  rw [saltLeavesTiled_eq_interleavedSeq d0 s0 stepRng saltLeaf leaves s t ht,
    saltLeavesTiled_eq_interleavedSeq d0 s0 stepRng saltLeaf leaves s t' ht']

/-!
## 4. Per-Row Forward NTT Schedule (`forward_cpu_tiles`, `CpuW3RowEncoder`)
-/

/-- Sequential per-row forward NTT over a list of coefficient rows. -/
def forwardRowsSeq {Row : Type*} (forwardRow : Row → Row) (rows : List Row) : List Row :=
  rows.map forwardRow

/-- Tiled per-row forward NTT (`forward_cpu_tiles` via `launch_tiles`):
`rowsPerTile = 1` models `CpuW3RowEncoder` (`one_row_per_tile = true`), and
`rowsPerTile = max rows.length 1` models `CpuWideRowEncoder` (`one_row_per_tile = false`). -/
def forwardRowsTiled {Row : Type*} (r0 : Row)
    (forwardRow : Row → Row) (rows : List Row) (rowsPerTile : ℕ) : List Row :=
  launchMap (fun r => forwardRow (rows.getD r r0)) rows.length rowsPerTile

/-- Tiled per-row forward NTT equals sequential per-row forward NTT for any `rowsPerTile > 0`. -/
theorem forwardRowsTiled_eq_seq {Row : Type*} (r0 : Row)
    (forwardRow : Row → Row) (rows : List Row) (rowsPerTile : ℕ) (ht : 0 < rowsPerTile) :
    forwardRowsTiled r0 forwardRow rows rowsPerTile = forwardRowsSeq forwardRow rows := by
  unfold forwardRowsTiled forwardRowsSeq
  rw [launchMap_eq _ rows.length rowsPerTile ht]
  have hcomp :
      (List.range rows.length).map (fun r => forwardRow (rows.getD r r0)) =
        ((List.range rows.length).map (fun r => rows.getD r r0)).map forwardRow := by
    rw [List.map_map]
    rfl
  rw [hcomp, range_map_getD_eq r0 rows]

/-- `CpuW3RowEncoder` (1 row per tile) produces the exact same codewords as
`CpuWideRowEncoder` (single tile covering all rows). -/
theorem forwardRows_w3_eq_default {Row : Type*} (r0 : Row)
    (forwardRow : Row → Row) (rows : List Row) :
    forwardRowsTiled r0 forwardRow rows 1 =
      forwardRowsTiled r0 forwardRow rows (max rows.length 1) := by
  rw [forwardRowsTiled_eq_seq r0 forwardRow rows 1 (by omega),
    forwardRowsTiled_eq_seq r0 forwardRow rows (max rows.length 1) (by omega)]

/-!
## 5. End-to-End `Oracle::commit` Pipeline Equivalence
-/

/-- Sequential `Oracle::commit` pipeline: fallible row prep -> per-row forward
NTT -> keyed column hashing -> interleaved salt draw & leaf salting -> Merkle root. -/
def oracleCommitSeq {ε Row Digest Salt Root S : Type*}
    (prepareRow : ℕ → Except ε Row)
    (forwardRow : Row → Row)
    (hashColOf : List Row → ℕ → Digest)
    (stepRng : S → Salt × S)
    (saltLeaf : Digest → Salt → Digest)
    (merkleRoot : List Digest → Root)
    (rows size : ℕ) (s : S) : Except ε (Root × List Salt × S) :=
  match oraclePrepareRowsSeq prepareRow rows with
  | Except.error e => Except.error e
  | Except.ok prepared =>
      let encoded := forwardRowsSeq forwardRow prepared
      let leaves := hashColumnsKeyedSeq (hashColOf encoded) size
      let res := saltLeavesInterleavedSeq stepRng saltLeaf leaves s
      Except.ok (merkleRoot res.1, res.2.1, res.2.2)

/-- Tiled `Oracle::commit` pipeline: `launch_try_tiles` row prep (`tRow`) ->
`forward_cpu_tiles` (`tNtt`) -> `launch_tiles` keyed column hash (`tHash`) ->
contiguous `drawSalts` + `launch_tiles` leaf salting (`tSalt`) -> Merkle root. -/
def oracleCommitTiled {ε Row Digest Salt Root S : Type*}
    (r0 : Row) (d0 : Digest) (s0 : Salt)
    (prepareRow : ℕ → Except ε Row)
    (forwardRow : Row → Row)
    (hashColOf : List Row → ℕ → Digest)
    (stepRng : S → Salt × S)
    (saltLeaf : Digest → Salt → Digest)
    (merkleRoot : List Digest → Root)
    (rows size tRow tNtt tHash tSalt : ℕ) (s : S) : Except ε (Root × List Salt × S) :=
  match oraclePrepareRowsTiled prepareRow rows tRow with
  | Except.error e => Except.error e
  | Except.ok prepared =>
      let encoded := forwardRowsTiled r0 forwardRow prepared tNtt
      let leaves := hashColumnsKeyedTiled (hashColOf encoded) size tHash
      let res := saltLeavesTiled d0 s0 stepRng saltLeaf leaves s tSalt
      Except.ok (merkleRoot res.1, res.2.1, res.2.2)

/-- End-to-end equivalence: the tiled `Oracle::commit` pipeline produces the
exact same result (first-failing-row error on failure; identical Merkle root,
salts vector, and final RNG state on success) as the sequential pipeline for
all positive tile sizes `tRow, tNtt, tHash, tSalt`. -/
theorem oracleCommitTiled_eq_seq {ε Row Digest Salt Root S : Type*}
    (r0 : Row) (d0 : Digest) (s0 : Salt)
    (prepareRow : ℕ → Except ε Row)
    (forwardRow : Row → Row)
    (hashColOf : List Row → ℕ → Digest)
    (stepRng : S → Salt × S)
    (saltLeaf : Digest → Salt → Digest)
    (merkleRoot : List Digest → Root)
    (rows size tRow tNtt tHash tSalt : ℕ) (s : S)
    (hRow : 0 < tRow) (hNtt : 0 < tNtt) (hHash : 0 < tHash) (hSalt : 0 < tSalt) :
    oracleCommitTiled r0 d0 s0 prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size tRow tNtt tHash tSalt s =
      oracleCommitSeq prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size s := by
  unfold oracleCommitTiled oracleCommitSeq
  rw [oraclePrepareRowsTiled_eq_seq prepareRow rows tRow hRow]
  cases oraclePrepareRowsSeq prepareRow rows with
  | error e => rfl
  | ok prepared =>
    dsimp only
    rw [forwardRowsTiled_eq_seq r0 forwardRow prepared tNtt hNtt,
      hashColumnsKeyedTiled_eq_seq _ size tHash hHash,
      saltLeavesTiled_eq_interleavedSeq d0 s0 stepRng saltLeaf _ s tSalt hSalt]

/-- Tile-size independence for the full tiled `Oracle::commit` pipeline. -/
theorem oracleCommitTiled_tile_indep {ε Row Digest Salt Root S : Type*}
    (r0 : Row) (d0 : Digest) (s0 : Salt)
    (prepareRow : ℕ → Except ε Row)
    (forwardRow : Row → Row)
    (hashColOf : List Row → ℕ → Digest)
    (stepRng : S → Salt × S)
    (saltLeaf : Digest → Salt → Digest)
    (merkleRoot : List Digest → Root)
    (rows size tRow tNtt tHash tSalt tRow' tNtt' tHash' tSalt' : ℕ) (s : S)
    (hR : 0 < tRow) (hN : 0 < tNtt) (hH : 0 < tHash) (hS : 0 < tSalt)
    (hR' : 0 < tRow') (hN' : 0 < tNtt') (hH' : 0 < tHash') (hS' : 0 < tSalt') :
    oracleCommitTiled r0 d0 s0 prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size tRow tNtt tHash tSalt s =
      oracleCommitTiled r0 d0 s0 prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size tRow' tNtt' tHash' tSalt' s := by
  rw [oracleCommitTiled_eq_seq r0 d0 s0 prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size tRow tNtt tHash tSalt s hR hN hH hS,
      oracleCommitTiled_eq_seq r0 d0 s0 prepareRow forwardRow hashColOf stepRng saltLeaf merkleRoot
        rows size tRow' tNtt' tHash' tSalt' s hR' hN' hH' hS']

end ZK60.Kernel.Oracle
