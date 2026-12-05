/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L34: **the later readers'
extractors as tables of the extracted columns**, and the column links outside the Merkle extraction failure events.

`LaterCovJ.ljCoverJ` leaves six side events (`¬ hF2`, `¬ hUu2`, `¬ hF3`, `¬ hUu3`, `¬ hD`, `¬ hM`) at J's cut readers
`LaterFamJ.cutRdD` / `oRd`, whose extractors `xVr`, `xur`, `xVn`, `xun`, `xDn`, `xMn` were parameters. Here they are
FIXED, and each link is shown to hold outside one role's Merkle extraction failure event.

* `pairRow`, **`latTab`** (a later rung's table from a column family: row `b` at position `j` is the pair at row
  `rowIdx b` of the column, zero past the real rows), `latU` (U's pair after the real rows);
* `foldl_gen_toK`, `genTarget_toK`, `zip_range_sum2`, **`genTarget_folded`**, **`genTarget_folded_tab`**: the code's
  `genTarget` (`tower.rs:196-207`) at the row weights `eq(point, i)` is the model's `binLaterRung` folded value of
  `latTab` and U value `latU` (twin of `srcCol_folded_tab` for the later columns' `Fp2` pairs);
* `colXL`, `wXL` (the column extracted under a role's tag at a cut and a root), **`xLat`**, **`xLatU`**, **`xPair0`**:
  THE EXTRACTORS (`xVr := xLat .. s2.role s2.codeLog s2.rowVars s2.rows`, `xur := xLatU .. s2.role ..`, the same at
  `s3` for `xVn`, `xun`, `xDn := xPair0 .. sB.role sB.codeLog`, `xMn := xPair0 .. .baseMask sB.codeLog`);
* **`XEv`** (one role's extraction failure event at `absOf := LaterFamJ.absAny`, the `firstW2_extract_fail` shape at
  any role) and **`xEv_bound`** (`≤ collBound T Dig + (2T² + 2T)/|Dig|`, `first_one_extract_fail`);
* `cutRdD_root`, **`wXL_of_auth`** (outside `XEv`, an authenticated column is the extracted one, at the cut reader on
  any log extending the prover's run log), `mapM_getD`, **`laterCols_getD`**, **`laterCols_link`** (outside `XEv` at
  the source role and root, every position of an accepted `laterCols` reads, through `xLat` / `xLatU`, the opened
  column's folded and U values: the `hF` / `hUu` links at the extracted table);
* **`base_link`**: outside the data role's and the mask role's events, BASE's opened `d` and `m` at every position are
  `xPair0` of the extracted data and mask columns (the `hD` / `hM` links).

Premises: the Merkle query membership `hq` (the verifier's computation asks every path query of the columns it
authenticates) and the lane bounds `8·lanes ≤ L` are named; nothing carries a conclusion. No new bound beyond
`xEv_bound` (an instance of `first_one_extract_fail`).

Witness (`nonVacuity`): `pairRow` reads a real row (`lx_row`), and the folded value of the one-row column `[1, 0]` at
the empty point is `1` (`lx_gen`); failure fixture `lx_gen_fail`: `genTarget` refuses a column with no pair past the
real rows (the `rows < |pairs|` guard is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.B6bFirstTable
import ZK60Formal.B6bFirstW2

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterXCol

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. A later column read in `K` -/

section Tab

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **Row `r` of a later column**: its `r`-th `Fp2` pair read in `K` below `rows`, zero beyond (the cube's zero rows). -/
noncomputable def pairRow (rows : ℕ) (words : List Fp) (r : ℕ) : K :=
  if r < rows then ((pairsOf words).getD r Fp2.zero).toK U else 0

/-- **A later rung's table from a column family**: row `b` at position `j` is row `rowIdx b` of `w j`. -/
noncomputable def latTab {ι : Type} (k rows : ℕ) (w : ι → List Fp) : (Fin k → Bool) → ι → K :=
  fun b j => pairRow U rows (w j) (rowIdx k b)

/-- **U's row from a column family**: the pair after the real rows. -/
noncomputable def latU {ι : Type} (rows : ℕ) (w : ι → List Fp) : ι → K :=
  fun j => ((pairsOf (w j)).getD rows Fp2.zero).toK U

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- The later column fold, read in `K`. -/
theorem foldl_gen_toK : ∀ (l : List (Fp2 × Fp2)) (a : Fp2), a.Canon →
    (l.foldl (fun s (wr : Fp2 × Fp2) => s.add (wr.2.mul wr.1)) a).toK U
      = a.toK U + (l.map fun p => p.1.toK U * p.2.toK U).sum
  | [], a, _ => by simp
  | p :: l, a, ha => by
    rw [List.foldl_cons, foldl_gen_toK l _ (canon_add _ _), Fp2.toK_add U _ _ ha (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU]
    simp only [List.map_cons, List.sum_cons]
    ring

include hU in
/-- **One later column, read in `K`**: the folded value is `Σ_i rowW_i·pair_i` over the real rows, and U's value is
the pair after them. -/
theorem genTarget_toK (rowW : List Fp2) (rows : ℕ) (c : Col) (fu : Fp2 × Fp2)
    (h : genTarget rowW rows c = some fu) :
    rows < (pairsOf c.words).length ∧
      fu.1.toK U = ((List.zip rowW ((pairsOf c.words).take rows)).map fun p => p.1.toK U * p.2.toK U).sum ∧
      fu.2 = (pairsOf c.words).getD rows Fp2.zero := by
  unfold genTarget at h
  dsimp only at h
  split_ifs at h with hl
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨hl, ?_, rfl⟩
  have := foldl_gen_toK U hU (List.zip rowW ((pairsOf c.words).take rows)) Fp2.zero canon_zero
  rw [toK_zero, zero_add] at this
  rw [← this]

/-- A sum over a zip with `range n` (pairs), as a range sum. -/
theorem zip_range_sum2 (g : ℕ → Fp2) (n : ℕ) (l : List Fp2) (hl : l.length = n) (F : Fp2 × Fp2 → K) :
    ((List.zip ((List.range n).map g) l).map F).sum = ∑ i ∈ range n, F (g i, l.getD i Fp2.zero) := by
  have h : (List.zip ((List.range n).map g) l).map F = List.ofFn (fun i : Fin n => F (g i, l.getD i Fp2.zero)) := by
    refine List.ext_getElem (by simp [hl]) (fun i h1 h2 => ?_)
    have hi : i < n := by simpa using h2
    simp [List.getD_eq_getElem?_getD, hl]
  rw [h, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => F (g i, l.getD i Fp2.zero))]

include hU in
/-- **The code's folded value of one later column is the model's sum over the cube**: when `genTarget` succeeds with
`rows ≤ 2^k` rows and the row weights `eq(point, i)`, `k = point.length`, its folded value is
`Σ_b L ρ b · pairRow (rowIdx b)` at `ρ n = point[n]`. -/
theorem genTarget_folded (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ point.length)
    (c : Col) (fu : Fp2 × Fp2) (h : genTarget ((List.range rows).map (eqW point)) rows c = some fu) :
    fu.1.toK U = ∑ b : Fin point.length → Bool,
      (∏ j : Fin point.length, bitW ((point.getD j Fp2.zero).toK U) (b j))
        * pairRow U rows c.words (rowIdx point.length b) := by
  obtain ⟨hlen, hfs, -⟩ := genTarget_toK U hU _ rows c fu h
  rw [hfs, zip_range_sum2 (eqW point) rows ((pairsOf c.words).take rows) (by rw [List.length_take]; omega)
    (fun p => p.1.toK U * p.2.toK U)]
  refine Eq.trans ?_ (sum_cwB point.length (fun n => (point.getD n Fp2.zero).toK U) (pairRow U rows c.words))
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_subset_range.mpr hrows) (fun i _ hni => ?_))
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < rows := Finset.mem_range.mp hi
    rw [eqW_toK_cwB U hU point hp i]
    simp [pairRow, hi', List.getD_eq_getElem?_getD]
  · have hni' : ¬ i < rows := fun h' => hni (Finset.mem_range.mpr h')
    simp [pairRow, hni']

include hU in
/-- **The code's later column read is the model's folded source and U row** (`binLaterRung`'s `folded`): at the
position `j` of a column family `w` whose column is `c`, a successful `genTarget` gives the folded value
`folded ρ (latTab w) j` and the U value `latU w j`, at `ρ n = point[n]`, `k = point.length`. -/
theorem genTarget_folded_tab {ι μ ν : Type} [Fintype ι] [Fintype μ] (k : ℕ) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin k → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K) (point : List Fp2)
    (hk : point.length = k) (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ k) (w : ι → List Fp)
    (j : ι) (c : Col) (hw : w j = c.words) (fu : Fp2 × Fp2)
    (h : genTarget ((List.range rows).map (eqW point)) rows c = some fu) :
    fu.1.toK U = (binLaterRung enc e k W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (latTab U k rows w) j
      ∧ fu.2.toK U = latU U rows w j := by
  subst hk
  obtain ⟨-, -, hu⟩ := genTarget_toK U hU _ rows c fu h
  refine ⟨?_, by rw [hu, latU, hw]⟩
  rw [genTarget_folded U hU point hp rows hrows c fu h]
  simp only [LaterRung.folded, binLaterRung, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latTab, hw]

end Tab

/-! ## 2. The extractors, the extraction event, and the links -/

section Ext

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **The column extracted under role `ro`'s tag** from the cut log `cut` at the root `r`, depth `depth`. -/
noncomputable def colXL (ro : Role) (depth : ℕ) (cut : List (QB L × Dig)) (r : Dig) (j : ℕ) : Option (ColV L) :=
  (merkleEncV (tags ro) L h64).extractCol cut depth j r

/-- The extracted column's words (none extracted: no words). -/
noncomputable def wXL (ro : Role) (depth : ℕ) (cut : List (QB L × Dig)) (r : Dig) (j : ℕ) : List Fp :=
  match colXL tags L h64 ro depth cut r j with
  | some c => c.1
  | none => []

/-- **THE LATER TABLE EXTRACTOR** (`xVr`, `xVn`): at a cut and a root, the table of the extracted columns, row `b` at
position `j` the extracted column's pair at row `rowIdx b`. -/
noncomputable def xLat (ro : Role) (depth k rows : ℕ) (cut : List (QB L × Dig)) (r : Dig) :
    (Fin k → Bool) → Fin (2 ^ depth) → K :=
  latTab U k rows (fun j : Fin (2 ^ depth) => wXL tags L h64 ro depth cut r j)

/-- **THE U-ROW EXTRACTOR** (`xur`, `xun`): the extracted column's pair after the real rows. -/
noncomputable def xLatU (ro : Role) (depth rows : ℕ) (cut : List (QB L × Dig)) (r : Dig) : Fin (2 ^ depth) → K :=
  latU U rows (fun j : Fin (2 ^ depth) => wXL tags L h64 ro depth cut r j)

/-- **BASE's ROW EXTRACTOR** (`xDn` at BASE's data role, `xMn` at `.baseMask`): the extracted column's first pair
`Fp2::new(words[0], words[1])` (`tower.rs:436-437`). -/
noncomputable def xPair0 (ro : Role) (depth : ℕ) (cut : List (QB L × Dig)) (r : Dig) : Fin (2 ^ depth) → K :=
  fun j => (⟨(wXL tags L h64 ro depth cut r j).getD 0 Fp.zero, (wXL tags L h64 ro depth cut r j).getD 1 Fp.zero⟩ :
    Fp2).toK U

variable {α β : Type}

/-- **One role's extraction failure event** at the label-free reader `absAny` (`firstW2_extract_fail`'s shape at role
`ro`): some column opens against the prover's root `rr (A.run G)` with all its path queries asked by `A.bind V`, but
the column extracted from the prover's log cut at the root is not it. -/
def XEv (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) : Prop :=
  ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags ro) L h64).Opens G h (rr (A.run G)) j o
    ∧ (∀ v ∈ (merkleEncV (tags ro) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
    ∧ (merkleEncV (tags ro) L h64).extractCol (cutAt absAny (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G))
      ≠ some o.col

/-- **The extraction failure bound** at one role and one root (`first_one_extract_fail`). -/
theorem xEv_bound (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (T : ℕ)
    (hCm : (A.bind V).Bounded T) :
    prH (XEv tags L h64 ro A rr V)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig :=
  ZK60.J.Blk.first_one_extract_fail _ absAny A rr V T hCm

/-- The cut reader at a root's bytes cuts at that root. -/
theorem cutRdD_root {γ β' : Type} (A : OC (QB L) Dig γ) (x : List (QB L × Dig) → Dig → β') (d : β')
    (P : List (QB L × Dig)) (r : Dig) : cutRdD A x d P r.toList = x (cutAt absAny r (proverLog A P)) r := by
  unfold cutRdD
  rw [digOf?_toList]

/-- **Outside `XEv`, an authenticated column is the extracted one** at the prover's log cut at the root, on any log
that extends the prover's run log (`role_auth_eq_extracted` at `absAny`, `proverLog_runLog`). -/
theorem wXL_of_auth (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ XEv tags L h64 ro A rr V G) (Rl : List (QB L × Dig)) (s : Shp) (hs : s.role = ro) (pos : ℕ) (c : Col)
    (hL : 8 * s.lanes ≤ L) (h : authenticate (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags ro) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    wXL tags L h64 ro s.codeLog (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) pos
      = c.words := by
  rw [proverLog_runLog]
  obtain ⟨hc, he⟩ := role_auth_eq_extracted tags L h64 ro absAny A rr V G hX s hs pos c hL h hq
  simp only [wXL, colXL, he]

/-- Every member of a successful `mapM` over `Option`, by index (`getD`). -/
theorem mapM_getD {α' β' : Type} (f : α' → Option β') (da : α') (db : β') :
    ∀ (l : List α') (r : List β'), l.mapM f = some r → r.length = l.length ∧ ∀ q < r.length,
      f (l.getD q da) = some (r.getD q db)
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, ih⟩ := mapM_getD f da db l bs hbs
    refine ⟨by simp [hl], fun q hq => ?_⟩
    cases q with
    | zero => simpa using hb
    | succ q =>
      simp only [List.getD_cons_succ]
      exact ih q (by simpa using hq)

/-- **An accepted `laterCols` at index `q`**: the opened column at `q` sits at the drawn position `q`, authenticates
against the root, and its `genTarget` is the pair's targets; the pair's position is the drawn one. -/
theorem laterCols_getD (H : HIn → Dig) (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ)
    (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : laterCols H tags T root point pos cols = some gens) (q : ℕ) (hq : q < gens.length) :
    pos.getD q 0 = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).pos
      ∧ authenticate H tags T.src root (pos.getD q 0) (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col = true
      ∧ genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col
        = some (gens.getD q (0, Fp2.zero, Fp2.zero)).2
      ∧ (gens.getD q (0, Fp2.zero, Fp2.zero)).1 = pos.getD q 0 := by
  unfold laterCols at h
  obtain ⟨hlen, hall⟩ := mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero) _ gens h
  have hf := hall q hq
  have hqz : q < (List.zip pos cols).length := by rw [← hlen]; exact hq
  have hz : (List.zip pos cols).getD q (0, ⟨0, ⟨[], zeroDig, []⟩⟩) = (pos.getD q 0, cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩) := by
    rw [List.length_zip] at hqz
    simp [List.getD_eq_getElem?_getD, hqz, show q < pos.length by omega,
      show q < cols.length by omega]
  rw [hz] at hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hf
  obtain ⟨hp, ha, fu, hfu, hg⟩ := hf
  rw [← hg]
  exact ⟨hp, ha, hfu, rfl⟩

include h64 in
/-- **THE LATER LINKS at the extracted table** (`hF`, `hUu`): outside `XEv` at the source role and the prover's root,
at every index `q` of an accepted `laterCols` (with each opened column's path queries asked by `A.bind V`), the model's
folded value of `xLat` (cut reader on any log extending the prover's run log) at the drawn position is the pair's
folded target, and `xLatU` there is its U target; `ρ n = point[n]`, `point` canonical with the rung's `rowVars`
coordinates. -/
theorem laterCols_link (hU : U ^ 2 = algebraMap GF K 7) {μ ν : Type} [Fintype μ] (A : OC (QB L) Dig α)
    (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (T : Trans)
    (hX : ¬ XEv tags L h64 T.src.role A rr V G) (Rl : List (QB L × Dig)) (hL : 8 * T.src.lanes ≤ L)
    (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (hl : pos.length = cols.length) (h : laterCols (liftH G) tags T (rr (A.run G)) point pos cols = some gens)
    (hq : ∀ o ∈ cols, ∀ hc : 8 * o.col.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags T.src.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hp : ∀ x ∈ point, x.Canon) (hk : point.length = T.src.rowVars) (hrows : T.src.rows ≤ 2 ^ T.src.rowVars)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ T.src.codeLog) → K)) (e : ℕ) (W : (Fin T.src.rowVars → Bool) → μ → K)
    (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K) (q : ℕ) (hql : q < gens.length)
    (j : Fin (2 ^ T.src.codeLog)) (hj : (j : ℕ) = pos.getD q 0) :
    (binLaterRung enc e T.src.rowVars W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (xLat tags L h64 U T.src.role T.src.codeLog T.src.rowVars T.src.rows
          (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G))) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.1.toK U
      ∧ xLatU tags L h64 U T.src.role T.src.codeLog T.src.rows
          (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.2.toK U := by
  obtain ⟨hpq, ha, hgt, -⟩ := laterCols_getD tags (liftH G) T (rr (A.run G)) point pos cols gens hl h q hql
  have hqc : q < cols.length := by
    have := (mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero) _ gens
      (by unfold laterCols at h; exact h)).1
    rw [List.length_zip] at this
    omega
  have hmem : cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩ ∈ cols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqc, Option.getD_some]
    exact List.getElem_mem hqc
  have hw : wXL tags L h64 T.src.role T.src.codeLog
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) (j : ℕ)
      = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col.words := by
    rw [hj]
    refine wXL_of_auth tags L h64 T.src.role A rr V G hX Rl T.src rfl _ _ hL ha (fun hc v hv => ?_)
    rw [hpq] at hv
    exact hq _ hmem hc v hv
  obtain ⟨h1, h2⟩ := genTarget_folded_tab U hU T.src.rowVars enc e W uw src upart point hk hp T.src.rows hrows
    (fun j' : Fin (2 ^ T.src.codeLog) => wXL tags L h64 T.src.role T.src.codeLog
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j') j _ hw _ hgt
  exact ⟨h1.symm, h2.symm⟩

/-- **THE BASE LINKS at the extracted rows** (`hD`, `hM`): outside BASE's data role's event at the data root and the
mask role's event at the mask root, a BASE column authenticated at its position (data against `rd`, mask against
`rm`, `baseColAuth`'s two checks) has `d` = `xPair0` of the extracted data column and `m` = `xPair0` of the extracted
mask column, at the cut readers on any log extending the prover's run log. -/
theorem base_link (A : OC (QB L) Dig α) (rd rm : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (s : Shp)
    (hXd : ¬ XEv tags L h64 s.role A rd V G) (hXm : ¬ XEv tags L h64 .baseMask A rm V G)
    (Rl : List (QB L × Dig)) (hL : 8 * s.lanes ≤ L) (hLm : 8 * (s.withRole .baseMask).lanes ≤ L) (c : BaseCol)
    (j : Fin (2 ^ s.codeLog)) (hj : (j : ℕ) = c.pos)
    (had : authenticate (liftH G) tags s (rd (A.run G)) c.pos c.data = true)
    (ham : authenticate (liftH G) tags (s.withRole .baseMask) (rm (A.run G)) c.pos c.mask = true)
    (hqd : ∀ hc : 8 * c.data.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags s.role) L h64).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqm : ∀ hc : 8 * c.mask.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .baseMask) L h64).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    xPair0 tags L h64 U s.role s.codeLog (cutAt absAny (rd (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
        (rd (A.run G)) j = c.d.toK U
      ∧ xPair0 tags L h64 U .baseMask s.codeLog (cutAt absAny (rm (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
        (rm (A.run G)) j = c.m.toK U := by
  have hd := wXL_of_auth tags L h64 s.role A rd V G hXd Rl s rfl c.pos c.data hL had hqd
  have hm := wXL_of_auth tags L h64 .baseMask A rm V G hXm Rl (s.withRole .baseMask) rfl c.pos c.mask hLm ham hqm
  refine ⟨?_, ?_⟩
  · show (⟨_, _⟩ : Fp2).toK U = _
    rw [hj, hd]
    rfl
  · show (⟨_, _⟩ : Fp2).toK U = _
    rw [hj, show s.codeLog = (s.withRole .baseMask).codeLog from rfl, hm]
    rfl

end Ext

/-! ## Fixtures -/

/-- **Witness**: `pairRow` reads a real row's pair (`[1, 0]`, row `0`, one row): `1`. -/
theorem lx_row : pairRow (1 : GF) 1 [Fp.one, Fp.zero] 0 = 1 := by
  have h01 : (0 : ℕ) < 1 := Nat.zero_lt_one
  simp only [pairRow, h01, ↓reduceIte]
  exact Fp2.toK_one (1 : GF)

/-- **Witness**: the folded value of the column `[1, 0, 0, 0]` (one real row, then U's pair) at the empty point is
`1` (the `genTarget` the link reads). -/
theorem lx_gen : genTarget ((List.range 1).map (eqW [])) 1 ⟨[Fp.one, Fp.zero, Fp.zero, Fp.zero], zeroDig, []⟩
    = some (Fp2.one, Fp2.zero) := by
  decide

/-- **Failure fixture**: `genTarget` refuses a column with no pair past the real rows (`[1, 0]`, one row), so its
`rows < |pairs|` guard is load-bearing. -/
theorem lx_gen_fail : genTarget ((List.range 1).map (eqW [])) 1 ⟨[Fp.one, Fp.zero], zeroDig, []⟩ = none := by
  decide

/-- The component's non-vacuity (gate convention): `pairRow` at a real row (`lx_row`), `genTarget` on a one-row
column with U's pair (`lx_gen`); failure fixture `lx_gen_fail` (no pair past the rows: refused). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := genTarget ((List.range 1).map (eqW [])) 1 ⟨[Fp.one, Fp.zero], zeroDig, []⟩ = none
  honestAccepts _ := pairRow (1 : GF) 1 [Fp.one, Fp.zero] 0 = 1
    ∧ genTarget ((List.range 1).map (eqW [])) 1 ⟨[Fp.one, Fp.zero, Fp.zero, Fp.zero], zeroDig, []⟩
      = some (Fp2.one, Fp2.zero)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lx_gen_fail, lx_row, lx_gen⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
