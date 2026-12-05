/-
D102 step 7, lane J7 tower soundness, record item 2 (c), the table identity's generic half (session 21): **the claim
batch's terms' table is the draws' combination of the claims' raw tables**, so J's first-rung table `firstBatch (padC C
wT) θ` IS the terms' table `termWt ts` once each claim's table `C q` is its raw terms' table and `θ` reads the draws.

`claimBatch` (`from_weighted`) scales every term of claim `q` by the claim's draw `w_q` and puts it at the claim's
group row base. Here, without any layout:

* `rawTerms base ts` (a claim's terms at row base `base`, amounts unscaled), `scaleT w` (the draw-scaled term),
  `claimTerms_eq` (`claimTerms base w = map (scaleT w) ∘ rawTerms base`);
* `termAmt_scaleT_toK`, `tWt1_scaleT` (a term's contribution and table are linear in the amount, read in `K`);
* `termWt_append`, `termWt_flatMap`, `termWt_map_scale`, **`termWt_claimTerms`** (`termWt (claimTerms base w ts) =
  w·termWt (rawTerms base ts)`);
* `batchCl` (the batch's claim list, group by group), **`claimBatch_terms`** (an accepting `claimBatch`'s terms are the
  draws' scaled claim terms, and there are as many draws as claims), `termWt_batch`, `zipSum_range`;
* `firstBatch_padC` (the padded batch is the sum over the real claims);
* **`firstBatch_termWt`**: on an accepting `claimBatch` over `n ≤ wT` claims, if every draw `θ_q` is the executable's
  draw `ws_q` read in `K` (`hθ`) and every claim's table `C q` is its raw terms' table (`hC`), then `firstBatch (padC C
  wT) θ = termWt ts`. `hθ` is the reading link of the bind's draws; `hC` is the per-claim layout identity (the
  instance's half, a separate piece). Neither carries the conclusion: each is about one claim or one draw.

No probability bound. Witness `nonVacuity`: the raw table of one point-free term of span one, amount one, at row 0,
column 0, is `1` at row bit `false` and `0` at row bit `true` (`FirstNext.rowBits_ne`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNext
import ZK60Formal.Lib.SegmentRun.JTowerSound.XOf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.TermTab

open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec (termAmt WTerm TermJ claimTerms claimBatch toK_zero guard_some_iff)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt termWt_nil termWt_cons rowBits_ne)
open ZK60.Lib.SegmentRun.JTower (padC)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Raw and scaled terms -/

/-- **A claim's raw terms** at row base `base`: `claimTerms` before the draw scales the amounts. -/
def rawTerms (base : ℕ) (ts : List TermJ) : List WTerm :=
  ts.map fun m => (base + m.row, m.column, m.log, m.point, m.coef)

/-- The draw-scaled term (`from_weighted`'s `w.mul coef`). -/
def scaleT (w : Fp2) (m : WTerm) : WTerm := (m.1, m.2.1, m.2.2.1, m.2.2.2.1, w.mul m.2.2.2.2)

theorem scaleT_fst (w : Fp2) (m : WTerm) : (scaleT w m).1 = m.1 := by
  obtain ⟨r, c, lg, opt, a⟩ := m
  rfl

theorem claimTerms_eq (base : ℕ) (w : Fp2) (ts : List TermJ) :
    claimTerms base w ts = (rawTerms base ts).map (scaleT w) := by
  unfold claimTerms rawTerms
  rw [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, scaleT]

section Lin

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
variable {μ : Type} [Fintype μ] [DecidableEq μ]

include hU in
/-- A term's contribution is linear in its amount, read in `K`. -/
theorem termAmt_scaleT_toK (w : Fp2) (j : ℕ) (m : WTerm) :
    (termAmt j (scaleT w m)).toK U = w.toK U * (termAmt j m).toK U := by
  obtain ⟨r, c, lg, opt, a⟩ := m
  unfold termAmt scaleT
  dsimp only
  split_ifs
  · rcases opt with _ | pt
    · dsimp only
      rw [Fp2.toK_mul U hU]
    · dsimp only
      rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      ring
  · rw [toK_zero, mul_zero]

include hU in
/-- A term's table is linear in its amount. -/
theorem tWt1_scaleT (kr width : ℕ) (colOf : ℕ → μ) (w : Fp2) (m : WTerm) :
    tWt1 U kr width colOf (scaleT w m) = w.toK U • tWt1 U kr width colOf m := by
  funext b c
  simp only [tWt1, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [termAmt_scaleT_toK U hU, scaleT_fst]
  split_ifs <;> simp

theorem termWt_append (kr width : ℕ) (colOf : ℕ → μ) (l₁ l₂ : List WTerm) :
    termWt U kr width colOf (l₁ ++ l₂) = termWt U kr width colOf l₁ + termWt U kr width colOf l₂ := by
  simp [termWt, List.map_append, List.sum_append]

theorem termWt_flatMap {α : Type} (kr width : ℕ) (colOf : ℕ → μ) (f : α → List WTerm) :
    ∀ l : List α, termWt U kr width colOf (l.flatMap f) = (l.map fun a => termWt U kr width colOf (f a)).sum
  | [] => by simp [termWt_nil]
  | a :: l => by
    rw [List.flatMap_cons, termWt_append, termWt_flatMap kr width colOf f l, List.map_cons, List.sum_cons]

include hU in
theorem termWt_map_scale (kr width : ℕ) (colOf : ℕ → μ) (w : Fp2) :
    ∀ l : List WTerm, termWt U kr width colOf (l.map (scaleT w)) = w.toK U • termWt U kr width colOf l
  | [] => by simp [termWt_nil]
  | m :: l => by
    rw [List.map_cons, termWt_cons, termWt_cons, termWt_map_scale kr width colOf w l, tWt1_scaleT U hU, smul_add]

include hU in
/-- **A claim's scaled terms' table is the draw times its raw terms' table.** -/
theorem termWt_claimTerms (kr width : ℕ) (colOf : ℕ → μ) (base : ℕ) (w : Fp2) (ts : List TermJ) :
    termWt U kr width colOf (claimTerms base w ts) = w.toK U • termWt U kr width colOf (rawTerms base ts) := by
  rw [claimTerms_eq, termWt_map_scale U hU]

end Lin

/-! ## 2. The batch -/

/-- **The batch's claim list**, group by group, each claim with its group's row base (`from_weighted`'s `cl`). -/
def batchCl (groups : List (ℕ × List (List TermJ × Fp2))) : List (ℕ × (List TermJ × Fp2)) :=
  groups.flatMap fun g => g.2.map fun c => (g.1, c)

/-- **An accepting `claimBatch`'s terms** are the draws' scaled claim terms, one draw per claim. -/
theorem claimBatch_terms {k width : ℕ} {az : Bool} {groups : List (ℕ × List (List TermJ × Fp2))} {ws : List Fp2}
    {tg : Fp2} {ts : List WTerm} (h : claimBatch k width az groups ws = some (tg, ts)) :
    (batchCl groups).length = ws.length
      ∧ ts = (List.zip (batchCl groups) ws).flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1 := by
  unfold claimBatch at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, hl, -, -, -, rfl⟩ := h
  exact ⟨hl, rfl⟩

/-- A zipped list sum as a range sum (equal lengths). -/
theorem zipSum_range {α β M : Type} [AddCommMonoid M] (f : α × β → M) (da : α) (db : β) :
    ∀ (l : List α) (ws : List β), l.length = ws.length →
      ((List.zip l ws).map f).sum = ∑ i ∈ range l.length, f (l.getD i da, ws.getD i db)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: ws, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, sum_range_succ',
      zipSum_range f da db l ws (by simpa using h)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

section Batch

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
variable {μ : Type} [Fintype μ] [DecidableEq μ]

include hU in
/-- The batch's terms' table is the draws' combination of the claims' raw tables. -/
theorem termWt_batch (kr width : ℕ) (colOf : ℕ → μ) (ps : List ((ℕ × (List TermJ × Fp2)) × Fp2)) :
    termWt U kr width colOf (ps.flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1)
      = (ps.map fun p => p.2.toK U • termWt U kr width colOf (rawTerms p.1.1 p.1.2.1)).sum := by
  rw [termWt_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [termWt_claimTerms U hU]

/-- **The padded batch is the sum over the real claims.** -/
theorem firstBatch_padC {kr n wT : ℕ} (hn : n ≤ wT) (C : Fin n → (Fin kr → Bool) → μ → K) (θ : Fin wT → K) :
    firstBatch (padC C wT) θ = ∑ i ∈ range n, if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ • C ⟨i, h⟩ else 0 := by
  unfold firstBatch
  have hg : ∀ q : Fin wT, θ q • padC C wT q
      = (fun i : ℕ => if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ • C ⟨i, h⟩ else 0) q.1 := by
    intro q
    by_cases h : q.1 < n
    · simp only [padC, h, ↓reduceDIte]
    · simp only [padC, h, ↓reduceDIte, smul_zero]
  rw [Fintype.sum_congr _ _ hg, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if h : i < n then θ ⟨i, lt_of_lt_of_le h hn⟩ • C ⟨i, h⟩ else 0) wT,
    ← sum_range_add_sum_Ico _ hn]
  rw [sum_eq_zero (s := Ico n wT) fun i hi => by
    rw [dite_eq_right_iff.mpr fun h => absurd h (by have := (mem_Ico.mp hi).1; omega)], add_zero]

include hU in
/-- **J's first-rung table is the claim batch's terms' table**: on an accepting `claimBatch` over `n ≤ wT` claims,
when the bind's draws read the executable's (`hθ`) and each claim's table is its raw terms' table (`hC`). -/
theorem firstBatch_termWt (kr width : ℕ) (colOf : ℕ → μ) {n wT : ℕ} (hn : n ≤ wT)
    (C : Fin n → (Fin kr → Bool) → μ → K) (θ : Fin wT → K) {k width' : ℕ} {az : Bool}
    {groups : List (ℕ × List (List TermJ × Fp2))} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (h : claimBatch k width' az groups ws = some (tg, ts)) (hlen : (batchCl groups).length = n)
    (hθ : ∀ q : Fin n, θ ⟨q.1, lt_of_lt_of_le q.2 hn⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (hC : ∀ q : Fin n, C q = termWt U kr width colOf
      (rawTerms ((batchCl groups).getD q.1 (0, ([], Fp2.zero))).1 ((batchCl groups).getD q.1 (0, ([], Fp2.zero))).2.1)) :
    firstBatch (padC C wT) θ = termWt U kr width colOf ts := by
  obtain ⟨hl, rfl⟩ := claimBatch_terms h
  rw [termWt_batch U hU, zipSum_range _ (0, ([], Fp2.zero)) Fp2.zero _ _ hl, firstBatch_padC hn, hlen]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  rw [dite_eq_left_of_eq_true (eq_true hi'), hθ ⟨i, hi'⟩, hC ⟨i, hi'⟩]

end Batch

/-! ## Fixtures -/

/-- A point-free J term: row 0, column 0, span one, amount one. -/
def nvRaw : TermJ := ⟨0, 0, 0, Fp2.one, none⟩

/-- The component's non-vacuity (gate convention): over `GF`, the raw table of `nvRaw` at row base `0`, on one row bit
and width one, is `1` at row bit `false` (row 0) and `0` at row bit `true`. The module proves identities, no
probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := rawTerms 0 [nvRaw] = [(0, 0, 0, none, Fp2.one)]
  honestAccepts _ := termWt (1 : GF) 1 1 (fun _ => (0 : Fin 1)) (rawTerms 0 [nvRaw]) (rowBits 1 0) 0 = 1
    ∧ termWt (1 : GF) 1 1 (fun _ => (0 : Fin 1)) (rawTerms 0 [nvRaw]) (rowBits 1 1) 0 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), rfl, ?_, ?_⟩
  · simp [termWt, tWt1, rawTerms, nvRaw, termAmt, Fp2.toK_one]
  · simp [termWt, tWt1, rawTerms, nvRaw, rowBits_ne]

end ZK60.Lib.SegmentRun.JTowerSound.TermTab
