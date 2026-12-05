/-
D102 step 7, lane J7 tower soundness, record item 2 (c), the PER-CLAIM table identity (session 22): **the tie's
coefficient table of a claim through J's layout IS the table of the claim's executable terms**, part by part.

Both sides are tables on J's cells (row bits, packed column). The legacy side (`ClaimW.legTab`) collects a part's
weights at the cells of the physical words of its flat words (`LayJ4.jcPhys`); the executable side is `termWt` of the
claim's raw terms (`TermTab.rawTerms` at the batch's row base) with the column map `colJ` (`j ↦ j mod width`).

* `rowBits_jc`, `jcBits_rowIdx` (row bits invert `rowIdx`), `cellJ_iff`, `cell_iff` (a physical word sits at cell
  `(b, c)` iff it is `(rowIdx b − base)·width + c`, the row past the base);
* `colJ`, `tWt1_at`, `termWt_at` (a terms table at a cell: the terms on the cell's row, read at its column);
* `legW_in`, `legW_total` (a part's weights sum to its coefficient over its cube), `split_rows`, `dataPart_pt`;
* **`legTab_data`**, **`data_tab`**: an accepting `dataPart`'s part (data words, `jcPhys` the identity) collects at
  `(b, c)` exactly its executable terms' table (`DySplit.dataPart_cover` at the row `rowIdx b − base`);
* **`mask_tab`**: a part inside one virtual mask row `r` (the legacy row's words all at the physical word
  `messageWords + r`) collects its coefficient at that word's cell, the table of the executable's point-free one-word
  term (`oneSite`'s `termOf g atRe 0 coef none`);
* `zpart_key`, `key_eq`, `claimAl_of` (the keys `claimWeights` uses), `mapM_mem`, `data_tabs`;
* `ClaimAlH` (the closure lane's `AlJ.ClaimAlJ`, the same body on `LegW.PartAl`: every part aligned, every narrower
  part in the head part's column);
* **`site_tab`**: for a claim `oneSite` accepts, under `ClaimAlH`, `jcCoefOf (jcLay g base kr Q) (jcClaimW U rows
  g.legacyLog Q) z = termWt (rawTerms base ts)` (its `PartWF` and the per-claim keys DERIVED from `oneSite`'s guards
  and `ClaimAlH`: the data parts share the head's size and point, the mask pair's tail and column are the head's);
* **`bal_tab`**: the same for the LogUp balance (point-free parts `dataPart` accepts), under `PartAl` per part and
  `hwide` (every part at least a row wide: the balance's installed layout, all `88` parts of log `≥ 14`).

Premises: the ruled alignment (`ClaimAlH`, discharged at J's installed layout by the closure lane's `AlJ.jPk_tower_al`)
and, for the balance, `hwide`; otherwise none: the layout bounds (`hkr`: the base and the source's packed rows fit the row bits; `hrows`: the claim
commitment's legacy rows hold the data rows, and for `mask_tab` the part's legacy row) are fixed by J's geometry
(`LayJ4.jcInst_rows`). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `cell_iff` at the width-`4` fixture layout `DySplit.dyG`, base `0`, one
row bit: the word `5` sits at row `1`, column `1` (`cellJ dyG 0 1 5 = (jcBits 1 1, 1)`); failure fixture: it does not
sit at row `0` (`cellJ dyG 0 1 5 ≠ (jcBits 1 0, 1)`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimW
import ZK60Formal.Lib.SegmentRun.JTowerSound.DySplit
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.ClaimTab

open ZK60.Exec
open ZK60.B6b (bitW)
open ZK60.B6b.TowerExec (termAmt WTerm TermJ toK_zero guard_some_iff canon canon_iff rowIdx rowIdx_lt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt termWt_nil termWt_cons)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (ptW ptW_some ptW_none termOf_eq rawTerms_cons dataPart_ok dataPart_cover)
open ZK60.Lib.SegmentRun.JTowerSound.LegW (legW PartAl)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (cellJ legTab sum_eqP ClaimAl PartWF coefOf_parts)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open private termOf splitDyadic dataPart oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcBits jcPhys jcLay jcRowIdx_bits_lt jcUsed_le_cap)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefOf jcClaimW)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Cells -/

/-- The model's row bits are J's layout's row bits. -/
theorem rowBits_jc (k r : ℕ) : rowBits k r = jcBits k r := by
  funext j
  unfold rowBits jcBits
  rw [Nat.testBit_eq_decide_div_mod_eq, show k - 1 - (j : ℕ) = k - (j : ℕ) - 1 by omega]

/-- **Row bits invert `rowIdx`.** -/
theorem jcBits_rowIdx : ∀ (k : ℕ) (b : Fin k → Bool), jcBits k (rowIdx k b) = b
  | 0, b => funext fun j => j.elim0
  | k + 1, b => by
    funext j
    have hR := rowIdx_lt k (Fin.tail b)
    have ih := jcBits_rowIdx k (Fin.tail b)
    rw [rowIdx]
    refine Fin.cases ?_ (fun i => ?_) j
    · show Nat.testBit _ (k + 1 - 1 - 0) = b 0
      rw [show k + 1 - 1 - 0 = k by omega]
      cases h : b 0
      · rw [ite_eq_right (by simp), Nat.zero_add, Nat.testBit_lt_two_pow hR]
      · rw [ite_eq_left rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hR]
        rfl
    · show Nat.testBit _ (k + 1 - 1 - (i + 1)) = b i.succ
      have hi := congrFun ih i
      unfold jcBits at hi
      rw [show k + 1 - 1 - ((i : ℕ) + 1) = k - 1 - i by omega]
      have hlt : k - 1 - (i : ℕ) < k := by omega
      cases h : b 0
      · rw [ite_eq_right (by simp), Nat.zero_add]
        exact hi
      · rw [ite_eq_left rfl, Nat.testBit_two_pow_add_gt hlt]
        exact hi

/-- **A physical word's cell**, below the row bits' range: row `base + P / width = rowIdx b`, column `P % width = c`. -/
theorem cellJ_iff (g : SourceLayout) (base kr P : ℕ) (hP : base + P / g.width < 2 ^ kr) (b : Fin kr → Bool)
    (c : Fin (2 ^ g.packedLog)) :
    cellJ g base kr P = (b, c) ↔ base + P / g.width = rowIdx kr b ∧ P % g.width = c.val := by
  unfold cellJ
  rw [Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← h1, jcRowIdx_bits_lt _ _ hP], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, jcBits_rowIdx], h2⟩

/-- **A physical word of the source sits at `(b, c)` iff it is `(rowIdx b − base)·width + c`**, the row past the
base. -/
theorem cell_iff (g : SourceLayout) (base kr P : ℕ) (hP : P / g.width < g.rows) (hkr : base + g.rows ≤ 2 ^ kr)
    (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    cellJ g base kr P = (b, c) ↔ base ≤ rowIdx kr b ∧ P = (rowIdx kr b - base) * g.width + c := by
  have hW : 0 < g.width := Nat.two_pow_pos _
  have hc : (c : ℕ) < g.width := c.2
  rw [cellJ_iff g base kr P (by have := hP; generalize P / g.width = Q at *; omega)]
  constructor
  · rintro ⟨h1, h2⟩
    have hdm := Nat.div_add_mod' P g.width
    generalize P / g.width = Q at *
    refine ⟨by omega, ?_⟩
    rw [show rowIdx kr b - base = Q by omega, ← h2, hdm]
  · rintro ⟨h1, h2⟩
    have hd : P / g.width = rowIdx kr b - base := by
      rw [h2, Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hc, Nat.zero_add]
    have hm : P % g.width = c := by
      rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    exact ⟨by omega, hm⟩

/-- A source's physical word below its used words is on one of its packed rows. -/
theorem row_lt (g : SourceLayout) (P : ℕ) (hP : P < g.used) : P / g.width < g.rows := by
  have hW : 0 < g.width := Nat.two_pow_pos _
  rw [Nat.div_lt_iff_lt_mul hW]
  exact lt_of_lt_of_le hP (jcUsed_le_cap g)

/-! ## 2. The terms side at a cell -/

/-- **J's column map**: the word `j` of a packed row is column `j mod width`. -/
def colJ (g : SourceLayout) : ℕ → Fin (2 ^ g.packedLog) := fun j => ⟨j % g.width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

section Terms

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **One term's table at a cell**: its amount at the column when it is on the cell's row. -/
theorem tWt1_at (g : SourceLayout) (kr : ℕ) (m : WTerm) (hm : m.1 < 2 ^ kr) (b : Fin kr → Bool)
    (c : Fin (2 ^ g.packedLog)) :
    tWt1 U kr g.width (colJ g) m b c = if m.1 = rowIdx kr b then (termAmt c m).toK U else 0 := by
  unfold tWt1
  have hrow : rowBits kr m.1 = b ↔ m.1 = rowIdx kr b := by
    rw [rowBits_jc]
    constructor
    · intro h
      rw [← h, jcRowIdx_bits_lt _ _ hm]
    · intro h
      rw [h, jcBits_rowIdx]
  by_cases hr : m.1 = rowIdx kr b
  · rw [ite_eq_left hr]
    have hc : (c : ℕ) ∈ range g.width := mem_range.mpr c.2
    rw [sum_eq_single (c : ℕ) (fun j hj hne => ?_) (fun h => absurd hc h)]
    · rw [ite_eq_left ⟨hrow.mpr hr, Fin.ext (Nat.mod_eq_of_lt c.2)⟩]
    · refine ite_eq_right fun h => hne ?_
      have := congrArg Fin.val h.2
      simp only [colJ] at this
      rw [Nat.mod_eq_of_lt (mem_range.mp hj)] at this
      exact this
  · rw [ite_eq_right hr]
    exact sum_eq_zero fun j _ => ite_eq_right fun h => hr (hrow.mp h.1)

/-- **A terms table at a cell**: the terms on the cell's row, read at its column. -/
theorem termWt_at (g : SourceLayout) (kr : ℕ) (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    ∀ l : List WTerm, (∀ m ∈ l, m.1 < 2 ^ kr) →
      termWt U kr g.width (colJ g) l b c = (l.map fun m => if m.1 = rowIdx kr b then (termAmt c m).toK U else 0).sum
  | [], _ => by rw [termWt_nil]; rfl
  | m :: l, h => by
    rw [termWt_cons, Pi.add_apply, Pi.add_apply, tWt1_at U g kr m (h m List.mem_cons_self),
      termWt_at g kr b c l fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons]

end Terms

/-! ## 3. A part's weights -/

section Part

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- A nonzero weight is inside the part's cube. -/
theorem legW_in (q : ZPart) (f : ℕ) (h : legW U q f ≠ 0) : q.offset ≤ f ∧ f < q.offset + 2 ^ q.logSize := by
  unfold legW at h
  split_ifs at h with hin
  · exact hin
  · exact absurd rfl h

/-- **A part's weights sum to its coefficient** over any range holding its cube (point of the cube's dimension). -/
theorem legW_total (q : ZPart) (M : ℕ) (hM : q.offset + 2 ^ q.logSize ≤ M) (hlen : q.point.length = q.logSize) :
    ∑ f ∈ range M, legW U q f = q.coef.toK U := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [sum_range_add, sum_range_add]
  rw [sum_eq_zero (s := range q.offset) fun f hf => by
      unfold legW
      rw [ite_eq_right (by have := mem_range.mp hf; omega)],
    sum_eq_zero (s := range e) fun f _ => by
      unfold legW
      rw [ite_eq_right (by omega)], zero_add, add_zero]
  have hin : ∀ d ∈ range (2 ^ q.logSize), legW U q (q.offset + d)
      = q.coef.toK U * eqP (fun a => (q.point.getD a Fp2.zero).toK U) q.logSize d := by
    intro d hd
    unfold legW
    rw [ite_eq_left ⟨by omega, by have := mem_range.mp hd; omega⟩, hlen, Nat.add_sub_cancel_left]
  rw [sum_congr rfl hin, ← mul_sum, sum_eqP, mul_one]

/-- **A part inside the data words collects at `(b, c)`** its weight at the word `(rowIdx b − base)·width + c`, the
row past the base. -/
theorem legTab_data (g : SourceLayout) (base kr rows : ℕ) (q : ZPart) (hq : q.offset + 2 ^ q.logSize ≤ g.messageWords)
    (hrows : g.dataRows ≤ rows) (hkr : base + g.rows ≤ 2 ^ kr) (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    legTab U g base kr rows q b c
      = if base ≤ rowIdx kr b then legW U q ((rowIdx kr b - base) * g.width + c) else 0 := by
  have hmw : g.messageWords ≤ rows * 2 ^ g.legacyLog := Nat.mul_le_mul_right _ hrows
  have hused : g.messageWords ≤ g.used := Nat.le_add_right _ _
  -- at a word with nonzero weight, the physical word is the word and its cell is the row past the base
  have hcell : ∀ f, legW U q f ≠ 0 → (cellJ g base kr (jcPhys g f) = (b, c)
      ↔ base ≤ rowIdx kr b ∧ f = (rowIdx kr b - base) * g.width + c) := by
    intro f hf
    have hin := legW_in U q f hf
    have hph : jcPhys g f = f := by
      unfold jcPhys
      rw [ite_eq_left (by omega)]
    rw [hph]
    exact cell_iff g base kr f (row_lt g f (by omega)) hkr b c
  unfold legTab
  rw [sum_eq_single ((rowIdx kr b - base) * g.width + c) (fun f _ hne => ?_) (fun hn => ?_)]
  · by_cases hz : legW U q ((rowIdx kr b - base) * g.width + c) = 0
    · rw [hz]
      simp
    · by_cases hX : base ≤ rowIdx kr b
      · rw [ite_eq_left hX, ite_eq_left ((hcell _ hz).mpr ⟨hX, rfl⟩)]
      · rw [ite_eq_right hX, ite_eq_right fun h => hX ((hcell _ hz).mp h).1]
  · by_cases hz : legW U q f = 0
    · rw [hz]
      simp
    · exact ite_eq_right fun h => hne ((hcell f hz).mp h).2
  · by_cases hz : legW U q ((rowIdx kr b - base) * g.width + c) = 0
    · rw [hz]
      simp
    · exact absurd (mem_range.mpr (by have := legW_in U q _ hz; omega)) hn

/-- **The rows of `splitDyadic`'s chunks** are inside the part's cube's rows. -/
theorem split_rows (g : SourceLayout) (offset log : ℕ) (coef : Fp2) (pt : Option (List Fp2)) :
    ∀ (fuel i : ℕ), ∀ m ∈ splitDyadic g offset log coef pt fuel i, m.row * g.width < offset + 2 ^ log := by
  intro fuel
  induction fuel with
  | zero =>
    intro i m hm
    rw [splitDyadic] at hm
    exact absurd hm List.not_mem_nil
  | succ fuel ih =>
    intro i m hm
    rw [splitDyadic] at hm
    by_cases hi : i < 2 ^ log
    · rw [ite_eq_left hi] at hm
      rcases pt with _ | xs
      all_goals
        dsimp only at hm
        rcases List.mem_cons.mp hm with h | h
        · rw [h, termOf_eq]
          show (offset + i) / g.width * g.width < _
          have := Nat.div_mul_le_self (offset + i) g.width
          omega
        · exact ih _ m h
    · rw [ite_eq_right hi] at hm
      exact absurd hm List.not_mem_nil

/-- An accepting `dataPart`'s point: of the cube's dimension when evaluated, empty otherwise. -/
theorem dataPart_pt {g : SourceLayout} {p : Block.ZPart} {ev : Bool} {ts : List TermJ}
    (h : dataPart g p ev = some ts) : if ev then p.point.length = p.logSize else p.point = [] := by
  unfold dataPart at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff] at h
  obtain ⟨-, -, -, hev, -⟩ := h
  exact hev

include hU in
/-- **An accepting `dataPart`'s part collects at `(b, c)` exactly its executable terms' table.** -/
theorem data_tab (g : SourceLayout) (base kr rows : ℕ) {p : Block.ZPart} {ev : Bool} {ts : List TermJ}
    (hd : dataPart g p ev = some ts) (hrows : g.dataRows ≤ rows) (hkr : base + g.rows ≤ 2 ^ kr)
    (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    legTab U g base kr rows (toZPart p) b c = termWt U kr g.width (colJ g) (rawTerms base ts) b c := by
  obtain ⟨hb, -, -, -, hts⟩ := dataPart_ok hd
  have hpt := dataPart_pt hd
  have hW : 0 < g.width := Nat.two_pow_pos _
  have hcap : g.messageWords ≤ g.rows * g.width :=
    le_trans (Nat.le_add_right _ _) (jcUsed_le_cap g)
  have hrow : ∀ m ∈ rawTerms base ts, m.1 < 2 ^ kr := by
    intro m hm
    unfold rawTerms at hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    rw [hts] at ht
    have h1 := split_rows g _ _ _ _ _ _ t ht
    have h2 : t.row < g.rows := by
      by_contra hn
      have := Nat.mul_le_mul_right g.width (Nat.le_of_not_lt hn)
      omega
    show base + t.row < 2 ^ kr
    omega
  rw [termWt_at U g kr b c _ hrow, legTab_data U g base kr rows (toZPart p) hb hrows hkr b c]
  by_cases hX : base ≤ rowIdx kr b
  · rw [ite_eq_left hX]
    have hc := dataPart_cover U hU hd base (rowIdx kr b - base) c c.2
    rw [Nat.add_sub_cancel' hX] at hc
    rw [hc]
    unfold legW
    show (if p.offset ≤ _ ∧ _ < p.offset + 2 ^ p.logSize then _ else _) = _
    by_cases hin : p.offset ≤ (rowIdx kr b - base) * g.width + c
        ∧ (rowIdx kr b - base) * g.width + c < p.offset + 2 ^ p.logSize
    · rw [ite_eq_left hin, ite_eq_left hin]
      congr 1
      cases ev with
      | true =>
        rw [ite_eq_left rfl] at hpt ⊢
        rw [ptW_some]
        show eqP _ p.point.length _ = _
        rw [hpt]
        rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hpt
        rw [ite_eq_right Bool.false_ne_true, ptW_none]
        show eqP _ p.point.length _ = _
        rw [hpt, List.length_nil]
        simp [eqP]
    · rw [ite_eq_right hin, ite_eq_right hin]
  · rw [ite_eq_right hX]
    refine (List.sum_eq_zero fun x hx => ?_).symm
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    refine ite_eq_right fun h => hX ?_
    unfold rawTerms at hm
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hm
    rw [← h]
    exact Nat.le_add_right _ _

/-- **A part inside one virtual mask row collects its coefficient at that row's physical word**: a part at
`messageWords + r·legacyWidth + col` (`col + 2^log ≤ legacyWidth`), point of the cube's dimension, collects at `(b, c)`
the table of the point-free one-word term at `messageWords + r` with the part's coefficient. -/
theorem mask_tab (g : SourceLayout) (base kr rows : ℕ) (q : ZPart) (r col : ℕ)
    (hoff : q.offset = g.messageWords + r * g.legacyWidth + col) (hcol : col + 2 ^ q.logSize ≤ g.legacyWidth)
    (hlen : q.point.length = q.logSize) (hrows : g.dataRows + r + 1 ≤ rows) (hr : r < 2 * g.count)
    (hkr : base + g.rows ≤ 2 ^ kr) (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    legTab U g base kr rows q b c
      = termWt U kr g.width (colJ g) (rawTerms base [termOf g (g.messageWords + r) 0 q.coef none]) b c := by
  have hlw : 0 < g.legacyWidth := Nat.two_pow_pos _
  have hPu : g.messageWords + r < g.used := by
    show g.messageWords + r < g.messageWords + 2 * g.count
    omega
  have hP := row_lt g _ hPu
  -- every word of the part's cube is at the physical word `messageWords + r`
  have hph : ∀ f, legW U q f ≠ 0 → jcPhys g f = g.messageWords + r := by
    intro f hf
    have hin := legW_in U q f hf
    unfold jcPhys
    rw [ite_eq_right (by omega)]
    congr 1
    rw [show f - g.messageWords = (f - g.messageWords - r * g.legacyWidth) + r * g.legacyWidth by
      have := Nat.mul_le_mul_right g.legacyWidth (Nat.le_refl r); omega,
      Nat.add_mul_div_right _ _ hlw, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hcube : q.offset + 2 ^ q.logSize ≤ rows * 2 ^ g.legacyLog := by
    have := Nat.mul_le_mul_right g.legacyWidth hrows
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
    show q.offset + 2 ^ q.logSize ≤ rows * g.legacyWidth
    unfold SourceLayout.messageWords at hoff
    omega
  unfold legTab
  rw [sum_congr rfl fun f _ => show (if cellJ g base kr (jcPhys g f) = (b, c) then legW U q f else 0)
      = if cellJ g base kr (g.messageWords + r) = (b, c) then legW U q f else 0 by
    by_cases hz : legW U q f = 0
    · rw [hz]
      simp
    · rw [hph f hz]]
  have hrw : rawTerms base [termOf g (g.messageWords + r) 0 q.coef none]
      = [(base + (g.messageWords + r) / g.width, (g.messageWords + r) % g.width, 0, none, q.coef)] := rfl
  have hrow : base + (g.messageWords + r) / g.width < 2 ^ kr := by omega
  rw [hrw, termWt_at U g kr b c _ fun m hm => by rw [List.mem_singleton.mp hm]; exact hrow, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases hcell : base + (g.messageWords + r) / g.width = rowIdx kr b ∧ (g.messageWords + r) % g.width = c.val
  · have hc' := (cellJ_iff g base kr _ hrow b c).mpr hcell
    rw [sum_congr rfl fun f _ => ite_eq_left hc', legW_total U q _ hcube hlen, ite_eq_left hcell.1]
    unfold termAmt
    dsimp only
    rw [ite_eq_left (by rw [pow_zero]; omega)]
  · rw [sum_congr rfl fun f _ => ite_eq_right fun h => hcell ((cellJ_iff g base kr _ hrow b c).mp h), sum_const_zero]
    by_cases h1 : base + (g.messageWords + r) / g.width = rowIdx kr b
    · rw [ite_eq_left h1]
      unfold termAmt
      dsimp only
      rw [ite_eq_right (fun h => hcell ⟨h1, by rw [pow_zero] at h; omega⟩), toK_zero]
    · rw [ite_eq_right h1]

end Part

/-! ## 4. Keys and lists -/

/-- **A part's column key**, in one form: a part at least a row wide keys on its point's tail from column `0` over the
whole row; a narrower part on its point from its column over its span (a point-free part has the empty point). -/
theorem zpart_key (q : ZPart) (rows N : ℕ) :
    (zpartWeights q rows N).2 = if N ≤ q.logSize then (⟨q.point.drop (q.logSize - N), 0, 2 ^ N⟩ : ZKey)
      else ⟨q.point, q.offset % 2 ^ N, 2 ^ q.logSize⟩ := by
  unfold zpartWeights
  by_cases hE : q.point.isEmpty = true
  · have h0 : q.point = [] := List.isEmpty_iff.mp hE
    rw [ite_eq_left hE]
    by_cases hL : N ≤ q.logSize
    · rw [ite_eq_left hL, ite_eq_left hL, h0, List.drop_nil]
    · rw [ite_eq_right hL, ite_eq_right hL, h0]
  · rw [ite_eq_right hE]
    by_cases hL : N ≤ q.logSize
    · rw [ite_eq_left hL, ite_eq_left hL]
    · rw [ite_eq_right hL, ite_eq_right hL]

/-- A claim is aligned when every part is aligned and keys as its head part. -/
theorem claimAl_of (rows N : ℕ) (c : ZClaim) (p : ZPart) (ps : List ZPart) (hc : c.parts = p :: ps)
    (h : ∀ q ∈ c.parts, PartAl N q ∧ (zpartWeights q rows N).2 = (zpartWeights p rows N).2) :
    ClaimW.ClaimAl rows N c := by
  intro q hq
  refine ⟨(h q hq).1, ?_⟩
  rw [(h q hq).2]
  obtain ⟨parts, v⟩ := c
  dsimp only at hc
  subst hc
  rfl

/-- Every member of an accepting `mapM` is accepted. -/
theorem mapM_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', -⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, hb⟩
    · exact mapM_mem f l r' hr' a ha

section Lists

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **Accepting `dataPart`s collect their terms' table**, list by list. -/
theorem data_tabs (g : SourceLayout) (base kr rows : ℕ) (ev : Bool) (hrows : g.dataRows ≤ rows)
    (hkr : base + g.rows ≤ 2 ^ kr) (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    ∀ (l : List Block.ZPart) (r : List (List TermJ)), l.mapM (fun p => dataPart g p ev) = some r →
      (l.map fun p => legTab U g base kr rows (toZPart p) b c).sum
        = termWt U kr g.width (colJ g) (rawTerms base r.flatten) b c
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rw [List.map_nil, List.sum_nil, List.flatten_nil]
    rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    rw [List.map_cons, List.sum_cons, List.flatten_cons, show rawTerms base (t ++ r'.flatten)
      = rawTerms base t ++ rawTerms base r'.flatten from List.map_append, TermTab.termWt_append, Pi.add_apply,
      Pi.add_apply, data_tab U hU g base kr rows ht hrows hkr b c, data_tabs g base kr rows ev hrows hkr b c l r' hr']

end Lists

/-- Two parts key alike when, at least a row wide, their point tails agree, and narrower, their sizes, points and
columns agree. -/
theorem key_eq (p q : ZPart) (rows N : ℕ)
    (hw : N ≤ q.logSize → N ≤ p.logSize ∧ p.point.drop (p.logSize - N) = q.point.drop (q.logSize - N))
    (hn : q.logSize < N → p.logSize = q.logSize ∧ p.point = q.point ∧ p.offset % 2 ^ N = q.offset % 2 ^ N) :
    (zpartWeights p rows N).2 = (zpartWeights q rows N).2 := by
  rw [zpart_key, zpart_key]
  by_cases hq : N ≤ q.logSize
  · obtain ⟨h1, h2⟩ := hw hq
    rw [ite_eq_left h1, ite_eq_left hq, h2]
  · obtain ⟨h1, h2, h3⟩ := hn (by omega)
    rw [ite_eq_right (by omega), ite_eq_right hq, h1, h2, h3]

/-- **The ruled alignment of a claim** (the closure lane's `AlJ.ClaimAlJ`, the same body on the tower's `PartAl`):
every part aligned, every narrower part in the head part's column. -/
def ClaimAlH (N : ℕ) (z : Block.ZClaim) : Prop :=
  ∀ q ∈ z.parts, PartAl N (toZPart q)
    ∧ (q.logSize < N → ∀ h, z.parts.head? = some h → q.offset % 2 ^ N = h.offset % 2 ^ N)

section Site

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **The per-claim table identity, site claims**: for a claim `oneSite` accepts, under the ruled alignment, the tie's
coefficient table through J's layout IS the table of the executable's terms (data chunks and the two mask words). -/
theorem site_tab (g : SourceLayout) (base kr rows Q : ℕ) {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {v : Fp2}
    (h : oneSite g z = some (o, ts, v)) (hN : 0 < g.legacyLog) (hal : ClaimAlH g.legacyLog z)
    (hrows : g.dataRows + 2 * g.count ≤ rows) (hkr : base + g.rows ≤ 2 ^ kr) :
    jcCoefOf (jcLay g base kr Q) (jcClaimW U rows g.legacyLog Q) z
      = termWt U kr g.width (colJ g) (rawTerms base ts) := by
  funext b c
  unfold oneSite at h
  rcases hm : (z.parts.take (z.parts.length - 2)).head? with _ | main
  · simp [hm] at h
  rcases hd : z.parts.drop (z.parts.length - 2) with _ | ⟨re, _ | ⟨im, _ | ⟨x, rest⟩⟩⟩
  · simp [hm, hd] at h
  · simp [hm, hd] at h
  rotate_left
  · simp [hm, hd] at h
  simp only [hm, hd, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, -, _, rfl, -, hmw, -, ⟨hev, hord, hcol, him, hrl, hil, hml, hrp, hip, hfit, -, hic⟩, -, hca, tss, hmap,
    heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hparts : z.parts = z.parts.take (z.parts.length - 2) ++ [re, im] := by rw [← hd, List.take_append_drop]
  have hhead : z.parts.head? = some main := by
    rw [hparts, List.head?_append, hm]
    rfl
  generalize z.parts.take (z.parts.length - 2) = data at hm hmap hca hparts
  obtain ⟨dt, rfl⟩ : ∃ dt, data = main :: dt := by
    cases data with
    | nil => simp at hm
    | cons a dt =>
      simp only [List.head?_cons, Option.some.injEq] at hm
      exact ⟨dt, by rw [hm]⟩
  rw [Bool.and_eq_true, canon_iff, List.all_eq_true] at hca
  have hall : ∀ p ∈ main :: dt, p.logSize = main.logSize ∧ p.point = main.point := fun p hp => of_decide_eq_true (hca.2 p hp)
  have hreC : re.coef.Canon := hca.1
  obtain ⟨tm, htm⟩ := mapM_mem _ _ tss hmap main List.mem_cons_self
  obtain ⟨-, -, hmc, -, -⟩ := dataPart_ok htm
  have hlw : 0 < g.legacyWidth := Nat.two_pow_pos _
  have hrlen : re.point.length = re.logSize := by
    rw [hrp, List.length_drop, hml, hrl]
    omega
  have hrfit : re.offset % g.legacyWidth + 2 ^ re.logSize ≤ g.legacyWidth := by rw [hcol, hrl]; exact hfit
  -- the mask row `r` of the real part
  have hdm := Nat.div_add_mod' (re.offset - g.messageWords) g.legacyWidth
  have hmod : (re.offset - g.messageWords) % g.legacyWidth = re.offset % g.legacyWidth := by
    conv_rhs => rw [show re.offset = (re.offset - g.messageWords) + g.dataRows * g.legacyWidth by
      unfold SourceLayout.messageWords at hmw ⊢; omega]
    rw [Nat.add_mul_mod_self_right]
  generalize hr : (re.offset - g.messageWords) / g.legacyWidth = r at hev hord hdm
  have hoffR : re.offset = g.messageWords + r * g.legacyWidth + re.offset % g.legacyWidth := by omega
  have hoffI : im.offset = g.messageWords + (r + 1) * g.legacyWidth + re.offset % g.legacyWidth := by
    rw [him, Nat.succ_mul]
    omega
  -- well-formed parts
  have hzp : (toZClaim z).parts = (main :: dt ++ [re, im]).map toZPart := by
    show z.parts.map toZPart = _
    rw [hparts]
  have hwf : ∀ q ∈ (toZClaim z).parts, PartWF q := by
    rw [hzp]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht⟩ := mapM_mem _ _ tss hmap p hp
      obtain ⟨-, hpl, hpc, hcc, -⟩ := dataPart_ok ht
      exact ⟨hcc, hpc, Or.inr (hpl rfl)⟩
    · have hrc : ∀ x ∈ re.point, x.Canon := by
        rw [hrp]
        exact fun x hx => hmc x (List.mem_of_mem_drop hx)
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hreC, hrc, Or.inr hrlen⟩
      · rw [List.mem_singleton.mp hp]
        refine ⟨show im.coef.Canon by rw [hic]; exact Fp2.canon_mul _ _,
          show ∀ a ∈ im.point, a.Canon by rw [hip]; exact hrc, Or.inr ?_⟩
        show im.point.length = im.logSize
        rw [hip, hrlen, hil, hrl]
  have hcl : ClaimAl rows g.legacyLog (toZClaim z) := by
    refine claimAl_of rows g.legacyLog _ (toZPart main) ((dt ++ [re, im]).map toZPart) (by rw [hzp]; rfl)
      fun q hq => ?_
    have hq' : q ∈ (main :: dt ++ [re, im]).map toZPart := hzp ▸ hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
    have hpz : p ∈ z.parts := hparts ▸ hp
    refine ⟨(hal p hpz).1, key_eq _ _ rows g.legacyLog ?_ ?_⟩
    · intro hL
      change g.legacyLog ≤ main.logSize at hL
      show g.legacyLog ≤ p.logSize ∧ p.point.drop (p.logSize - g.legacyLog) = main.point.drop (main.logSize - g.legacyLog)
      rcases List.mem_append.mp hp with hp | hp
      · rw [(hall p hp).1, (hall p hp).2]
        exact ⟨hL, rfl⟩
      · have hre : re.logSize = g.legacyLog := by rw [hrl]; omega
        have hrd : re.point.drop (re.logSize - g.legacyLog) = main.point.drop (main.logSize - g.legacyLog) := by
          rw [hre, Nat.sub_self, List.drop_zero, hrp, Nat.min_eq_right hL]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by omega, hrd⟩
        · rw [List.mem_singleton.mp hp, hil, ← hrl, hip]
          exact ⟨by omega, hrd⟩
    · intro hL
      change main.logSize < g.legacyLog at hL
      show p.logSize = main.logSize ∧ p.point = main.point ∧ _
      have hoff := (hal p hpz).2
      rcases List.mem_append.mp hp with hp | hp
      · have hpl := (hall p hp).1
        exact ⟨hpl, (hall p hp).2, hoff (by rw [hpl]; exact hL) main hhead⟩
      · have hre : re.logSize = main.logSize := by rw [hrl]; omega
        have hrp' : re.point = main.point := by rw [hrp, Nat.min_eq_left (by omega), Nat.sub_self, List.drop_zero]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hre, hrp', hoff (by rw [hre]; exact hL) main hhead⟩
        · rw [List.mem_singleton.mp hp] at hoff ⊢
          exact ⟨by rw [hil, ← hrl, hre], by rw [hip, hrp'], hoff (by rw [hil, ← hrl, hre]; exact hL) main hhead⟩
  -- the identity, part by part
  rw [coefOf_parts U hU g base kr rows Q hN z hwf hcl, hzp, List.map_append, List.map_append, List.sum_append,
    List.map_map]
  rw [show rawTerms base ((tss.flatten ++ [termOf g (g.messageWords + 2 * (r / 2)) 0 re.coef none,
      termOf g (g.messageWords + 2 * (r / 2) + 1) 0 im.coef none]))
      = rawTerms base tss.flatten ++ (rawTerms base [termOf g (g.messageWords + r) 0 re.coef none]
        ++ rawTerms base [termOf g (g.messageWords + (r + 1)) 0 im.coef none]) by
    rw [show 2 * (r / 2) = r by omega, show g.messageWords + r + 1 = g.messageWords + (r + 1) by omega]
    simp [rawTerms],
    TermTab.termWt_append, TermTab.termWt_append, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hdt := data_tabs U hU g base kr rows true (by omega) hkr b c _ tss hmap
  simp only [List.map_cons, List.sum_cons] at hdt
  rw [← hdt]
  congr 1
  congr 1
  · exact mask_tab U g base kr rows (toZPart re) r _ hoffR hrfit hrlen (by omega) (by omega) hkr b c
  · refine mask_tab U g base kr rows (toZPart im) (r + 1) _ hoffI ?_ ?_ (by omega) (by omega) hkr b c
    · show re.offset % g.legacyWidth + 2 ^ im.logSize ≤ g.legacyWidth
      rw [hil, ← hrl]
      exact hrfit
    · show im.point.length = im.logSize
      rw [hip, hrlen, hil, hrl]

include hU in
/-- **The per-claim table identity, the LogUp balance**: for a point-free claim whose parts `dataPart` accepts, all at
least a row wide (the balance's layout) and aligned, the tie's coefficient table through J's layout IS the table of the
executable's terms. -/
theorem bal_tab (g : SourceLayout) (base kr rows Q : ℕ) {z : Block.ZClaim} {tss : List (List TermJ)}
    (hmap : z.parts.mapM (fun p => dataPart g p false) = some tss) (hN : 0 < g.legacyLog)
    (hal : ∀ q ∈ z.parts, PartAl g.legacyLog (toZPart q)) (hwide : ∀ q ∈ z.parts, g.legacyLog ≤ q.logSize)
    (hrows : g.dataRows ≤ rows) (hkr : base + g.rows ≤ 2 ^ kr) :
    jcCoefOf (jcLay g base kr Q) (jcClaimW U rows g.legacyLog Q) z
      = termWt U kr g.width (colJ g) (rawTerms base tss.flatten) := by
  funext b c
  have hnil : ∀ p ∈ z.parts, p.point = [] := fun p hp => by
    obtain ⟨t, ht⟩ := mapM_mem _ _ tss hmap p hp
    have := dataPart_pt ht
    rwa [ite_eq_right Bool.false_ne_true] at this
  have hwf : ∀ q ∈ (toZClaim z).parts, PartWF q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨t, ht⟩ := mapM_mem _ _ tss hmap p hp
    obtain ⟨-, -, hpc, hcc, -⟩ := dataPart_ok ht
    exact ⟨hcc, hpc, Or.inl (hnil p hp)⟩
  have hcl : ClaimAl rows g.legacyLog (toZClaim z) := by
    cases hz : z.parts with
    | nil =>
      intro q hq
      exact absurd (show q ∈ z.parts.map toZPart from hq) (by rw [hz]; exact List.not_mem_nil)
    | cons p0 ps =>
      have hp0 : p0 ∈ z.parts := by rw [hz]; exact List.mem_cons_self
      refine claimAl_of rows g.legacyLog _ (toZPart p0) (ps.map toZPart)
        (show z.parts.map toZPart = _ by rw [hz]; rfl) fun q hq => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      refine ⟨hal p hp, key_eq _ _ rows g.legacyLog (fun _ => ⟨hwide p hp, ?_⟩) (fun h => absurd (hwide p0 hp0) (Nat.not_le.mpr h))⟩
      show p.point.drop _ = p0.point.drop _
      rw [hnil p hp, hnil p0 hp0, List.drop_nil, List.drop_nil]
  rw [coefOf_parts U hU g base kr rows Q hN z hwf hcl, ← data_tabs U hU g base kr rows false hrows hkr b c _ tss hmap]
  show ((z.parts.map toZPart).map _).sum = _
  rw [List.map_map]
  rfl

end Site


/-! ## Fixtures -/

open ZK60.Lib.SegmentRun.JTowerSound.DySplit (dyG)

/-- The component's non-vacuity (gate convention): at the width-`4` fixture layout `DySplit.dyG`, row base `0`, one
row bit, the physical word `5` sits at row `1`, column `1` (`cell_iff`'s `(rowIdx b − base)·width + c = 1·4 + 1`);
failure fixture: it does not sit at row `0`, column `1`. The module proves identities, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises P := P = 5
  honestAccepts P := cellJ dyG 0 1 P = (jcBits 1 1, ⟨1, by decide⟩) ∧ cellJ dyG 0 1 P ≠ (jcBits 1 0, ⟨1, by decide⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(5 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.ClaimTab
