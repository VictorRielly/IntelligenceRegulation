/-
Item 3 of the J8 lane record (`TowerClaimsJ`, block part), generic piece: **a block source claim's executable terms,
read densely on the packed source, give the claim's legacy reading.** For a claim `oneSite` accepts on a packed
source `packSource g v`, the sum of its terms' spans (`TowerDense.termSum`) on any cell reading that holds the packed
words at a row base is, in `K`, the value `readLogical g v` reads (and `readLogical` succeeds).

* `add_dvd_le`, **`split_fit`** (a `splitDyadic` chunk's column span fits its row, its log is at most the cube's, its
  point is a suffix of the cube's), `dataPart_64`, `packSource_ok`, **`oneSite_facts`** (what an accepting `oneSite`
  guarantees, in closed form);
* `sum_cube` (a cube indicator sum); `claimTerms_one`, `termAmt_scaleOne`, `termSum_scaleOne` (the batch's unit draw
  changes no term's contribution in `K`); `termSum_rows`, **`list_termSum_rows`** (span sums spread over the rows past
  a base); **`dataPart_termSum`** (an accepting `dataPart`'s terms collect `coef·Σ_d ptW(d)·y(base·width + offset +
  d)`, from `DySplit.dataPart_cover`);
* `legacyWord_data`, `mask_even`, `mask_odd`, `packed_pair` (the legacy view's words are the packed words);
  `mapM_flatten_mem`, `rawTerms_append`, `foldlAdd_canon`, **`dataTerms_ok`**, **`site_terms_ok`** (the claim's terms
  are well formed: rows of the source, spans inside a row, points of their span's log, canonical);
  `initialWeights_some`;
* **`data_termSum`**, `mask_partVal`, `mask_termSum`, **`site_termSum`** (in `K`: the terms' span sums are the
  `readLogical` value, which exists and is canonical);
* **`site_dot`** (in the field words): on a shape of the source's width holding the packed words at a row base,
  `initialWeights` of the claim's unit-draw terms succeeds and its `dot` with the data is the `readLogical` value.

No premise beyond the executables' acceptance. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cube sum `sum_cube` at `M = 4`, cube `[1, 3)` over `ℚ` with weight
one is `2`; failure control: the same indicator over the cube `[1, 2)` is `1`, not `2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimTab
import ZK60Formal.Lib.SegmentRun.JHonest.TowerDense
import ZK60Formal.Lib.SegmentRun.JHonest.BlkReadJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkDotJ

open ZK60.Exec
open ZK60.B6b.TowerExec (termAmt WTerm TermJ eqW toK_zero guard_some_iff canon canon_iff claimTerms)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP eqW_eqP)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms scaleT)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (ptW ptW_some ptW_none termOf_eq dataPart_ok dataPart_cover chunk_props)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (sum_eqP)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (split_rows mapM_mem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcUsed_le_cap)
open ZK60.Lib.SegmentRun.JHonest.TowerDense (termSum sparse_span sum_rows_cols)
open ZK60.Lib.SegmentRun.JHonest.BlkReadJ (wAt partVal Readable readLogical_eq foldl_add_toK partVal_toK)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open private termOf boundedTz splitDyadic dataPart oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open Finset

/-! ## 1. Arithmetic -/

/-- `a + d ≤ W` for `d ∣ a`, `d ∣ W`, `a < W`. -/
theorem add_dvd_le (a d W : ℕ) (ha : d ∣ a) (hW : d ∣ W) (hlt : a < W) : a + d ≤ W := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hW
  have hk : k < l := Nat.lt_of_mul_lt_mul_left hlt
  calc d * k + d = d * (k + 1) := by ring
    _ ≤ d * l := Nat.mul_le_mul_left d hk

/-! ## 2. The chunks fit their row -/

/-- **A `splitDyadic` chunk's column span fits the row**, its log is at most the cube's, and its point (if any) is a
suffix of the cube's point. -/
theorem split_fit (g : SourceLayout) (offset log : ℕ) (coef : Fp2) (pt : Option (List Fp2)) :
    ∀ (fuel i : ℕ), ∀ m ∈ splitDyadic g offset log coef pt fuel i,
      m.column + 2 ^ m.log ≤ g.width ∧ m.log ≤ log ∧
        ∀ q, m.point = some q → ∃ xs, pt = some xs ∧ q = xs.drop (log - m.log) := by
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
      obtain ⟨hcp, hfit, -, hdv⟩ := chunk_props g.packedLog offset log i hi
      have hW : 0 < g.width := Nat.two_pow_pos _
      rcases pt with _ | xs
      all_goals
        dsimp only at hm
        generalize min g.packedLog (min (Nat.log2 (2 ^ log - i)) (min (boundedTz g.packedLog i)
          (boundedTz g.packedLog (offset + i)))) = c at hcp hfit hdv hm
        have hcw : (offset + i) % g.width + 2 ^ c ≤ g.width := by
          have hd2 : 2 ^ c ∣ g.width := Nat.pow_dvd_pow 2 hcp
          exact add_dvd_le _ _ _ ((Nat.dvd_mod_iff hd2).mpr hdv) hd2 (Nat.mod_lt _ hW)
        have hcl : c ≤ log := by
          by_contra hn
          have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_of_not_le hn)
          omega
        rcases List.mem_cons.mp hm with h | h
        · rw [h, termOf_eq]
          refine ⟨hcw, hcl, ?_⟩
          intro q hq
          first
            | exact ⟨xs, rfl, (Option.some.inj hq).symm⟩
            | simp at hq
        · exact ih _ m h
    · rw [ite_eq_right hi] at hm
      exact absurd hm List.not_mem_nil

/-- An accepting `dataPart`'s cube log is below `64`. -/
theorem dataPart_64 {g : SourceLayout} {p : Block.ZPart} {ev : Bool} {ts : List TermJ}
    (h : dataPart g p ev = some ts) : p.logSize < 64 := by
  unfold dataPart at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, ⟨h64, -⟩, -⟩ := h
  exact h64

/-! ## 3. What the packer and `oneSite` guarantee -/

/-- **An accepting packer**: the packed words, the data and pair counts, the capacity, the legacy log. -/
theorem packSource_ok {g : SourceLayout} {v : SourceWords} {packed : List Fp} (h : packSource g v = some packed) :
    packed = packedWords v ∧ v.data.length = g.messageWords ∧ v.pairs.length = g.count ∧
      packed.length = g.capacity ∧ g.legacyLog < 64 := by
  unfold packSource at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, ⟨-, h64, -, -, -, hd, hp, -⟩, -, ⟨hl, -⟩, rfl⟩ := h
  exact ⟨rfl, hd, hp, hl, h64⟩

/-- **What an accepting `oneSite` guarantees**: the parts are the data parts and the mask pair; the data parts'
`dataPart` terms, then the two point-free mask words at the ordinal's pair; the value is the claim's and canonical;
the mask pair sits in the ordinal's two legacy rows at one column with the span inside the row, of one size, with a
canonical point of that size and the coefficient relation. -/
theorem oneSite_facts (g : SourceLayout) {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2}
    (h : oneSite g z = some (o, ts, x)) :
    ∃ (data : List Block.ZPart) (re im : Block.ZPart) (tss : List (List TermJ)) (col : ℕ),
      z.parts = data ++ [re, im] ∧ data.mapM (fun p => dataPart g p true) = some tss ∧
      ts = tss.flatten ++ [termOf g (g.messageWords + 2 * o) 0 re.coef none,
        termOf g (g.messageWords + 2 * o + 1) 0 im.coef none] ∧ x = z.value ∧ canon z.value = true ∧
      o < g.count ∧ re.offset = g.messageWords + (2 * o) * g.legacyWidth + col ∧
      im.offset = g.messageWords + (2 * o + 1) * g.legacyWidth + col ∧ col + 2 ^ re.logSize ≤ g.legacyWidth ∧
      im.logSize = re.logSize ∧ re.point.length = re.logSize ∧ (∀ a ∈ re.point, a.Canon) ∧ im.point = re.point ∧
      im.coef = re.coef.mul Block.fp2U ∧ re.coef.Canon := by
  unfold oneSite at h
  rcases hm : (z.parts.take (z.parts.length - 2)).head? with _ | main
  · simp [hm] at h
  rcases hd : z.parts.drop (z.parts.length - 2) with _ | ⟨re, _ | ⟨im, _ | ⟨x', rest⟩⟩⟩
  · simp [hm, hd] at h
  · simp [hm, hd] at h
  rotate_left
  · simp [hm, hd] at h
  simp only [hm, hd, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, hcv, a0, hma, -, hmw, -, ⟨hev, hord, hcol, him, hrl, hil, hml, hrp, hip, hfit, -, hic⟩, -, hca, tss,
    hmap, heq⟩ := h
  subst hma
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hmain : main ∈ List.take (z.parts.length - 2) z.parts := List.mem_of_mem_head? hm
  obtain ⟨tm, htm⟩ := mapM_mem _ _ tss hmap main hmain
  obtain ⟨-, -, hmc, -, -⟩ := dataPart_ok htm
  rw [Bool.and_eq_true, canon_iff] at hca
  have hlw : 0 < g.legacyWidth := Nat.two_pow_pos _
  have hmod : (re.offset - g.messageWords) % g.legacyWidth = re.offset % g.legacyWidth := by
    conv_rhs => rw [show re.offset = (re.offset - g.messageWords) + g.dataRows * g.legacyWidth by
      unfold SourceLayout.messageWords at hmw ⊢; omega]
    rw [Nat.add_mul_mod_self_right]
  have hdm := Nat.div_add_mod' (re.offset - g.messageWords) g.legacyWidth
  generalize (re.offset - g.messageWords) / g.legacyWidth = r at hev hord hdm ⊢
  have h2 : 2 * (r / 2) = r := by omega
  refine ⟨_, re, im, tss, re.offset % g.legacyWidth, by rw [← hd, List.take_append_drop], hmap, rfl, rfl, hcv,
    hord, ?_, ?_, by rw [hcol, hrl]; exact hfit, by rw [hil, hrl], ?_, ?_, hip, hic, hca.1⟩
  · rw [h2]
    omega
  · rw [h2, him, add_mul, one_mul]
    omega
  · rw [hrp, List.length_drop, hml, hrl]
    omega
  · rw [hrp]
    exact fun a ha => hmc a (List.mem_of_mem_drop ha)

section Cube

variable {K : Type} [Field K]

/-- A cube indicator sum. -/
theorem sum_cube (M a n : ℕ) (hM : a + n ≤ M) (f g : ℕ → K) :
    ∑ φ ∈ range M, (if a ≤ φ ∧ φ < a + n then f (φ - a) else 0) * g φ = ∑ d ∈ range n, f d * g (a + d) := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  have hf : (range M).filter (fun φ => a ≤ φ ∧ φ < a + n) = Ico a (a + n) := by
    ext φ
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hf, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun d _ => by rw [Nat.add_sub_cancel_left]

end Cube

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-! ## 4. The unit draw -/

theorem claimTerms_one (base : ℕ) (ts : List TermJ) :
    claimTerms base Fp2.one ts = (rawTerms base ts).map (scaleT Fp2.one) := by
  unfold claimTerms rawTerms scaleT
  rw [List.map_map]
  rfl

include hU in
theorem termAmt_scaleOne (j : ℕ) (t : WTerm) : (termAmt j (scaleT Fp2.one t)).toK U = (termAmt j t).toK U := by
  obtain ⟨a, b, c, pt, x⟩ := t
  unfold termAmt scaleT
  dsimp only
  split_ifs
  · cases pt with
    | none => rw [Fp2.toK_mul U hU, Fp2.toK_one U, one_mul]
    | some p => rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_one U, one_mul]
  · rfl

include hU in
theorem termSum_scaleOne (W : ℕ) (y : ℕ → K) (t : WTerm) :
    termSum U W y (scaleT Fp2.one t) = termSum U W y t := by
  obtain ⟨a, b, c, pt, x⟩ := t
  show ∑ j ∈ range (2 ^ c), (termAmt (b + j) (scaleT Fp2.one (a, b, c, pt, x))).toK U * y (a * W + (b + j)) =
    ∑ j ∈ range (2 ^ c), (termAmt (b + j) (a, b, c, pt, x)).toK U * y (a * W + (b + j))
  exact sum_congr rfl fun j _ => by rw [termAmt_scaleOne U hU]

/-! ## 5. Rows and cubes -/

/-- One term's span sum, spread over the rows `base + R` (`R < Rr`) and the columns of a width-`W` row. -/
theorem termSum_rows (W base Rr : ℕ) (y : ℕ → K) (t : WTerm) (h1 : base ≤ t.1) (h2 : t.1 < base + Rr)
    (hcw : t.2.1 + 2 ^ t.2.2.1 ≤ W) :
    termSum U W y t = ∑ R ∈ range Rr, ∑ j ∈ range W,
      (if t.1 = base + R then (termAmt j t).toK U else 0) * y ((base + R) * W + j) := by
  have hs := sparse_span U t W hcw (fun j => y (t.1 * W + j))
  have e : ∀ R ∈ range Rr, ∑ j ∈ range W,
      (if t.1 = base + R then (termAmt j t).toK U else 0) * y ((base + R) * W + j)
        = if t.1 = base + R then ∑ j ∈ range W, (termAmt j t).toK U * y (t.1 * W + j) else 0 := by
    intro R _
    by_cases h : t.1 = base + R
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, zero_mul, sum_const_zero]
  rw [sum_congr rfl e, sum_eq_single_of_mem (t.1 - base) (mem_range.mpr (by omega))
    (fun b _ hb => if_neg (by omega)), if_pos (by omega)]
  unfold termSum
  exact hs.symm

/-- **The terms' span sums over the rows past a base**: a list of terms on rows `[base, base + Rr)`, each span inside
its row. -/
theorem list_termSum_rows (W base Rr : ℕ) (y : ℕ → K) : ∀ (L : List WTerm),
    (∀ t ∈ L, base ≤ t.1 ∧ t.1 < base + Rr ∧ t.2.1 + 2 ^ t.2.2.1 ≤ W) →
    (L.map (termSum U W y)).sum = ∑ R ∈ range Rr, ∑ j ∈ range W,
      (L.map fun t => if t.1 = base + R then (termAmt j t).toK U else 0).sum * y ((base + R) * W + j)
  | [], _ => by simp
  | t :: L, h => by
    obtain ⟨a, b, c⟩ := h t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, termSum_rows U W base Rr y t a b c,
      list_termSum_rows W base Rr y L (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')), ← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_cons, List.sum_cons]
    ring

/-! ## 6. One data part -/

include hU in
/-- **An accepting `dataPart`'s terms**, at a row base, on a cell reading `y`: `coef·Σ_d ptW(d)·y(base·width + offset
+ d)` over the cube. -/
theorem dataPart_termSum (g : SourceLayout) (base Rr : ℕ) (y : ℕ → K) {p : Block.ZPart} {ev : Bool}
    {ts : List TermJ} (hd : dataPart g p ev = some ts) (hRr : p.offset + 2 ^ p.logSize ≤ Rr * g.width) :
    ((rawTerms base ts).map (termSum U g.width y)).sum =
      p.coef.toK U * ∑ d ∈ range (2 ^ p.logSize),
        ptW U (if ev then some p.point else none) p.logSize d * y (base * g.width + (p.offset + d)) := by
  obtain ⟨-, -, -, -, hts⟩ := dataPart_ok hd
  have hW : 0 < g.width := Nat.two_pow_pos _
  have hb : ∀ t ∈ rawTerms base ts, base ≤ t.1 ∧ t.1 < base + Rr ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width := by
    intro t ht
    unfold rawTerms at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    rw [hts] at hm
    have h1 := split_rows g _ _ _ _ _ _ m hm
    obtain ⟨h2, -, -⟩ := split_fit g _ _ _ _ _ _ m hm
    have hr : m.row < Rr := by
      by_contra hn
      have := Nat.mul_le_mul_right g.width (Nat.le_of_not_lt hn)
      omega
    exact ⟨Nat.le_add_right _ _, by dsimp only; omega, h2⟩
  rw [list_termSum_rows U g.width base Rr y _ hb]
  have e1 : ∀ R ∈ range Rr, ∑ j ∈ range g.width,
      ((rawTerms base ts).map fun t => if t.1 = base + R then (termAmt j t).toK U else 0).sum *
        y ((base + R) * g.width + j) =
      ∑ j ∈ range g.width, (if p.offset ≤ R * g.width + j ∧ R * g.width + j < p.offset + 2 ^ p.logSize then
        p.coef.toK U * ptW U (if ev then some p.point else none) p.logSize (R * g.width + j - p.offset) else 0) *
          y (base * g.width + (R * g.width + j)) := by
    intro R _
    refine sum_congr rfl fun j hj => ?_
    rw [dataPart_cover U hU hd base R j (mem_range.mp hj)]
    congr 2
    ring
  rw [sum_congr rfl e1]
  have e2 := sum_rows_cols g.width (fun φ => (if p.offset ≤ φ ∧ φ < p.offset + 2 ^ p.logSize then
        p.coef.toK U * ptW U (if ev then some p.point else none) p.logSize (φ - p.offset) else 0) *
          y (base * g.width + φ)) Rr
  rw [e2, mul_sum]
  exact (sum_cube (Rr * g.width) p.offset (2 ^ p.logSize) hRr
    (fun d => p.coef.toK U * ptW U (if ev then some p.point else none) p.logSize d)
    (fun φ => y (base * g.width + φ))).trans (sum_congr rfl fun d _ => by simp only [mul_assoc])

end K

/-! ## 7. Words of the packed source -/

/-- A data word of the legacy view is the packed word. -/
theorem legacyWord_data {g : SourceLayout} {v : SourceWords} {packed : List Fp} (hpk : packSource g v = some packed)
    (φ : ℕ) (hφ : φ < g.messageWords) : legacyWord g v φ = some (packed.getD φ Fp.zero) := by
  obtain ⟨rfl, hdl, -, hlen, -⟩ := packSource_ok hpk
  have hcap : g.messageWords ≤ g.capacity := le_trans (Nat.le_add_right _ _) (jcUsed_le_cap g)
  rw [← sourceData_same g v φ hdl hφ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]

/-- The even legacy mask row of pair `o` reads its real limb. -/
theorem mask_even {g : SourceLayout} {v : SourceWords} (o c' : ℕ) (hc : c' < g.legacyWidth) (ho : o < v.pairs.length) :
    legacyWord g v (g.messageWords + (2 * o) * g.legacyWidth + c') = some (v.pairs[o]).c0 := by
  rw [legacyWord_atMaskRow g v (2 * o) c' hc, show 2 * o / 2 = o by omega, show 2 * o % 2 = 0 by omega,
    List.getElem?_eq_getElem ho]
  rfl

/-- The odd legacy mask row of pair `o` reads its imaginary limb. -/
theorem mask_odd {g : SourceLayout} {v : SourceWords} (o c' : ℕ) (hc : c' < g.legacyWidth) (ho : o < v.pairs.length) :
    legacyWord g v (g.messageWords + (2 * o + 1) * g.legacyWidth + c') = some (v.pairs[o]).c1 := by
  rw [legacyWord_atMaskRow g v (2 * o + 1) c' hc, show (2 * o + 1) / 2 = o by omega,
    show (2 * o + 1) % 2 = 1 by omega, List.getElem?_eq_getElem ho]
  rfl

/-- The packed mask words of pair `o`. -/
theorem packed_pair {g : SourceLayout} {v : SourceWords} {packed : List Fp} (hpk : packSource g v = some packed)
    (o : ℕ) (ho : o < v.pairs.length) :
    packed.getD (g.messageWords + 2 * o) Fp.zero = (v.pairs[o]).c0 ∧
      packed.getD (g.messageWords + 2 * o + 1) Fp.zero = (v.pairs[o]).c1 := by
  obtain ⟨rfl, hdl, -, -, -⟩ := packSource_ok hpk
  obtain ⟨h0, h1⟩ := packedPair_at g v o hdl ho
  rw [List.getD_eq_getElem?_getD, h0, List.getD_eq_getElem?_getD, h1]
  exact ⟨rfl, rfl⟩

theorem mapM_flatten_mem {α β : Type} (f : α → Option (List β)) :
    ∀ (l : List α) (r : List (List β)), l.mapM f = some r → ∀ b ∈ r.flatten, ∃ a ∈ l, ∃ t, f a = some t ∧ b ∈ t
  | [], r, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hb
  | x :: l, r, h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ⟨x, List.mem_cons_self, t, ht, hb⟩
    · obtain ⟨a, ha, t', ht', hb'⟩ := mapM_flatten_mem f l r' hr' b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, t', ht', hb'⟩

theorem rawTerms_append (base : ℕ) (a b : List TermJ) :
    rawTerms base (a ++ b) = rawTerms base a ++ rawTerms base b := List.map_append

/-- A sum by `Fp2.add` from a canonical start is canonical. -/
theorem foldlAdd_canon : ∀ (l : List Fp2) (a : Fp2), a.Canon → (l.foldl Fp2.add a).Canon
  | [], _, ha => ha
  | x :: l, a, _ => foldlAdd_canon l (a.add x) (Fp2.canon_add _ _)

/-- **An accepting `dataPart`'s terms are well formed**: rows of the source, spans inside a row, points of their
span's log with canonical coordinates. -/
theorem dataTerms_ok {g : SourceLayout} {p : Block.ZPart} {ev : Bool} {t : List TermJ}
    (h : dataPart g p ev = some t) :
    ∀ m ∈ t, m.row < g.rows ∧ m.column + 2 ^ m.log ≤ g.width ∧
      ∀ q, m.point = some q → q.length = m.log ∧ ∀ a ∈ q, a.Canon := by
  obtain ⟨hb, hev, hpc, -, hts⟩ := dataPart_ok h
  intro m hm
  rw [hts] at hm
  have h1 := split_rows g _ _ _ _ _ _ m hm
  obtain ⟨h2, h3, h4⟩ := split_fit g _ _ _ _ _ _ m hm
  have hcap : g.messageWords ≤ g.capacity := le_trans (Nat.le_add_right _ _) (jcUsed_le_cap g)
  refine ⟨?_, h2, fun q hq => ?_⟩
  · by_contra hn
    have := Nat.mul_le_mul_right g.width (Nat.le_of_not_lt hn)
    unfold SourceLayout.capacity at hcap
    omega
  · obtain ⟨xs, hxs, rfl⟩ := h4 q hq
    cases ev with
    | false => simp at hxs
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hxs
      subst hxs
      exact ⟨by rw [List.length_drop, hev rfl]; omega, fun a ha => hpc a (List.mem_of_mem_drop ha)⟩

/-- **A site claim's terms are well formed** (the data chunks and the two point-free mask words). -/
theorem site_terms_ok (g : SourceLayout) {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2}
    (h : oneSite g z = some (o, ts, x)) :
    ∀ m ∈ ts, m.row < g.rows ∧ m.column + 2 ^ m.log ≤ g.width ∧
      ∀ q, m.point = some q → q.length = m.log ∧ ∀ a ∈ q, a.Canon := by
  obtain ⟨data, re, im, tss, col, -, hmap, rfl, -, -, hord, -⟩ := oneSite_facts g h
  have hW : 0 < g.width := Nat.two_pow_pos _
  have hused : g.messageWords + 2 * o + 1 < g.capacity := by
    have := jcUsed_le_cap g
    unfold SourceLayout.used at this
    omega
  have hmask : ∀ P c, P < g.capacity → (termOf g P 0 c none).row < g.rows ∧
      (termOf g P 0 c none).column + 2 ^ (termOf g P 0 c none).log ≤ g.width ∧
      ∀ q, (termOf g P 0 c none).point = some q → q.length = (termOf g P 0 c none).log ∧ ∀ a ∈ q, a.Canon := by
    intro P c hP
    rw [termOf_eq]
    refine ⟨?_, ?_, fun q hq => absurd hq (by simp)⟩
    · show P / g.width < g.rows
      unfold SourceLayout.capacity at hP
      exact (Nat.div_lt_iff_lt_mul hW).mpr hP
    · show P % g.width + 2 ^ 0 ≤ g.width
      have := Nat.mod_lt P hW
      omega
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨p, -, t, ht, hmt⟩ := mapM_flatten_mem _ data tss hmap m hm
    exact dataTerms_ok ht m hmt
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hmask _ _ (by omega)
    · exact hmask _ _ hused

/-- `initialWeights` succeeds on terms inside the shape. -/
theorem initialWeights_some (s : ZK60.B6b.TowerExec.Shp) (ts : List WTerm)
    (hb : ∀ t ∈ ts, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width) :
    ∃ w, ProverTower.initialWeights s ts = some w := by
  have hall : (ts.all fun t => decide (t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width)) = true :=
    List.all_eq_true.mpr fun t ht => decide_eq_true (hb t ht)
  unfold ProverTower.initialWeights
  rw [hall]
  exact ⟨_, rfl⟩

section K2

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-! ## 8. Data parts -/

include hU in
/-- **The data parts**: their `dataPart` terms collect the sum of their values, and each is readable. -/
theorem data_termSum (g : SourceLayout) (v : SourceWords) (packed : List Fp) (hpk : packSource g v = some packed)
    (base : ℕ) (y : ℕ → K)
    (hy : ∀ φ < g.capacity, y (base * g.width + φ) = algebraMap GF K (packed.getD φ Fp.zero).toGF) :
    ∀ (data : List Block.ZPart) (tss : List (List TermJ)),
      data.mapM (fun p => dataPart g p true) = some tss →
      ((rawTerms base tss.flatten).map (termSum U g.width y)).sum = (data.map fun p => (partVal g v p).toK U).sum ∧
        ∀ p ∈ data, Readable g v p
  | [], tss, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [rawTerms]
  | p :: data, tss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := data_termSum g v packed hpk base y hy data r' hr'
    obtain ⟨hb, hlen, hpc, -, -⟩ := dataPart_ok ht
    have h64 := dataPart_64 ht
    have hcap : g.messageWords ≤ g.capacity := le_trans (Nat.le_add_right _ _) (jcUsed_le_cap g)
    have hRr : p.offset + 2 ^ p.logSize ≤ g.rows * g.width := le_trans hb hcap
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, rawTerms_append, List.map_append, List.sum_append, ih1, List.map_cons, List.sum_cons,
        dataPart_termSum U hU g base g.rows y ht hRr, partVal_toK U hU g v p (hlen rfl) hpc]
      congr 2
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_range.mp hd
      rw [if_pos rfl, ptW_some, hy _ (by omega)]
      unfold wAt
      rw [legacyWord_data hpk _ (by omega), Option.getD_some]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨h64, hlen rfl, fun i hi => by rw [legacyWord_data hpk _ (by omega)]; rfl⟩
      · exact ih2 q hq

/-! ## 9. Mask parts and mask terms -/

include hU in
/-- A part inside one legacy mask row whose words are all `w` reads `coef·w`. -/
theorem mask_partVal (g : SourceLayout) (v : SourceWords) (p : Block.ZPart) (row col : ℕ) (w : Fp)
    (hoff : p.offset = g.messageWords + row * g.legacyWidth + col) (hc : col + 2 ^ p.logSize ≤ g.legacyWidth)
    (hlen : p.point.length = p.logSize) (hpc : ∀ a ∈ p.point, a.Canon) (h64 : g.legacyLog < 64)
    (hw : ∀ c' < g.legacyWidth, legacyWord g v (g.messageWords + row * g.legacyWidth + c') = some w) :
    Readable g v p ∧ (partVal g v p).toK U = p.coef.toK U * algebraMap GF K w.toGF := by
  have hpl : p.logSize < 64 := by
    by_contra hn
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show g.legacyLog < p.logSize by omega)
    unfold SourceLayout.legacyWidth at hc
    omega
  have hat : ∀ d < 2 ^ p.logSize, legacyWord g v (p.offset + d) = some w := by
    intro d hd
    rw [hoff, Nat.add_assoc]
    exact hw _ (by omega)
  refine ⟨⟨hpl, hlen, fun i hi => by rw [hat i hi]; rfl⟩, ?_⟩
  rw [partVal_toK U hU g v p hlen hpc]
  have e : ∀ d ∈ range (2 ^ p.logSize), eqP (fun a => (p.point.getD a Fp2.zero).toK U) p.logSize d *
      algebraMap GF K (wAt g v (p.offset + d)).toGF =
      eqP (fun a => (p.point.getD a Fp2.zero).toK U) p.logSize d * algebraMap GF K w.toGF := by
    intro d hd
    unfold wAt
    rw [hat d (mem_range.mp hd), Option.getD_some]
  rw [sum_congr rfl e, ← sum_mul, sum_eqP, one_mul]

/-- A point-free one-word term at physical word `P` reads its coefficient times the word. -/
theorem mask_termSum (g : SourceLayout) (base P : ℕ) (c : Fp2) (y : ℕ → K) :
    termSum U g.width y (base + (termOf g P 0 c none).row, (termOf g P 0 c none).column, (termOf g P 0 c none).log,
      (termOf g P 0 c none).point, (termOf g P 0 c none).coef) = c.toK U * y (base * g.width + P) := by
  rw [termOf_eq]
  unfold termSum termAmt
  dsimp only
  rw [pow_zero, sum_range_one, Nat.add_zero, if_pos (by omega)]
  congr 2
  rw [add_mul, Nat.add_assoc, Nat.div_add_mod']

/-! ## 10. The whole site claim -/

include hU in
/-- **A site claim's executable terms read its legacy value**: for a claim `oneSite` accepts on a packed source, the
terms' span sums on any cell reading holding the packed words at row base `base` are, in `K`, the value
`readLogical` reads, and `readLogical` succeeds. -/
theorem site_termSum (g : SourceLayout) (v : SourceWords) (packed : List Fp) (hpk : packSource g v = some packed)
    (base : ℕ) (y : ℕ → K)
    (hy : ∀ φ < g.capacity, y (base * g.width + φ) = algebraMap GF K (packed.getD φ Fp.zero).toGF)
    {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2} (h : oneSite g z = some (o, ts, x)) :
    ∃ r, readLogical g v z = some r ∧ r.Canon ∧
      ((rawTerms base ts).map (termSum U g.width y)).sum = r.toK U := by
  obtain ⟨data, re, im, tss, col, hparts, hmap, rfl, -, -, hord, hre, him, hfit, hil, hrl, hrc, hip, hic, -⟩ :=
    oneSite_facts g h
  obtain ⟨-, -, hpl, -, h64⟩ := packSource_ok hpk
  obtain ⟨hd1, hd2⟩ := data_termSum U hU g v packed hpk base y hy data tss hmap
  have ho : o < v.pairs.length := by rw [hpl]; exact hord
  obtain ⟨hrR, hrV⟩ := mask_partVal U hU g v re (2 * o) col _ hre hfit hrl hrc h64
    (fun c' hc' => mask_even o c' hc' ho)
  obtain ⟨hiR, hiV⟩ := mask_partVal U hU g v im (2 * o + 1) col _ him (by rw [hil]; exact hfit)
    (by rw [hip, hil]; exact hrl) (by rw [hip]; exact hrc) h64 (fun c' hc' => mask_odd o c' hc' ho)
  have hread : ∀ p ∈ z.parts, Readable g v p := by
    rw [hparts]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hd2 p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hrR
      · exact hiR
  refine ⟨_, readLogical_eq g v z hread, foldlAdd_canon _ _ Fp2.canon_zero, ?_⟩
  rw [foldl_add_toK U _ _ Fp2.canon_zero (fun a ha => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
      exact Fp2.canon_mul _ _), Fp2.toK_zero U, zero_add]
  have hsum : ((z.parts.map (partVal g v)).map (Fp2.toK U)).sum =
      (data.map fun p => (partVal g v p).toK U).sum + ((partVal g v re).toK U + (partVal g v im).toK U) := by
    rw [hparts]
    simp [List.map_append]
    rfl
  have hm2 : ((rawTerms base [termOf g (g.messageWords + 2 * o) 0 re.coef none,
      termOf g (g.messageWords + 2 * o + 1) 0 im.coef none]).map (termSum U g.width y)).sum =
      re.coef.toK U * y (base * g.width + (g.messageWords + 2 * o)) +
        im.coef.toK U * y (base * g.width + (g.messageWords + 2 * o + 1)) := by
    simp only [rawTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [mask_termSum U g base _ re.coef y, mask_termSum U g base _ im.coef y]
  have hused : g.messageWords + 2 * o + 1 < g.capacity := by
    have := jcUsed_le_cap g
    unfold SourceLayout.used at this
    omega
  rw [hsum, rawTerms_append, List.map_append, List.sum_append, hd1, hm2, hy _ (by omega), hy _ hused,
    (packed_pair hpk o ho).1, (packed_pair hpk o ho).2, hrV, hiV]

include hU in
/-- **The packed dot product of a site claim is its legacy value** (in the field words): on a shape of the source's
width holding the packed words at row base `base`, `initialWeights` of the claim's unit-draw terms succeeds and its
dot product with the data is the value `readLogical` reads. -/
theorem site_dot (s : ZK60.B6b.TowerExec.Shp) (g : SourceLayout) (v : SourceWords) (packed : List Fp)
    (hpk : packSource g v = some packed) (base : ℕ) (D : List Fp2) (hD : D.length = s.rows * s.width)
    (hW : s.width = g.width) (hrows : base + g.rows ≤ s.rows)
    (hDat : ∀ φ < g.capacity, D.getD (base * g.width + φ) Fp2.zero = Fp2.fromBase (packed.getD φ Fp.zero))
    {z : Block.ZClaim} {o : ℕ} {ts : List TermJ} {x : Fp2} (h : oneSite g z = some (o, ts, x)) :
    ∃ w r, ProverTower.initialWeights s (claimTerms base Fp2.one ts) = some w ∧ readLogical g v z = some r ∧
      ZK60.B6b.TowerExec.dot w D = r := by
  have hb : ∀ t ∈ claimTerms base Fp2.one ts, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width := by
    intro t ht
    unfold claimTerms at ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1, h2, -⟩ := site_terms_ok g h m hm
    exact ⟨by dsimp only; omega, by dsimp only; rw [hW]; exact h2⟩
  obtain ⟨w, hw⟩ := initialWeights_some s _ hb
  have hts : ∀ t ∈ claimTerms base Fp2.one ts, t.2.2.2.2.Canon := by
    intro t ht
    unfold claimTerms at ht
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
    exact Fp2.canon_mul _ _
  obtain ⟨hwl, -, hdk⟩ := ZK60.Lib.SegmentRun.JHonest.TowerDense.dotK_initialWeights U s _ w hw hts
    (fun n => (D.getD n Fp2.zero).toK U)
  have hy : ∀ φ < g.capacity, (fun n => (D.getD n Fp2.zero).toK U) (base * g.width + φ) =
      algebraMap GF K (packed.getD φ Fp.zero).toGF := by
    intro φ hφ
    show (D.getD _ Fp2.zero).toK U = _
    rw [hDat φ hφ, Fp2.toK_fromBase]
  obtain ⟨r, hr, hrc, hsum⟩ := site_termSum U hU g v packed hpk base (fun n => (D.getD n Fp2.zero).toK U) hy h
  refine ⟨w, r, hw, hr, ?_⟩
  obtain ⟨hdot, hdc⟩ := ZK60.B6b.TowerExec.toK_dot U hU w D (by rw [hwl, hD])
  apply Fp2.toK_injective U hU hdc hrc
  have hmap : (claimTerms base Fp2.one ts).map (termSum U s.width (fun n => (D.getD n Fp2.zero).toK U)) =
      (rawTerms base ts).map (termSum U g.width (fun n => (D.getD n Fp2.zero).toK U)) := by
    rw [claimTerms_one, List.map_map, hW]
    exact List.map_congr_left fun t _ => termSum_scaleOne U hU g.width _ t
  rw [hdot, ← hsum, ← hmap, ← hdk]
  rfl

end K2

/-! ## Non-vacuity -/

/-- Witness: the cube indicator over `[1, 1 + n)` inside `range 4`, at `n = 2`, sums to `2` (by `sum_cube`); failure
control: over the cube `[1, 2)` it sums to `1`, not `2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := (∑ φ ∈ range 4, (if 1 ≤ φ ∧ φ < 1 + n then (1 : ℚ) else 0) * 1) = 2 ∧
    (∑ φ ∈ range 4, (if 1 ≤ φ ∧ φ < 1 + 1 then (1 : ℚ) else 0) * 1) ≠ 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 : ℕ), rfl, ?_, ?_⟩
  · exact (sum_cube 4 1 2 (by norm_num) (fun _ => (1 : ℚ)) (fun _ => 1)).trans (by norm_num)
  · rw [(sum_cube 4 1 1 (by norm_num) (fun _ => (1 : ℚ)) (fun _ => 1) : _)]
    norm_num

end ZK60.Lib.SegmentRun.JHonest.BlkDotJ
