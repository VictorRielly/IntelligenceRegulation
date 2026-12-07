/-
Honest completeness of the B6b tower, part 4: a later rung's outgoing claim is true, read in `K`.

A later rung (`replay`) hands the next rung the weights `laterWeights s w coeff' ρ sc ε` (the generator weights `w` of
the batching pairs, plus `sc·ε` times the folded incoming coefficients, plus `sc·uPre` on U's words) and the target
`tg = sc·S + Σ_q (a_q·fs_q + u_q·uv_q)` (`draws`). The honest next message is the switch's carry, `data' ++ pads' ++
u ++ unused`: the folded data and pads, the whole old U, then the fresh words. Here, in every `K` with `U² = 7`:

* `encCo_sum`, `encCo_congrL`, `encCo_tail`: the coefficient-form encoder is linear in its coefficients, reads only its
  first `m` and `P`, and a zero message tail can be dropped;
* `rowOf_getD`, `uMsg_getD`, `drop_getD`: the honest rows and U's message lane, read word by word;
* `rows_code`: the row-weighted sum of the rows' codewords at a position is the codeword of the row-weighted rows;
* `u_code`: U's codeword (its message lane zero past the mask words) is the encoder on the mask words;
* `sum_zip_gens`: the batched sum over the opened columns, rewritten over the batching pairs;
* **`later_next_K`**: on the honest opened columns (`extColumn_genTarget`'s readings) and the fold's final sum
  (`TowerFoldEnd.proveMaskedFold_end`), the outgoing weights' claim on the honest next message equals `tg`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerColumn
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHw

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerLaterK

open Finset
open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.B6b (uPre)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr)

/-! ## 1. The encoder's linear algebra -/

section Enc

variable {K : Type} [Field K]

/-- The encoder is linear in its coefficients. -/
theorem encCo_sum (z dz : K) (m P R : ℕ) (e : ℕ → K) (c pd : ℕ → ℕ → K) :
    ∑ r ∈ range R, e r * encCo z dz m P (c r) (pd r) =
      encCo z dz m P (fun i => ∑ r ∈ range R, e r * c r i) (fun j => ∑ r ∈ range R, e r * pd r j) := by
  unfold encCo
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => by ring

/-- The encoder reads only its first `m` message and `P` pad coefficients. -/
theorem encCo_congrL (z dz : K) (m P : ℕ) (c c' pd pd' : ℕ → K) (hc : ∀ i < m, c i = c' i)
    (hp : ∀ j < P, pd j = pd' j) : encCo z dz m P c pd = encCo z dz m P c' pd' := by
  unfold encCo
  congr 1
  · exact sum_congr rfl fun i hi => by rw [hc i (mem_range.mp hi)]
  · congr 1
    exact sum_congr rfl fun j hj => by rw [hp j (mem_range.mp hj)]

/-- A zero message tail can be dropped. -/
theorem encCo_tail (z dz : K) (mw m P : ℕ) (c pd : ℕ → K) (hmw : mw ≤ m)
    (hc : ∀ i, mw ≤ i → i < m → c i = 0) : encCo z dz m P c pd = encCo z dz mw P c pd := by
  unfold encCo
  rw [← sum_range_add_sum_Ico _ hmw]
  have hz : ∑ i ∈ Ico mw m, z ^ i * c i = 0 :=
    sum_eq_zero fun i hi => by rw [hc i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2, mul_zero]
  rw [hz, add_zero]

end Enc

/-! ## 2. Honest rows and U's message lane, word by word -/

theorem rowOf_getD (v : List Fp2) (w r i : ℕ) (hi : i < w) :
    (rowOf v w r).getD i Fp2.zero = v.getD (r * w + i) Fp2.zero := by
  unfold rowOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem drop_getD (u : List Fp2) (mw j : ℕ) : (u.drop mw).getD j Fp2.zero = u.getD (mw + j) Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem uMsg_getD (s : Shp) (mw : ℕ) (u : List Fp2) (i : ℕ) :
    (uMsg s mw u).getD i Fp2.zero = if i < mw then u.getD i Fp2.zero else Fp2.zero := by
  unfold uMsg
  rw [getD_append_zeros]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega)]
    rfl

/-! ## 3. The opened columns' readings as encoder values -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **Rows**: the row-weighted sum of the rows' codewords at a position is the encoder of the row-weighted rows. -/
theorem rows_code (s : Shp) (D Pd : List Fp2) (ρ : ℕ → K) (k q : ℕ) (hn : s.width < 2 ^ 64) (c pd : ℕ → K)
    (hc : ∀ i < s.width, c i = ∑ r ∈ range s.rows, eqP ρ k r * (D.getD (r * s.width + i) Fp2.zero).toK U)
    (hp : ∀ j < s.pads, pd j = ∑ r ∈ range s.rows, eqP ρ k r * (Pd.getD (r * s.pads + j) Fp2.zero).toK U) :
    ∑ r ∈ range s.rows, eqP ρ k r * codeK U s q (rowOf D s.width r) (rowOf Pd s.pads r) =
      encCo (algebraMap GF K (evalPt s.codeLog q).toGF) (divK s.width (evalPt s.codeLog q)) s.width s.pads c pd := by
  unfold codeK pointK
  rw [encCo_sum _ _ _ _ _ (fun r => eqP ρ k r) (fun r i => ((rowOf D s.width r).getD i Fp2.zero).toK U)
    (fun r j => ((rowOf Pd s.pads r).getD j Fp2.zero).toK U), divK_eq _ _ hn]
  apply encCo_congrL
  · intro i hi
    rw [hc i hi]
    exact sum_congr rfl fun r _ => by rw [rowOf_getD D _ _ _ hi]
  · intro j hj
    rw [hp j hj]
    exact sum_congr rfl fun r _ => by rw [rowOf_getD Pd _ _ _ hj]

/-- **U**: U's codeword (message lane `uMsg`, pads the words past `mw`) is the encoder on the `mw` mask words. -/
theorem u_code (s : Shp) (u : List Fp2) (mw q : ℕ) (hmw : mw ≤ s.width) (hn : s.width < 2 ^ 64) (c pd : ℕ → K)
    (hc : ∀ i < mw, c i = (u.getD i Fp2.zero).toK U) (hp : ∀ j < s.pads, pd j = (u.getD (mw + j) Fp2.zero).toK U) :
    codeK U s q (uMsg s mw u) (u.drop mw) =
      encCo (algebraMap GF K (evalPt s.codeLog q).toGF) (divK s.width (evalPt s.codeLog q)) mw s.pads c pd := by
  unfold codeK pointK
  rw [divK_eq _ _ hn, encCo_tail _ _ mw s.width _ _ _ hmw (fun i h1 _ => by
    rw [uMsg_getD, if_neg (by omega), Fp2.toK_zero U])]
  apply encCo_congrL
  · intro i hi
    rw [hc i hi, uMsg_getD, if_pos hi]
  · intro j hj
    rw [hp j hj, drop_getD]

/-- The batched sum over the opened columns, over the batching pairs (`draws` keeps the positions). -/
theorem sum_zip_gens (A B : ℕ → K) : ∀ (gens pairs : List (ℕ × Fp2 × Fp2)), pairs.map Prod.fst = gens.map Prod.fst →
    (∀ g ∈ gens, g.2.1.toK U = A g.1 ∧ g.2.2.toK U = B g.1) →
    ((List.zip gens pairs).map fun x => x.2.2.1.toK U * x.1.2.1.toK U + x.2.2.2.toK U * x.1.2.2.toK U).sum
      = (pairs.map fun p => p.2.1.toK U * A p.1 + p.2.2.toK U * B p.1).sum
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | g :: gs, p :: ps, h, hg => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ha, hb⟩ := hg g List.mem_cons_self
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      sum_zip_gens A B gs ps h2 (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))]
    dsimp only
    rw [ha, hb, h1]

/-! ## 4. The outgoing claim is true -/

/-- **A later rung's outgoing claim on the honest next message is its target**, in `K`. The next message is the
switch's carry `data' ++ pads' ++ u ++ unused` (the folded data and pads at the fold point `xs`, the whole old U, the
fresh words); `S` is the fold's final sum (`ε·⟨coeff', data'⟩ + uPre`, `TowerFoldEnd.proveMaskedFold_end`), `tg` the
`draws` target (`draws_target_toK`), the opened columns read as `extColumn_genTarget` reads them. -/
theorem later_next_K (hU : U ^ 2 = algebraMap GF K 7) (s nxt : Shp) (nttLog : ℕ)
    (D Pd u W xs unused w : List Fp2) (pairs gens : List (ℕ × Fp2 × Fp2)) (sc eps S tg : Fp2)
    (hdl : D.length = s.rows * s.width) (hpl : Pd.length = s.rows * s.pads)
    (hul : u.length = s.maskWords + s.pads) (hWl : W.length = s.rows * s.width)
    (hDc : ∀ x ∈ D, x.Canon) (hPc : ∀ x ∈ Pd, x.Canon) (hWc : ∀ x ∈ W, x.Canon)
    (hxs : xs.length = s.rowVars) (hrows : s.rows ≤ 2 ^ s.rowVars)
    (hmw : s.maskWords ≤ s.width) (hn : s.width < 2 ^ 64)
    (hS : S.toK U = eps.toK U * (dot (xs.foldl shrink (padded s W)) (xs.foldl shrink (padded s D))).toK U
      + uPre (fun j => (u.getD j Fp2.zero).toK U) (fun j => (xs.getD j Fp2.zero).toK U) xs.length)
    (hw : generatorWeights nttLog s s.maskWords nxt pairs = some w)
    (hpc : ∀ p ∈ pairs, p.2.1.Canon ∧ p.2.2.Canon) (hsc : sc.Canon)
    (hfst : pairs.map Prod.fst = gens.map Prod.fst)
    (hgens : ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range s.rows,
        eqP (fun j => (xs.getD j Fp2.zero).toK U) xs.length r * codeK U s g.1 (rowOf D s.width r) (rowOf Pd s.pads r)
      ∧ g.2.2.toK U = codeK U s g.1 (uMsg s s.maskWords u) (u.drop s.maskWords))
    (htg : tg.toK U = sc.toK U * S.toK U
      + ((List.zip gens pairs).map fun x => x.2.2.1.toK U * x.1.2.1.toK U + x.2.2.2.toK U * x.1.2.2.toK U).sum) :
    dotK U (laterWeights s w (xs.foldl shrink (padded s W)) xs sc eps)
      (fun i => ((xs.foldl shrink (padded s D)
        ++ xs.foldl shrink (Pd ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero)
        ++ u ++ unused).getD i Fp2.zero).toK U) = tg.toK U := by
  obtain ⟨hfdl, -, hfdv⟩ := coeff_padded_toK U hU s D xs hxs hdl hrows hDc
  obtain ⟨hcfl, -, -⟩ := coeff_padded_toK U hU s W xs hxs hWl hrows hWc
  have hpe : Pd ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero =
      padded { s with width := s.pads } Pd := by
    show _ = Pd ++ List.replicate (2 ^ s.rowVars * s.pads - s.rows * s.pads) Fp2.zero
    rw [Nat.sub_mul]
  obtain ⟨hfpl, -, hfpv⟩ := coeff_padded_toK U hU { s with width := s.pads } Pd xs hxs hpl hrows hPc
  rw [← hpe] at hfpl hfpv
  set fd := xs.foldl shrink (padded s D) with hfd
  set fpd := xs.foldl shrink (Pd ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero) with hfpd
  set cf := xs.foldl shrink (padded s W) with hcf
  set y : ℕ → K := fun i => ((fd ++ fpd ++ u ++ unused).getD i Fp2.zero).toK U with hy
  have hfpl' : fpd.length = s.pads := hfpl
  have hY1 : ∀ i < s.width, y i = (fd.getD i Fp2.zero).toK U := fun i hi => by
    show ((fd ++ fpd ++ u ++ unused).getD i Fp2.zero).toK U = _
    rw [List.append_assoc, List.append_assoc, getD_append_left' _ _ _ (by rw [hfdl]; exact hi)]
  have hY2 : ∀ j < s.pads, y (s.width + j) = (fpd.getD j Fp2.zero).toK U := fun j hj => by
    show ((fd ++ fpd ++ u ++ unused).getD (s.width + j) Fp2.zero).toK U = _
    rw [List.append_assoc, List.append_assoc, ← hfdl, getD_append_right',
      getD_append_left' _ _ _ (by rw [hfpl']; exact hj)]
  have hY3 : ∀ j < s.maskWords + s.pads, y (s.width + s.pads + j) = (u.getD j Fp2.zero).toK U := fun j hj => by
    show ((fd ++ fpd ++ u ++ unused).getD (s.width + s.pads + j) Fp2.zero).toK U = _
    rw [List.append_assoc, List.append_assoc, show s.width + s.pads + j = fd.length + (fpd.length + j) by omega,
      getD_append_right', getD_append_right', getD_append_left' _ _ _ (by rw [hul]; exact hj)]
  obtain ⟨hwl, hwc, hwv⟩ := dotK_generatorWeights U nttLog s s.maskWords nxt pairs w hw hpc
  have hfit : s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width := by
    unfold generatorWeights at hw
    dsimp only at hw
    split_ifs at hw with hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.1.2
  have hmw' : s.maskWords = 1 + 2 * xs.length := by rw [hxs]; rfl
  rw [dotK_laterWeights U hU s w cf xs sc eps hwc (by rw [hcfl, hwl]; omega) (by rw [hwl, ← hmw']; omega) hsc y,
    hwv y]
  have hdot : dotK U cf y = (dot cf fd).toK U := by
    rw [(ZK60.B6b.TowerExec.toK_dot U hU cf fd (by rw [hcfl, hfdl])).1]
    unfold dotK
    exact sum_congr rfl fun i hi => by rw [hY1 i (by rw [← hcfl]; exact mem_range.mp hi)]
  have hup : uPre (fun j => y (s.width + s.pads + j)) (fun j => (xs.getD j Fp2.zero).toK U) xs.length =
      uPre (fun j => (u.getD j Fp2.zero).toK U) (fun j => (xs.getD j Fp2.zero).toK U) xs.length :=
    uPre_congr _ _ _ _ _ (fun j hj => hY3 j (by omega)) (fun _ _ => rfl)
  have hgen : ∀ g ∈ gens,
      g.2.1.toK U = encCo (algebraMap GF K (evalPt s.codeLog g.1).toGF) (divK s.width (evalPt s.codeLog g.1))
        s.width s.pads y (fun j => y (s.width + j)) ∧
      g.2.2.toK U = encCo (algebraMap GF K (evalPt s.codeLog g.1).toGF) (divK s.width (evalPt s.codeLog g.1))
        s.maskWords s.pads (fun i => y (s.width + s.pads + i)) (fun j => y (s.width + s.pads + s.maskWords + j)) := by
    intro g hg
    obtain ⟨h1, h2⟩ := hgens g hg
    refine ⟨h1.trans (rows_code U s D Pd _ xs.length g.1 hn y (fun j => y (s.width + j)) ?_ ?_),
      h2.trans (u_code U s u s.maskWords g.1 hmw hn _ _ ?_ ?_)⟩
    · intro i hi
      rw [hY1 i hi]
      exact hfdv i hi
    · intro j hj
      rw [hY2 j hj]
      exact hfpv j hj
    · intro i hi
      exact hY3 i (by omega)
    · intro j hj
      rw [show s.width + s.pads + s.maskWords + j = s.width + s.pads + (s.maskWords + j) by omega]
      exact hY3 _ (by omega)
  have hsum := sum_zip_gens U
    (fun q => encCo (algebraMap GF K (evalPt s.codeLog q).toGF) (divK s.width (evalPt s.codeLog q))
        s.width s.pads y (fun j => y (s.width + j)))
    (fun q => encCo (algebraMap GF K (evalPt s.codeLog q).toGF) (divK s.width (evalPt s.codeLog q))
        s.maskWords s.pads (fun i => y (s.width + s.pads + i)) (fun j => y (s.width + s.pads + s.maskWords + j)))
    gens pairs hfst hgen
  rw [htg, hsum, hdot, hup, hS]
  ring

end K

/-! ## 5. Non-vacuity: U's message lane at a concrete list, and a dropped zero tail over `GF` -/

private def tlU : List Fp2 := [Fp2.one, Fp2.one, Fp2.one]
private def tlS : Shp := ⟨.w2, 2, 4, 1, 1, 3⟩

theorem uMsg_fixture : (uMsg tlS 2 tlU).getD 1 Fp2.zero = Fp2.one ∧ (uMsg tlS 2 tlU).getD 3 Fp2.zero = Fp2.zero :=
  ⟨by rw [uMsg_getD, if_pos (by decide)]; rfl, by rw [uMsg_getD, if_neg (by decide)]⟩

theorem encCo_fixture :
    encCo (2 : GF) 0 2 1 (fun i => if i < 1 then 1 else 0) (fun _ => 0)
      = encCo (2 : GF) 0 1 1 (fun i => if i < 1 then 1 else 0) (fun _ => 0) :=
  encCo_tail _ _ 1 2 1 _ _ (by decide) (fun i h1 _ => if_neg (by omega))

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (2 : ℕ) ≤ tlU.length ∧ (1 : ℕ) ≤ 2
  honestAccepts _ := (uMsg tlS 2 tlU).getD 1 Fp2.zero = Fp2.one ∧ (uMsg tlS 2 tlU).getD 3 Fp2.zero = Fp2.zero ∧
    encCo (2 : GF) 0 2 1 (fun i => if i < 1 then 1 else 0) (fun _ => 0)
      = encCo (2 : GF) 0 1 1 (fun i => if i < 1 then 1 else 0) (fun _ => 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide⟩, uMsg_fixture.1, uMsg_fixture.2, encCo_fixture⟩

end ZK60.Lib.SegmentRun.JHonest.TowerLaterK
