/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L5: **a later rung's outgoing
weights ARE the model's next claim** (`LaterRung.nextVal` of `binLaterRung` at the incoming batch's table), read in
`K`: the algebra of `hW` (`LaterRung.rung_hand`/`base_hand`), J5's open item, on the generic lemmas of
`LaterWeights.lean`.

**What is proved.**
* `encLin_coefForm`: the coefficient-form RS encoder (`ExecOpeningCode.lean`) at a point is `encCo` (message
  coefficients, then pads times `zⁿ − 1`);
* `uPre_congr`, `eqP_congr`: the mask prefix and the row weight read only the first coordinates;
* `fin_batchWt`: the model's folded-coefficient functional `fin` at a batch's table is `Σ_{r<rows} Σ_{i<width}
  eqP ρ k r · w[r·width + i] · x(colOf i)` (rows read by `rowBits`);
* `batchClaim_dotK`: a batch's claim is `dotK` of its weights on the row-major cell reading;
* **`nextVal_exec`**: for a later rung that accepted (`generatorWeights … = some w`, coefficients the incoming
  weights `padded` and folded at the drawn points `xs`), the outgoing weights' claim on the cells `y` is the model's
  `nextVal ε ρ Y J β` of `binLaterRung enc e k (batchWt U b (rowBits k) colOf) uw src upart`, given the reading's
  links: the draws read in `K` are the model's (`sc ↦ β none`, `eps ↦ ε`, the points `↦ ρ`, the pairs' `(a, u) ↦ β`
  in `batOrder`), the message `Y` reads `y` (`src Y (colOf i) = y i` on the data cells, `uw (upart Y) j = y (W+P+j)`
  on U's words), and the encoder at the drawn positions is the code's (`encCo`, by `encLin_coefForm` at an
  instance). Each link is a reading of the instance, not a conclusion.

Fixture (`nonVacuity`): `batchClaim_dotK` and `uPre_congr` instantiated over `GF` at one row and one column.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterStart
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWeights

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterNext

open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Circuit (GF)
open Finset Polynomial

section Enc

variable {K : Type} [Field K]

/-- **The coefficient-form encoder at a point is `encCo`**: message coefficients, then the pads times `zⁿ − 1`. -/
theorem encLin_coefForm {n P N : ℕ} (hn : 0 < n) (pts : Fin N → K) (v : Fin (n + P) → K) (j : Fin N) :
    encLin (Q := P) pts (coefForm (F := K) hn) v j = encCo (pts j) (pts j ^ n - 1) n P
      (fun i => if h : i < n then v (Fin.castAdd P ⟨i, h⟩) else 0)
      (fun l => if h : l < P then v (Fin.natAdd n ⟨l, h⟩) else 0) := by
  rw [encLin_apply, encPoly]
  simp only [coefForm, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, coefPoly_eval, encCo]
  have h1 : ∑ i ∈ range n, (if h : i < n then v (Fin.castAdd P ⟨i, h⟩) else 0) * pts j ^ i
      = ∑ i ∈ range n, pts j ^ i * (if h : i < n then v (Fin.castAdd P ⟨i, h⟩) else 0) :=
    sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ l ∈ range P, (if h : l < P then v (Fin.natAdd n ⟨l, h⟩) else 0) * pts j ^ l
      = ∑ l ∈ range P, pts j ^ l * (if h : l < P then v (Fin.natAdd n ⟨l, h⟩) else 0) :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]

/-- The mask prefix reads only U's first `1 + 2i` words and the first `i` points. -/
theorem uPre_congr (uw uw' ρ ρ' : ℕ → K) (i : ℕ) (hu : ∀ j < 1 + 2 * i, uw j = uw' j)
    (hρ : ∀ j < i, ρ j = ρ' j) : uPre uw ρ i = uPre uw' ρ' i := by
  unfold uPre
  rw [hu 0 (by omega)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [hρ j hj', hu (2 * j + 1) (by omega), hu (2 * j + 2) (by omega)]

/-- The row weight reads only the first `k` points. -/
theorem eqP_congr (ρ ρ' : ℕ → K) (k r : ℕ) (hρ : ∀ j < k, ρ j = ρ' j) : eqP ρ k r = eqP ρ' k r := by
  unfold eqP
  exact prod_congr rfl fun j hj => by rw [hρ j (mem_range.mp hj)]

end Enc

section Claim

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **A batch's claim is `dotK` of its weights** on the row-major cell reading `n ↦ M (n / width) (n % width)`. -/
theorem batchClaim_dotK (b : Batch) (M : ℕ → ℕ → K) (hl : b.weights.length = b.rows * b.width) :
    batchClaim U b M = dotK U b.weights (fun n => M (n / b.width) (n % b.width)) := by
  unfold batchClaim dotK
  rw [hl]
  rcases Nat.eq_zero_or_pos b.width with hw | hw
  · simp [hw]
  · have key : ∀ R, ∑ r ∈ range R, ∑ c ∈ range b.width, (b.weights.getD (r * b.width + c) Fp2.zero).toK U * M r c
        = ∑ n ∈ range (R * b.width), (b.weights.getD n Fp2.zero).toK U * M (n / b.width) (n % b.width) := by
      intro R
      induction R with
      | zero => simp
      | succ R ih =>
        rw [sum_range_succ, ih, Nat.add_mul, Nat.one_mul, sum_range_add]
        congr 1
        refine sum_congr rfl fun c hc => ?_
        have hc' := mem_range.mp hc
        have h1 : (R * b.width + c) / b.width = R := by
          rw [Nat.add_comm, Nat.add_mul_div_right c R hw, Nat.div_eq_of_lt hc', Nat.zero_add]
        have h2 : (R * b.width + c) % b.width = c := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
        rw [h1, h2]
    exact key b.rows

/-- **The model's folded-coefficient functional at a batch's table** (rows read by `rowBits`): `Σ_{r<rows}
Σ_{i<width} w[r·width + i]·(eqP ρ k r · x(colOf i))`. -/
theorem fin_batchWt {μ : Type} [Fintype μ] [DecidableEq μ] (b : Batch) (k : ℕ) (colOf : ℕ → μ) (ρ : ℕ → K)
    (x : μ → K) :
    ∑ c, (∑ bb : Fin k → Bool, (∏ j : Fin k, bitW (ρ j) (bb j)) * batchWt U b (rowBits k) colOf bb c) * x c
      = ∑ r ∈ range b.rows, ∑ i ∈ range b.width,
          (b.weights.getD (r * b.width + i) Fp2.zero).toK U * (eqP ρ k r * x (colOf i)) := by
  have h := batchWt_claim U b (rowBits k) colOf (fun bb c => (∏ j : Fin k, bitW (ρ j) (bb j)) * x c)
  unfold batchClaim at h
  simp only [prod_rowBits] at h
  rw [← h]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun bb _ => sum_congr rfl fun c _ => by ring

/-- **A later rung's outgoing weights are the model's next claim.** For a rung that accepted (`generatorWeights` gave
`w` on the pairs `(pos q, a q, u q)`; the coefficients are the incoming batch `b`'s weights `padded` and folded at the
drawn points `xs`), the outgoing weights' claim on the next message's cells `y` is `nextVal ε ρ Y J β` of the binary
later rung at `b`'s table (`batchWt`, rows by `rowBits k`), given the reading's links (`hρ`, `hsc`, `heps`, `ha`, `hu`:
the draws; `hsrc`, `huw`: the message `Y` reads `y`; `hencS`, `hencU`: the encoder at the drawn positions, the code's
`encCo`, by `encLin_coefForm` at an instance), the geometry (`hk`, `hkv`, `hrows`, `hbr`, `hbw`, `hl`, `hfit`) and
canonical inputs (`hbc`, `hac`, `hscC`). -/
theorem nextVal_exec (hU : U ^ 2 = algebraMap GF K 7) {μ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (enc : (μ → K) →ₗ[K] (ι → K)) (e k : ℕ) (b : Batch) (colOf : ℕ → μ) (uw : (μ → K) → ℕ → K)
    (src upart : (ν → K) → μ → K) (nttLog : ℕ) (s nxt : Shp) {t : ℕ} (pos : Fin t → ℕ) (aq uq : Fin t → Fp2)
    (w xs : List Fp2) (sc eps : Fp2)
    (hgw : generatorWeights nttLog s s.maskWords nxt (List.ofFn fun q => (pos q, aq q, uq q)) = some w)
    (hk : xs.length = k) (hkv : k = s.rowVars) (hrows : s.rows ≤ 2 ^ k) (hbr : b.rows = s.rows)
    (hbw : b.width = s.width) (hl : b.weights.length = s.rows * s.width) (hbc : ∀ a ∈ b.weights, a.Canon)
    (hfit : s.width + s.pads + (1 + 2 * k) ≤ nxt.rows * nxt.width) (hac : ∀ q, (aq q).Canon ∧ (uq q).Canon)
    (hscC : sc.Canon) (Y : ν → K) (y : ℕ → K) (J : Fin t → ι) (β : Option (Fin t × Bool) → K) (ε : K)
    (ρ : ℕ → K) (hρ : ∀ j < k, (xs.getD j Fp2.zero).toK U = ρ j) (hsc : sc.toK U = β none)
    (heps : eps.toK U = ε) (ha : ∀ q, (aq q).toK U = β (some (q, false)))
    (hu : ∀ q, (uq q).toK U = β (some (q, true))) (hsrc : ∀ i < s.width, src Y (colOf i) = y i)
    (huw : ∀ j < 1 + 2 * k, uw (upart Y) j = y (s.width + s.pads + j))
    (hencS : ∀ q, enc (src Y) (J q) = encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
      (divK s.width (evalPt s.codeLog (pos q))) s.width s.pads y (fun j => y (s.width + j)))
    (hencU : ∀ q, enc (upart Y) (J q) = encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
      (divK s.width (evalPt s.codeLog (pos q))) s.maskWords s.pads (fun i => y (s.width + s.pads + i))
      (fun j => y (s.width + s.pads + s.maskWords + j))) :
    dotK U (laterWeights s w (xs.foldl shrink (padded s b.weights)) xs sc eps) y
      = (binLaterRung enc e k (batchWt U b (rowBits k) colOf) uw src upart).nextVal ε ρ Y J β := by
  have hpc : ∀ p ∈ List.ofFn (fun q => (pos q, aq q, uq q)), p.2.1.Canon ∧ p.2.2.Canon := by
    intro p hp
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp
    exact hac q
  obtain ⟨hwl, hwc, hwd⟩ := dotK_generatorWeights U nttLog s s.maskWords nxt _ w hgw hpc
  obtain ⟨hcl, -, hcv⟩ := coeff_padded_toK U hU s b.weights xs (hk.trans hkv) hl (hkv ▸ hrows) hbc
  have hC : dotK U (xs.foldl shrink (padded s b.weights)) y = ∑ r ∈ range s.rows, ∑ i ∈ range s.width,
      (b.weights.getD (r * s.width + i) Fp2.zero).toK U * (eqP ρ k r * src Y (colOf i)) := by
    unfold dotK
    rw [hcl]
    calc ∑ n ∈ range s.width, ((xs.foldl shrink (padded s b.weights)).getD n Fp2.zero).toK U * y n
        = ∑ i ∈ range s.width, ∑ r ∈ range s.rows,
            (b.weights.getD (r * s.width + i) Fp2.zero).toK U * (eqP ρ k r * src Y (colOf i)) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          rw [hcv i hi', sum_mul, hsrc i hi']
          refine sum_congr rfl fun r _ => ?_
          rw [hk, eqP_congr (fun j => (xs.getD j Fp2.zero).toK U) ρ k r (fun j hj => hρ j hj)]
          ring
      _ = _ := sum_comm
  have hUp : uPre (fun j => y (s.width + s.pads + j)) (fun j => (xs.getD j Fp2.zero).toK U) xs.length
      = uPre (uw (upart Y)) ρ k := by
    rw [hk]
    exact uPre_congr _ _ _ _ k (fun j hj => (huw j hj).symm) hρ
  have hP : ∀ q : Fin t, (aq q).toK U * encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
        (divK s.width (evalPt s.codeLog (pos q))) s.width s.pads y (fun j => y (s.width + j))
      + (uq q).toK U * encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
        (divK s.width (evalPt s.codeLog (pos q))) s.maskWords s.pads (fun i => y (s.width + s.pads + i))
        (fun j => y (s.width + s.pads + s.maskWords + j))
      = β (some (q, false)) * enc (src Y) (J q) + β (some (q, true)) * enc (upart Y) (J q) := fun q => by
    rw [hencS q, hencU q, ha q, hu q]
  rw [dotK_laterWeights U hU s w _ xs sc eps hwc (by rw [hcl, hwl]; omega) (by rw [hwl, hk]; omega) hscC y, hwd y,
    hC, hUp, hsc, heps, List.map_ofFn, List.sum_ofFn]
  show _ = β none * (ε * (∑ c, (∑ bb : Fin k → Bool, (∏ j : Fin k, bitW (ρ j) (bb j))
      * batchWt U b (rowBits k) colOf bb c) * src Y c) + uPre (uw (upart Y)) ρ k)
    + ∑ q, (β (some (q, false)) * enc (src Y) (J q) + β (some (q, true)) * enc (upart Y) (J q))
  rw [fin_batchWt, hbr, hbw, ← sum_congr rfl fun q _ => hP q]
  simp only [Function.comp_apply]
  ring

end Claim

/-! ## Fixtures -/

/-- A one-row, one-column batch's claim is `dotK` of its weights (`batchClaim_dotK` instantiated). -/
theorem batchClaim_fix (tr : Tr) :
    batchClaim (1 : GF) ⟨1, 1, [Fp2.one], Fp2.zero, tr, false⟩ (fun _ _ => 1)
      = dotK (1 : GF) [Fp2.one] (fun _ => 1) :=
  batchClaim_dotK (1 : GF) ⟨1, 1, [Fp2.one], Fp2.zero, tr, false⟩ (fun _ _ => 1) rfl

/-- The component's non-vacuity (gate convention): over `GF`, at a one-row, one-column batch with weight `1`,
`batchClaim_dotK`'s premise holds and both sides equal `1` (`LaterWeights.dotK_fix`); `uPre_congr` at `i = 0` equates
two U readings that agree on word `0` only and differ on word `1`. The module proves identities, no probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ tr : Tr, (⟨1, 1, [Fp2.one], Fp2.zero, tr, false⟩ : Batch).weights.length = 1 * 1
  honestAccepts _ := (∀ tr : Tr, batchClaim (1 : GF) ⟨1, 1, [Fp2.one], Fp2.zero, tr, false⟩ (fun _ _ => 1) = 1)
    ∧ uPre (fun j => if j = 0 then (1 : GF) else 0) (fun _ => 0) 0 = uPre (fun j => if j = 1 then (5 : GF) else 1)
      (fun _ => 0) 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun _ => rfl, fun tr => (batchClaim_fix tr).trans dotK_fix,
    uPre_congr _ _ _ _ 0 (fun j hj => by simp [show j = 0 by omega]) (fun j hj => absurd hj (Nat.not_lt_zero j))⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterNext
