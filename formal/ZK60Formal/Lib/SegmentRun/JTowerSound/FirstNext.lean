/-
D102 step 7, lane J7 tower soundness, record item 2 (c) weights side, second part (session 20): **the first rung's
outgoing weights ARE the model's next claim** at the claim terms' table, the first-rung analogue of the later lane's
`LaterNext.nextVal_exec`.

The first rung's BAT adds the claim terms `ts` (row, column, span log, point, amount), each scaled by
`sc·eps·eq(point, row)`, on the data words (`FirstW.dotK_firstW`). Its model table is the terms' table:

* `tWt1 m` (one term's table: at row `rowBits kr row` and column `colOf j`, `j < width`, the term's contribution at
  `j`), `termWt ts` (the sum over the terms); **`fin_tWt1`** (the model's folded functional `fin` at one term's table
  is `Σ_{j<width} eqP(ρ, kr, row)·contribution_j·x(colOf j)`);
* `termAmt_amtF_toK` (the scaled term's contribution in `K` is `sc·eps·eq(point, row)` times the term's own);
* **`terms_fin`** (the scaled terms' part of `dotK (firstW ..) y` is `sc·eps·fin ρ (src Y)` at `termWt ts`, given the
  point read in `K` (`hk`, `hρ`, canonical point) and the message reading `hsrc`);
* **`nextVal_first`**: for a first rung that accepted (`generatorWeights` gave `w` on the pairs `(pos q, a q, u q)`),
  `dotK (firstW src w ts sc eps point) y` IS `nextVal ε ρ Y J β` of `binLaterRung enc e kr (termWt ts) uw src upart`,
  given the reading's links (the same as `nextVal_exec`'s: draws `hρ`, `hsc`, `heps`, `ha`, `hu`; message `hsrc`,
  `huw`; encoder at the positions `hencS`, `hencU`), geometry `hk`, `hfit` and canonical inputs. Each link is a
  reading of the instance, not a conclusion. That J's first-rung table `firstBatch C θ` is `termWt` of the claim batch's
  terms is the instance's table identity (next piece).

Witness `nonVacuity`: one term's table at one row bit and one column is its contribution at the matching cell and zero
elsewhere. The module proves identities, no probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstW
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterNext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstNext

open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec (termAmt addTerms WTerm Shp eqW maskTargetAdd generatorWeights evalPt toK_zero)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr eqP_congr)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW
open ZK60.Circuit (GF)
open Finset

section Tab

variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable {μ : Type} [Fintype μ] [DecidableEq μ]

/-- **One term's table**: at row `rowBits kr row` and column `colOf j` (`j < width`), the term's contribution at `j`. -/
noncomputable def tWt1 (kr width : ℕ) (colOf : ℕ → μ) (m : WTerm) : (Fin kr → Bool) → μ → K :=
  fun b c => ∑ j ∈ range width, if rowBits kr m.1 = b ∧ colOf j = c then (termAmt j m).toK U else 0

/-- **The claim terms' table**: the sum of the terms' tables. -/
noncomputable def termWt (kr width : ℕ) (colOf : ℕ → μ) (ts : List WTerm) : (Fin kr → Bool) → μ → K :=
  (ts.map (tWt1 U kr width colOf)).sum

theorem termWt_nil (kr width : ℕ) (colOf : ℕ → μ) : termWt U kr width colOf [] = 0 := rfl

theorem termWt_cons (kr width : ℕ) (colOf : ℕ → μ) (m : WTerm) (ts : List WTerm) :
    termWt U kr width colOf (m :: ts) = tWt1 U kr width colOf m + termWt U kr width colOf ts := by
  simp [termWt]

/-- **The model's folded functional at one term's table.** -/
theorem fin_tWt1 (kr width : ℕ) (colOf : ℕ → μ) (m : WTerm) (ρ : ℕ → K) (x : μ → K) :
    ∑ c, (∑ b : Fin kr → Bool, (∏ i : Fin kr, bitW (ρ i) (b i)) * tWt1 U kr width colOf m b c) * x c
      = ∑ j ∈ range width, eqP ρ kr m.1 * (termAmt j m).toK U * x (colOf j) := by
  unfold tWt1
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine (sum_congr rfl fun c _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_eq_single (rowBits kr m.1) (fun b _ hb => sum_eq_zero fun c _ => by simp [Ne.symm hb])
    (fun h => absurd (mem_univ _) h)]
  simp only [ite_true, sum_ite_eq, mem_univ, prod_rowBits]

/-- The scaled term's contribution in `K` is `sc·eps·eq(point, row)` times the term's own. -/
theorem termAmt_amtF_toK (hU : U ^ 2 = algebraMap GF K 7) (sc eps : Fp2) (point : List Fp2) (j : ℕ) (m : WTerm) :
    (termAmt j (amtF sc eps point m)).toK U
      = sc.toK U * eps.toK U * (eqW point m.1).toK U * (termAmt j m).toK U := by
  obtain ⟨r, c, lg, opt, a⟩ := m
  unfold termAmt amtF
  dsimp only
  split_ifs
  · rcases opt with _ | pt
    · dsimp only
      rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      ring
    · dsimp only
      rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      ring
  · rw [toK_zero, mul_zero]

/-- **The scaled terms' part is `sc·eps·fin`** at the terms' table. -/
theorem terms_fin (hU : U ^ 2 = algebraMap GF K 7) (kr width : ℕ) (colOf : ℕ → μ) (sc eps : Fp2) (point : List Fp2)
    (hp : ∀ x ∈ point, x.Canon) (hk : point.length = kr) (ρ : ℕ → K)
    (hρ : ∀ j < kr, (point.getD j Fp2.zero).toK U = ρ j) (x : μ → K) (y : ℕ → K)
    (hsrc : ∀ i < width, x (colOf i) = y i) :
    ∀ ts : List WTerm,
      ∑ j ∈ range width, ((ts.map (amtF sc eps point)).map fun m => (termAmt j m).toK U).sum * y j
        = sc.toK U * eps.toK U * ∑ c, (∑ b : Fin kr → Bool, (∏ i : Fin kr, bitW (ρ i) (b i))
          * termWt U kr width colOf ts b c) * x c
  | [] => by simp [termWt_nil]
  | m :: ts => by
    have hm : ∑ j ∈ range width, (termAmt j (amtF sc eps point m)).toK U * y j
        = sc.toK U * eps.toK U * ∑ j ∈ range width, eqP ρ kr m.1 * (termAmt j m).toK U * x (colOf j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [termAmt_amtF_toK U hU, eqW_eqP U hU point hp, hk, eqP_congr _ ρ kr m.1 hρ, hsrc j (mem_range.mp hj)]
      ring
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [terms_fin hU kr width colOf sc eps point hp hk ρ hρ x y hsrc ts, termWt_cons, hm]
    simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
    rw [fin_tWt1]

end Tab

section Next

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- **The first rung's outgoing weights are the model's next claim** at the claim terms' table (`termWt`), the
first-rung form of `LaterNext.nextVal_exec`: for a first rung that accepted (`generatorWeights` gave `w`), the
outgoing weights `firstW` on the next message's cells `y` give `nextVal ε ρ Y J β` of `binLaterRung enc e kr (termWt
ts) uw src upart`, given the reading's links. The mask width `mw` is the one `generatorWeights` was run with (the
U part's word count; on J's `/2` block tower it is NOT the source shape's `maskWords`, J10 note 2026-12-05T07:46Z). -/
theorem nextVal_first {μ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (enc : (μ → K) →ₗ[K] (ι → K)) (e kr : ℕ) (colOf : ℕ → μ) (uw : (μ → K) → ℕ → K)
    (src upart : (ν → K) → μ → K) (nttLog mw : ℕ) (s nxt : Shp) {t : ℕ} (pos : Fin t → ℕ) (aq uq : Fin t → Fp2)
    (w point : List Fp2) (ts : List WTerm) (sc eps : Fp2)
    (hgw : generatorWeights nttLog s mw nxt (List.ofFn fun q => (pos q, aq q, uq q)) = some w)
    (hk : point.length = kr) (hp : ∀ x ∈ point, x.Canon)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width) (hac : ∀ q, (aq q).Canon ∧ (uq q).Canon)
    (hscC : sc.Canon) (Y : ν → K) (y : ℕ → K) (J : Fin t → ι) (β : Option (Fin t × Bool) → K) (ε : K)
    (ρ : ℕ → K) (hρ : ∀ j < kr, (point.getD j Fp2.zero).toK U = ρ j) (hsc : sc.toK U = β none)
    (heps : eps.toK U = ε) (ha : ∀ q, (aq q).toK U = β (some (q, false)))
    (hu : ∀ q, (uq q).toK U = β (some (q, true))) (hsrc : ∀ i < s.width, src Y (colOf i) = y i)
    (huw : ∀ j < 1 + 2 * kr, uw (upart Y) j = y (s.width + s.pads + j))
    (hencS : ∀ q, enc (src Y) (J q) = encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
      (divK s.width (evalPt s.codeLog (pos q))) s.width s.pads y (fun j => y (s.width + j)))
    (hencU : ∀ q, enc (upart Y) (J q) = encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
      (divK s.width (evalPt s.codeLog (pos q))) mw s.pads (fun i => y (s.width + s.pads + i))
      (fun j => y (s.width + s.pads + mw + j))) :
    dotK U (firstW s w ts sc eps point) y
      = (binLaterRung enc e kr (termWt U kr s.width colOf ts) uw src upart).nextVal ε ρ Y J β := by
  have hpc : ∀ p ∈ List.ofFn (fun q => (pos q, aq q, uq q)), p.2.1.Canon ∧ p.2.2.Canon := by
    intro p hp'
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp'
    exact hac q
  obtain ⟨hwl, hwc, hwd⟩ := dotK_generatorWeights U nttLog s mw nxt _ w hgw hpc
  have hUp : uPre (fun j => y (s.width + s.pads + j)) (fun j => (point.getD j Fp2.zero).toK U) point.length
      = uPre (uw (upart Y)) ρ kr := by
    rw [hk]
    exact uPre_congr _ _ _ _ kr (fun j hj => (huw j hj).symm) hρ
  have hP : ∀ q : Fin t, (aq q).toK U * encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
        (divK s.width (evalPt s.codeLog (pos q))) s.width s.pads y (fun j => y (s.width + j))
      + (uq q).toK U * encCo (algebraMap GF K (evalPt s.codeLog (pos q)).toGF)
        (divK s.width (evalPt s.codeLog (pos q))) mw s.pads (fun i => y (s.width + s.pads + i))
        (fun j => y (s.width + s.pads + mw + j))
      = β (some (q, false)) * enc (src Y) (J q) + β (some (q, true)) * enc (upart Y) (J q) := fun q => by
    rw [hencS q, hencU q, ha q, hu q]
  rw [dotK_firstW U hU s w ts sc eps point hwc (by rw [hwl, hk]; omega) hscC y, hwd y,
    terms_fin U hU kr s.width colOf sc eps point hp hk ρ hρ (src Y) y hsrc ts, hUp, hsc, heps, List.map_ofFn,
    List.sum_ofFn]
  show _ = β none * (ε * (∑ c, (∑ bb : Fin kr → Bool, (∏ j : Fin kr, bitW (ρ j) (bb j))
      * termWt U kr s.width colOf ts bb c) * src Y c) + uPre (uw (upart Y)) ρ kr)
    + ∑ q, (β (some (q, false)) * enc (src Y) (J q) + β (some (q, true)) * enc (upart Y) (J q))
  rw [← sum_congr rfl fun q _ => hP q]
  simp only [Function.comp_apply]
  ring

end Next

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention): over `GF`, the table of the point-free term `nvTerm` (row 0,
column 0, span one, amount one) on one row bit and width one, with columns `colOf j = j` in `Fin 1`, is `1` at row bit
`false` (row 0) and `0` at row bit `true`. The module proves identities, no probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := WTerm.ok nvTerm = true
  honestAccepts _ := tWt1 (1 : GF) 1 1 (fun _ => (0 : Fin 1)) nvTerm (rowBits 1 0) 0 = 1
    ∧ tWt1 (1 : GF) 1 1 (fun _ => (0 : Fin 1)) nvTerm (rowBits 1 1) 0 = 0

theorem rowBits_ne : rowBits 1 0 ≠ rowBits 1 1 := fun h => by
  have h0 := congrFun h 0
  simp [rowBits] at h0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), rfl, ?_, ?_⟩
  · simp [tWt1, nvTerm, termAmt, Fp2.toK_one]
  · simp [tWt1, nvTerm, rowBits_ne]

end ZK60.Lib.SegmentRun.JTowerSound.FirstNext
