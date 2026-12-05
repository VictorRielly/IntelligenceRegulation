/-
D102 step 7, lane J7 tower soundness, record item 2 (b) (session 19): **the BAT's batched target is the model's
`nextTgt`** at the code's reading, read in `K`.

The executable's `draws` returns the target `ptarget·sc + Σ_q (a_q·fold_q + u_q·U_q)` over the authenticated column
values `(fold_q, U_q)` of `gens` (`BatRd.draws_rd`: `tgOf` of the BAT outputs). The first rung's final state compares
the next claim with `nextTgt V u ρ tgt J β = β none·tgt + Σ_q (β (q, false)·folded ρ V (J q) + β (q, true)·u (J q))`.
Here:

* **`tgOf_toK`**: `tgOf` read in `K` is its start plus the sum, over the positions, of each pair's draws times the
  position's two values (by `toK_add`/`toK_mul`, every summand canonical);
* **`tgt_next`**: on an accepting `draws` (`t = |gens|` positions), the batched target in `K` IS `nextTgt` of ANY
  `LaterRung` `G` at the running target `ptarget.toK U`, the draws `betaX`, any table `V`, U row `u`, points `ρ` and
  positions `J`, given the two column links `hF` (position `q`'s folded source is the column's `fold_q`) and `hUu`
  (U at position `q` is the column's `U_q`). The links are the extraction facts outside `EvFirstAH`
  (`Vx.vxJ_folded_of_auth`, at J's instance); they name values, not the conclusion.

* **`fin_of_recv`** (item 2 (c), the end lemma on the reading, Neon ruling 06:53:00Z option (A)): the rung's final
  state from the algebraic weights identity `hW` (every table), the reading's next message `hgY`, the receiver's
  claim `hrecv` and the target link `htgt`.

No probability bound. Witness `nonVacuity`: `tgOf` of no positions is its start; `psOf` of one position on two
outputs is one pair (the sum `tgOf_toK` reads is over a non-empty pair list there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdAcc

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (draws canon_add)
open Finset

section TgtNext

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- The default pair. -/
def gd0 : ℕ × Fp2 × Fp2 := (0, Fp2.zero, Fp2.zero)

/-- **`tgOf` read in `K`**: its start plus, per position, the pair's draws times the position's two values. -/
theorem tgOf_toK : ∀ (gens : List (ℕ × Fp2 × Fp2)) (ds : List Dig) (s : Fp2), ds.length = 2 * gens.length →
    s.Canon → (tgOf gens ds s).toK U = s.toK U + ∑ i ∈ range gens.length,
      (((psOf gens ds).getD i gd0).2.1.toK U * (gens.getD i gd0).2.1.toK U
        + ((psOf gens ds).getD i gd0).2.2.toK U * (gens.getD i gd0).2.2.toK U)
  | [], ds, s, _, _ => by rw [tgOf_nil, List.length_nil, sum_range_zero, add_zero]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, [_], _, h, _ => by simp at h; omega
  | g :: gs, a :: u :: ds, s, h, hs => by
    rw [tgOf_cons2, tgOf_toK gs ds _ (by simp at h; omega) (canon_add _ _), psOf_cons2, List.length_cons,
      sum_range_succ', List.getD_cons_zero, List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    rw [Fp2.toK_add U _ _ (canon_add _ _) (Fp2.canon_mul _ _), Fp2.toK_add U _ _ hs (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU, Fp2.toK_mul U hU]
    ring

/-- **Item 2 (b): the BAT's batched target is `nextTgt`**, in `K`: on an accepting `draws` from `t5` with `t = |gens|`
positions, for any `LaterRung` `G`, table `V`, U row `u`, points `ρ` and positions `J`, when each position's folded
source and U value are the column's (`hF`, `hUu`), the draws' target read in `K` is `G.nextTgt V u ρ (ptarget.toK U) J`
at the executable's draws `betaX`. -/
theorem tgt_next {ι μ ν R Msg : Type} [Fintype R] (G : ZK60.B6b.LaterRung K ι μ ν R Msg) (H : HIn → Dig) (t5 : Tr)
    (label : List UInt8) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (t : ℕ) (hgl : gens.length = t) (V : R → ι → K) (u : ι → K) (ρ : ℕ → K) (J : Fin t → ι)
    (hF : ∀ q : Fin t, G.folded ρ V (J q) = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ q : Fin t, u (J q) = (gens.getD q gd0).2.2.toK U) :
    tg.toK U = G.nextTgt V u ρ (ptarget.toK U) J (fun o => (betaX t sc ps o).toK U) := by
  obtain ⟨-, hps, htg⟩ := draws_rd H t5 label ptarget gens z sc tg ps t' hbt
  have hl : ((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).drop
      1).length = 2 * gens.length := by
    rw [List.length_drop, Link.sqDs_length]
    omega
  rw [htg, tgOf_toK U hU gens _ _ hl (Fp2.canon_mul _ _), Fp2.toK_mul U hU, ← hps]
  unfold ZK60.B6b.LaterRung.nextTgt
  rw [hgl, ← Fin.sum_univ_eq_sum_range]
  dsimp only
  rw [show betaX t sc ps none = sc from rfl, mul_comm (ptarget.toK U)]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [hF q, hUu q]
  rfl

end TgtNext

section FinRecv

/-- **Item 2 (c), the end of the first rung on the reading** (Neon ruling 06:53:00Z, option (A), the form of
`LaterRung.rung_hand`): the rung's final state holds on a reading of `k + 3` rounds when the receiver's claim is, on
EVERY table `X`, the model's `nextVal` at the reading with the next message `fl X` (`hW`, purely algebraic), the
reading's next message is the flattening of the receiver's table `Y` (`hgY`), the receiver's claim of `Y` is its
target `T2` (`hrecv`: the W2 statement `W2GoodB`'s claim, outside the W2 event), and `T2` is the model's `nextTgt` at
the reading (`htgt`: `tgt_next` on the executable's accepting draws). -/
theorem fin_of_recv {E ι ν Msg M D Sx μ R : Type} [Field E] [Fintype ι] [Fintype R]
    (Rd : ZK60.B6b.RungRd E ι ν Msg M D)
    (G : Sx → ZK60.B6b.LaterRung E ι μ ν R Msg) (dat : Sx → ZK60.B6b.RungData E ι R) (x : Sx)
    (τ : List (M × List D)) (hlen : Rd.k + 3 ≤ τ.length) {Tab : Type} (claim : Tab → E) (fl : Tab → ν → E)
    (Y : Tab) (T2 : E)
    (hW : ∀ X, claim X = (G x).nextVal (Rd.eps τ) (Rd.rho τ) (fl X) (Rd.pos τ) (Rd.beta τ))
    (hgY : Rd.y τ = fl Y) (hrecv : claim Y = T2)
    (htgt : T2 = (G x).nextTgt (dat x).V (dat x).u (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.pos τ)
      (Rd.beta τ)) :
    ZK60.B6b.rungSt Rd G dat x τ := by
  rw [ZK60.B6b.rungSt_fin Rd G dat x hlen, hgY, ← hW, hrecv, htgt]

end FinRecv

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.TgtNext

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `tgOf` of no positions is its start; `psOf` of one position on two
outputs is one pair, not the empty list (the sum `tgOf_toK` reads is over that pair). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tgOf [] [zeroDig, zeroDig] Fp2.one = Fp2.one
  honestAccepts _ := (psOf [((0 : ℕ), Fp2.zero, Fp2.zero)] [zeroDig, zeroDig]).length = 1
    ∧ (psOf [((0 : ℕ), Fp2.zero, Fp2.zero)] [zeroDig, zeroDig]) ≠ []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), tgOf_nil _ _, rfl, by simp [psOf_cons2]⟩

end ZK60.Lib.SegmentRun.JTowerSound.TgtNext
