/-
D102 step 7, lane J7 closure, item 3 (`csX` on `.a`/`.h` against the tower lane's extracted table): **`hAH` of
`PolyJ4.jcAgree_withIO4` by construction of the tie's coefficient tables**.

The tower lane's tie (`JTowerSound.CsTie`, `tieCsX coef enc e Vx io`) reads a claim on `.a`/`.h` as
`firstDot (coef cm c) (decodeRows enc e (Vx cu rt))`, for ANY coefficient tables `coef`. The table side `polyS` reads
the block's A (H) message as a matrix `Fin rows → Fin (2^lc + Q) → K` through `claimSem` (row weights, column
weights). Given the LAYOUT `ρ` (where cell `(i, s)` of the block's message sits in the extracted source table), this
file defines the coefficient tables that make the two readings agree on EVERY claim:
* `jcCoefOf ρ w`: cell `(b, t)` of the table collects the weights `w z i s` of every block cell `(i, s)` that `ρ` puts
  at `(b, t)`;
* **`jcFirstDot_coefOf`**: `firstDot (jcCoefOf ρ w z) M = Σ_{i,s} w z i s · M (ρ i s)`;
* `jcClaimW`, **`jcClaimSem_eq`**: `claimSem` as the weight sum `Σ_{i,s} rw_i·cw_s·X i s`;
* **`jcHAH_coef`**: with `coef .a := jcCoefOf ρA (jcClaimW …)` (and `.h` likewise), `tieCsX`'s A (H) reading of any
  claim is `claimSem` of the matrix `X i s := decodeRows enc e (Vx cu rt) (ρ i s)`: `hAH` holds for the data whose A/H
  matrices are the decoded extracted table read through the layout.

No premise is added: the tie holds for every `coef` (`tieCsX_tie`), and here `coef` is defined. What stays a datum of
the installed instance is the layout `ρA`, `ρH` (J's wide placement of the block's A and H messages).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcCoefOf_zero` (zero weights give the zero table) and the failure
fixture `jcFirstDot_one`: at the one-cell layout the coefficient table is not identically zero for a nonzero weight
(its dot with the indicator table is the weight).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4
import ZK60Formal.Lib.SegmentRun.JTowerSound
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open scoped Classical

section Coef

variable {K : Type} [Field K] {kr : ℕ} {μ : Type} [Fintype μ]

/-- **The coefficient table of a claim through a layout**: cell `(b, t)` collects the weights of every block cell
`(i, s)` placed at `(b, t)`. -/
noncomputable def jcCoefOf {rows N : ℕ} (ρ : Fin rows → Fin N → (Fin kr → Bool) × μ)
    (w : Block.ZClaim → Fin rows → Fin N → K) : Block.ZClaim → (Fin kr → Bool) → μ → K :=
  fun z b t => ∑ i, ∑ s, if ρ i s = (b, t) then w z i s else 0

/-- **Its dot with a table is the weighted sum of the table read through the layout.** -/
theorem jcFirstDot_coefOf {rows N : ℕ} (ρ : Fin rows → Fin N → (Fin kr → Bool) × μ)
    (w : Block.ZClaim → Fin rows → Fin N → K) (z : Block.ZClaim) (M : (Fin kr → Bool) → μ → K) :
    ZK60.B6b.firstDot (jcCoefOf ρ w z) M = ∑ i, ∑ s, w z i s * M (ρ i s).1 (ρ i s).2 := by
  unfold ZK60.B6b.firstDot jcCoefOf
  have e1 : ∀ b t, (∑ i, ∑ s, if ρ i s = (b, t) then w z i s else 0) * M b t
      = ∑ i, ∑ s, if ρ i s = (b, t) then w z i s * M b t else 0 := by
    intro b t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  simp only [e1]
  rw [← Fintype.sum_prod_type' (f := fun b t => ∑ i, ∑ s, if ρ i s = (b, t) then w z i s * M b t else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Prod.mk.eta]
  rw [Finset.sum_ite_eq]
  simp

/-- Zero weights give the zero table. -/
theorem jcCoefOf_zero {rows N : ℕ} (ρ : Fin rows → Fin N → (Fin kr → Bool) × μ) (z : Block.ZClaim)
    (b : Fin kr → Bool) (t : μ) : jcCoefOf ρ (fun _ _ _ => (0 : K)) z b t = 0 := by
  simp [jcCoefOf]

end Coef

section Claim

variable {K : Type} [Field K] [Algebra GF K] {kr : ℕ} {μ : Type} [Fintype μ]

/-- A claim's weight on block cell `(i, s)`: its row weight times its column weight. -/
noncomputable def jcClaimW (U : K) (rows lc Q : ℕ) (z : Block.ZClaim) (i : Fin rows) (s : Fin (2 ^ lc + Q)) : K :=
  Link.claimRw U rows lc z i * Link.claimCw U rows lc Q z s

/-- **`claimSem` is the weight sum.** -/
theorem jcClaimSem_eq (U : K) (rows lc Q : ℕ) (X : Fin rows → Fin (2 ^ lc + Q) → K) (z : Block.ZClaim) :
    Link.claimSem U rows lc Q X z = ∑ i, ∑ s, jcClaimW U rows lc Q z i s * X i s := by
  unfold Link.claimSem jcClaimW
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **The coefficient tables of the tie for J's layout**: on `.a` (`.h`) the claim weights through the layout `ρA`
(`ρH`); zero on the IO commitments (which the tie does not read). -/
noncomputable def jcCoefJ (U : K) (rA rH lc Q : ℕ) (ρA : Fin rA → Fin (2 ^ lc + Q) → (Fin kr → Bool) × μ)
    (ρH : Fin rH → Fin (2 ^ lc + Q) → (Fin kr → Bool) × μ) : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K
  | .a => jcCoefOf ρA (jcClaimW U rA lc Q)
  | .h => jcCoefOf ρH (jcClaimW U rH lc Q)
  | _ => fun _ _ _ => 0

/-- **`hAH` by construction**: with the tie's coefficient tables `jcCoefJ`, `tieCsX`'s A and H readings of EVERY
claim are `claimSem` of the decoded extracted table read through the layout. -/
theorem jcHAH_coef {L : ℕ} {ι : Type} [Fintype ι] (U : K) (rA rH lc Q : ℕ)
    (ρA : Fin rA → Fin (2 ^ lc + Q) → (Fin kr → Bool) × μ) (ρH : Fin rH → Fin (2 ^ lc + Q) → (Fin kr → Bool) × μ)
    (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K)
    (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (cu : Cuts3 L) (rt : RootsO) (z : Block.ZClaim) :
    ZK60.Lib.SegmentRun.JTower.tieCsX (jcCoefJ U rA rH lc Q ρA ρH) enc e Vx io cu rt .a z
        = Link.claimSem U rA lc Q (fun i s => decodeRows enc e (Vx cu rt) (ρA i s).1 (ρA i s).2) z
      ∧ ZK60.Lib.SegmentRun.JTower.tieCsX (jcCoefJ U rA rH lc Q ρA ρH) enc e Vx io cu rt .h z
        = Link.claimSem U rH lc Q (fun i s => decodeRows enc e (Vx cu rt) (ρH i s).1 (ρH i s).2) z := by
  refine ⟨?_, ?_⟩
  · show ZK60.B6b.firstDot (jcCoefOf ρA (jcClaimW U rA lc Q) z) (decodeRows enc e (Vx cu rt)) = _
    rw [jcFirstDot_coefOf, jcClaimSem_eq]
  · show ZK60.B6b.firstDot (jcCoefOf ρH (jcClaimW U rH lc Q) z) (decodeRows enc e (Vx cu rt)) = _
    rw [jcFirstDot_coefOf, jcClaimSem_eq]

end Claim

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: at the one-cell layout a nonzero weight gives a nonzero table (its dot with the indicator
table is the weight). -/
theorem jcFirstDot_one (z : Block.ZClaim) (a : GF) :
    ZK60.B6b.firstDot (jcCoefOf (kr := 0) (μ := Fin 1) (fun (_ : Fin 1) (_ : Fin 1) => (fun _ => false, 0))
      (fun _ _ _ => a) z) (fun _ _ => 1) = a := by
  rw [jcFirstDot_coefOf]
  simp

/-- The component's non-vacuity (gate convention). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (z : Block.ZClaim) (b : Fin 0 → Bool) (t : Fin 1),
      jcCoefOf (K := GF) (fun (_ : Fin 1) (_ : Fin 1) => ((fun _ => false : Fin 0 → Bool), (0 : Fin 1)))
        (fun _ _ _ => 0) z b t = 0)
    ∧ ∀ (a : GF) (z : Block.ZClaim), ZK60.B6b.firstDot (jcCoefOf (kr := 0) (μ := Fin 1)
      (fun (_ : Fin 1) (_ : Fin 1) => (fun _ => false, 0)) (fun _ _ _ => a) z) (fun _ _ => 1) = a

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun z b t => jcCoefOf_zero _ z b t, fun a z => jcFirstDot_one z a⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4
