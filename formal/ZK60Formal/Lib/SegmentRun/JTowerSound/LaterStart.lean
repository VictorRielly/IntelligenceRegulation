/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L3: **the later rungs' start
claim is the W2 event**: a batch's weights as a later rung's claim table, and `BatchGood` (`W2Good.lean`, the tower
lane's B6, the predicate the `BlkInst` constructor consumes) as that rung's `Good`.

The first rung hands the later rungs ONE claim, the batch `b2` (weights on the W2 message's cells, row-major, and a
target); a later rung's model statement (`binLaterRung`, `B6bTowerSound.lean`) is a weight TABLE on rows
`Fin k → Bool` and message coordinates `μ`. `batchWt` pushes the batch's weights to that table along the readings
`rowOf`, `colOf` that `BatchGood` uses; no hypothesis on the readings is needed (the push-forward keeps the claim).

**What is proved.**
* `batchWt` (row `r < rows`, column `i < width` of the batch lands on `(rowOf r, colOf i)`), **`batchWt_claim`** (the
  table's claim IS the batch's claim `batchClaim`), **`good_batchWt_iff`**: the binary later rung at `batchWt` and
  target `b.target` is `Good` on a table exactly when the batch is `BatchGood` on it.
* **`w2h_doomed`**: for a later rung on the chain (`LaterRung.lean`'s `LRungP`) whose statement names a batch and
  whose claim table and target are that batch's, a header naming a batch that is not `BatchGood` of the rung's table
  makes the rung's start state FALSE. With `evLaterW2`'s `¬ BatchGood b2 (Vw2 log w2Root)` this is "the W2 rung
  starts doomed" once the W2 rung's statement reader returns `b2` and `w2Root` (the inclusion's job).

Fixtures (`nonVacuity`): over the Goldilocks field with one row bit `k = 0`, one coordinate: the rung at the zero batch
with target `0` is `Good` on the zero table (`batchGood_zero` through the iff), and with target `fp2U` it is NOT
(`batchGood_fail_ne` through the iff): both values of the start claim occur.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRung
import ZK60Formal.Lib.SegmentRun.JTowerSound.W2Good

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec (Batch)
open ZK60.Circuit (GF)
open Code Prob
open scoped ENNReal

section BatchWt

variable {K : Type} [Field K] [Algebra GF K] {R μ : Type} [Fintype R] [Fintype μ] [DecidableEq R] [DecidableEq μ]

/-- **A batch's weights as a claim table** on rows `R` and message coordinates `μ`: the weight of row `r < rows`,
column `i < width` (row-major, `replay_eq_some_iff`) lands on `(rowOf r, colOf i)`. -/
noncomputable def batchWt (U : K) (b : Batch) (rowOf : ℕ → R) (colOf : ℕ → μ) : R → μ → K := fun x c =>
  ∑ r ∈ Finset.range b.rows, ∑ i ∈ Finset.range b.width,
    if rowOf r = x ∧ colOf i = c then (b.weights.getD (r * b.width + i) Fp2.zero).toK U else 0

/-- **The table's claim is the batch's claim**: `Σ_x Σ_c batchWt x c · X x c = batchClaim b (X ∘ (rowOf, colOf))`. -/
theorem batchWt_claim (U : K) (b : Batch) (rowOf : ℕ → R) (colOf : ℕ → μ) (X : R → μ → K) :
    ∑ x, ∑ c, batchWt U b rowOf colOf x c * X x c = batchClaim U b (fun r i => X (rowOf r) (colOf i)) := by
  set w : ℕ → ℕ → K := fun r i => (b.weights.getD (r * b.width + i) Fp2.zero).toK U with hw
  have hexp : ∀ x c, batchWt U b rowOf colOf x c * X x c
      = ∑ r ∈ Finset.range b.rows, ∑ i ∈ Finset.range b.width,
          if rowOf r = x ∧ colOf i = c then w r i * X x c else 0 := by
    intro x c
    unfold batchWt
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hw]
  simp only [hexp]
  have h1 : ∀ x, (∑ c, ∑ r ∈ Finset.range b.rows, ∑ i ∈ Finset.range b.width,
      (if rowOf r = x ∧ colOf i = c then w r i * X x c else 0))
      = ∑ r ∈ Finset.range b.rows, ∑ i ∈ Finset.range b.width, ∑ c,
          (if rowOf r = x ∧ colOf i = c then w r i * X x c else 0) := by
    intro x
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  simp only [h1]
  rw [Finset.sum_comm]
  unfold batchClaim
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_and]
  rw [Finset.sum_eq_single (rowOf r) (fun x _ hx => Finset.sum_eq_zero fun c _ => by rw [if_neg (Ne.symm hx)])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (colOf i) (fun c _ hc => by rw [if_pos rfl, if_neg (Ne.symm hc)])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [if_pos rfl, if_pos rfl]

variable {ι ν : Type} [Fintype ι]

/-- **The later rung at a batch's table and target is `Good` exactly when the batch is `BatchGood`.** -/
theorem good_batchWt_iff (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e k : ℕ) (b : Batch) (rowOf : ℕ → (Fin k → Bool))
    (colOf : ℕ → μ) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K) (V : (Fin k → Bool) → ι → K) :
    (binLaterRung enc e k (batchWt U b rowOf colOf) uw src upart).Good V (b.target.toK U)
      ↔ BatchGood U enc e rowOf colOf b V := by
  show (Close (LinearMap.range enc) e V
      ∧ ∑ x, ∑ c, batchWt U b rowOf colOf x c * decodeRows enc e V x c = b.target.toK U)
    ↔ (Close (LinearMap.range enc) e V
      ∧ batchClaim U b (fun r c => decodeRows enc e V (rowOf r) (colOf c)) = b.target.toK U)
  rw [batchWt_claim]

end BatchWt

section Doomed

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra GF F] [Fintype μ] [DecidableEq μ]

/-- **The W2 rung starts doomed.** For a later rung on the chain whose statement names a batch (`bOf`), whose claim
table is that batch's (`batchWt`) and whose data's target is the batch's target, a header whose statement names a batch
that is not `BatchGood` of the rung's table makes the rung's start state false. -/
theorem w2h_doomed (U : F) (L : LRungP F μ ν M Sx) (gY : M → ν → F) (bOf : Sx → Batch)
    (rowOf : ℕ → (Fin L.k → Bool)) (colOf : ℕ → μ) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (hT : ∀ x, (dat x).T = (bOf x).target.toK U) (hdr : List (TItem × Dig))
    (hng : ¬ BatchGood U L.enc L.e rowOf colOf (bOf (L.xOf (hdr.take L.a))) (dat (L.xOf (hdr.take L.a))).V) :
    ¬ (L.lsub gY (fun x => batchWt U (bOf x) rowOf colOf) dat).St (hdr.take L.a) [] := by
  intro hst
  have hst' : rungSt (L.rd gY) (L.lG (fun x => batchWt U (bOf x) rowOf colOf)) dat (L.xOf (hdr.take L.a)) [] := hst
  rw [rungSt_nil, hT] at hst'
  exact hng ((good_batchWt_iff U L.enc L.e L.k _ rowOf colOf L.uw L.src L.upart _).mp hst')

end Doomed

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterStart

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-- The fixture's binary rung over the Goldilocks field: no row bits, one coordinate, `enc = id`, radius `0`, the
zero batch's table at target `T`. -/
noncomputable def lsFixG (target : Fp2) (tr : Tr) :
    LaterRung GF (Fin 1) (Fin 1) (Fin 1) (Fin 0 → Bool) (GF × GF) :=
  binLaterRung (LinearMap.id : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF)) 0 0
    (batchWt (1 : GF) (zeroBatch 1 1 target tr) (fun _ => Fin.elim0) (fun _ => (0 : Fin 1))) (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 0)

/-- The component's non-vacuity (gate convention): at the fixture rung (Goldilocks, `k = 0`, one coordinate,
`enc = id`), on the zero table, the start claim at the zero batch with target `0` HOLDS (`batchGood_zero` through
`good_batchWt_iff`) and at the zero batch with target `fp2U` FAILS (`batchGood_fail_ne` through `good_batchWt_iff`). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ tr : Tr, (lsFixG Fp2.zero tr).Good (0 : (Fin 0 → Bool) → Fin 1 → GF) (Fp2.zero.toK (1 : GF))
  honestAccepts _ := ∀ tr : Tr, ¬ (lsFixG fp2U tr).Good (0 : (Fin 0 → Bool) → Fin 1 → GF) (fp2U.toK (1 : GF))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun tr => (good_batchWt_iff (1 : GF) _ 0 0 (zeroBatch 1 1 Fp2.zero tr) _ _ _ _ _ _).mpr
      (batchGood_zero (1 : GF) _ 0 _ _ 1 1 tr),
    fun tr h => batchGood_fail_ne (1 : GF) one_ne_zero _ 0 _ _ 1 1 tr _
      ((good_batchWt_iff (1 : GF) _ 0 0 (zeroBatch 1 1 fp2U tr) _ _ _ _ _ _).mp h)⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterStart
