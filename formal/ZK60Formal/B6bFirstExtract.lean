/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 3, part 3: **the first rung's statement
tied to the claim semantics `csX`** of J6's `hFirst`, and the Merkle extraction at the A and H roots.

`hFirst` (`JBlockSound.lean`, `JRunSound.lean`'s `evFirst`) names the event `¬ TowerTrue U P (csX cuts roots) acc`:
some claim the tower is handed (A's claims, H's claims, the LogUp claim, `protocol.rs:4559`, `:4563`) is false of the
extracted source. `B6bFirstNest.lean` bounds `¬ FirstSrcGood` (the committed table far from the code, or some batched
claim false of its decoding) on the nest. This file connects the two:
* `towerClaims`: the claims the tower is handed, in the bind's order (A's, then H's, then the LogUp claim:
  `source.rs:218-251`, the H list ends with the balance claim; `towerStep`'s `ac`, `hc ++ [logupSumClaim]`);
  `towerC`, `towerV`: their coefficient tables (any `coef`: the claim's terms on the rows) and values;
* `firstCsX`: the claim semantics of a table `X`: a claim's value is `firstDot (coef cm c) X`;
* **`towerTrue_of_claims`**, **`not_firstSrcGood_of_not_towerTrue`**: with `csX := firstCsX coef (decodeRows enc e V)`
  (the claims evaluated on the decoding of the extracted table), `¬ TowerTrue` implies `¬ FirstSrcGood` of the bind's
  statement: `hFirst`'s claim event is inside the nest's.
* **`firstAH_extract_fail`**: `extract_fail_run` at the two roots the first rung authenticates against (A's and H's;
  `native.rs:1520-1521`): an opened column that verifies against one of them, all of whose queries the run asked, but
  is not the column extracted from the prover's log cut at that root's first absorption, has probability at most
  `collBound T D + (2T² + 3T)/|D|`.

**Not here**: the extracted table `V` of `BindData` built from those extracted columns (the column-to-row layout of A's
and H's leaves) and its identification with `xtE`'s planes; `coef` identified with `claimTerms`' terms
(`B6bFirstExec.lean`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstNest
import ZK60Formal.JBlockSound
import ZK60Formal.ExtractW16Open

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## The tower's claims as the bind's statement -/

section Claims

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {k : ℕ}

/-- **The claims the tower is handed**, in the bind's order: A's claims, H's claims, then the LogUp claim. -/
def towerClaims (P : BlockParams) (acc : Acc) : List (Cm × Block.ZClaim) :=
  acc.claims.a.map (fun c => (Cm.a, c)) ++ acc.claims.h.map (fun c => (Cm.h, c)) ++ [(Cm.h, P.logupSumClaim)]

/-- The claims' coefficient tables on the rows. -/
def towerC (coef : Cm → Block.ZClaim → (Fin k → Bool) → μ → K) (P : BlockParams) (acc : Acc) :
    Fin (towerClaims P acc).length → (Fin k → Bool) → μ → K :=
  fun q => coef ((towerClaims P acc)[q.1]'q.2).1 ((towerClaims P acc)[q.1]'q.2).2

/-- The claims' values. -/
def towerV (U : K) (P : BlockParams) (acc : Acc) : Fin (towerClaims P acc).length → K :=
  fun q => ((towerClaims P acc)[q.1]'q.2).2.value.toK U

/-- **The claim semantics of a table** `X`: a claim's value is its coefficient table's dot product with `X`. -/
def firstCsX (coef : Cm → Block.ZClaim → (Fin k → Bool) → μ → K) (X : (Fin k → Bool) → μ → K) :
    Cm → Block.ZClaim → K :=
  fun cm c => ZK60.B6b.firstDot (coef cm c) X

/-- Every member of the claim list is true when every indexed claim is. -/
theorem towerClaims_mem (U : K) (coef : Cm → Block.ZClaim → (Fin k → Bool) → μ → K) (P : BlockParams)
    (acc : Acc)
    (X : (Fin k → Bool) → μ → K)
    (h : ∀ q, ZK60.B6b.firstDot (towerC coef P acc q) X = towerV U P acc q) {cm : Cm} {c : Block.ZClaim}
    (hm : (cm, c) ∈ towerClaims P acc) : firstCsX coef X cm c = c.value.toK U := by
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
  have := h ⟨i, hi⟩
  simp only [towerC, towerV] at this
  rw [hx] at this
  exact this

/-- **The tower's claims are true of `X` when the bind's indexed claims are.** -/
theorem towerTrue_of_claims (U : K) (coef : Cm → Block.ZClaim → (Fin k → Bool) → μ → K) (P : BlockParams)
    (acc : Acc)
    (X : (Fin k → Bool) → μ → K)
    (h : ∀ q, ZK60.B6b.firstDot (towerC coef P acc q) X = towerV U P acc q) :
    TowerTrue U P (firstCsX coef X) acc := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · exact towerClaims_mem U coef P acc X h
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
  · exact towerClaims_mem U coef P acc X h
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)))
  · exact towerClaims_mem U coef P acc X h (List.mem_append_right _ (List.mem_singleton_self _))

/-- **`hFirst`'s claim event is inside the nest's**: with the claim semantics the claims' values on the decoding of
the extracted table `V`, if some claim the tower is handed is false, the bind's statement (`FirstSrcGood`, the claims
indexed as `towerClaims`) is false. -/
theorem not_firstSrcGood_of_not_towerTrue {ι : Type} [Fintype ι] (U : K)
    (coef : Cm → Block.ZClaim → (Fin k → Bool) → μ → K)
    (P : BlockParams) (acc : Acc) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (V : (Fin k → Bool) → ι → K)
    (h : ¬ TowerTrue U P (firstCsX coef (ZK60.Sound.decodeRows enc e V)) acc) :
    ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef P acc) (towerV U P acc) V :=
  fun hg => h (towerTrue_of_claims U coef P acc _ hg.2)

end Claims

/-! ## The Merkle extraction at the A and H roots -/

section Extract

variable {Q D S Col : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The first rung's opened A/H columns are the extracted ones** except with probability at most
`collBound T D + (2T² + 3T)/|D|` (`extract_fail_run` at the two roots `rA`, `rH` the prover output; any verifier
computation `V` after the prover, `T` the run's queries). -/
theorem firstAH_extract_fail (M : MerkleEnc Q D S Col) (absOf : Q → Option D) {α β : Type} (A : OC Q D α)
    (rA rH : α → D) (V : α → OC Q D β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (fun H => ∃ r ∈ [rA (A.run H), rH (A.run H)], ∃ (h j : ℕ) (o : MerkleOpening D S Col), M.Opens H h r j o
        ∧ (∀ v ∈ M.openQs H j o, v ∈ OC.queries H (A.bind V))
        ∧ M.extractCol (cutAt absOf r (A.runLog H).2) h j r ≠ some o.col)
      ≤ collBound T D + ((2 * T * T + (1 + 2) * T : ℕ) : ℝ≥0∞) / Fintype.card D :=
  extract_fail_run M absOf A (fun a => [rA a, rH a]) 2 (fun _ => le_rfl) V T hCm

end Extract

end ZK60.J.Blk
