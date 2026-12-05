/-
D102 step 7, lane J7 tower soundness, bridge B4 first piece (D63, profile J `w16b6j-dev-v1`): **the data premise
`hdat` of `JFirst.first_fs` (`FirstFS.lean`) for log-read source tables**, reduced to the absorption of the two
roots the bind's statement names.

* `uxLog`, `uxLog_stable`: U's row read from a log (as `vxLog`, `Vx.lean`), frozen once both roots' absorbs are
  logged.
* `datLog`, `uLog`: the bind's data with log-independent claims `Cf` and values `vf` and the source table `vxLog`
  (U's row `uxLog`) at the roots `aR x`, `hR x` the statement names, when it names both; a log-INDEPENDENT reading
  (the zero table and row) when it names fewer (a partial header: a reading of the step family shorter than the
  root-bearing header; Astra's B4 note, log 2026-12-05T01:51:55Z).
* **`hdat_of_roots`**: `first_fs`'s premise `hdat` holds for `datLog` and `uLog` whenever, on every reading of the
  step family whose bind header NAMES both roots, both are absorbed in the logged part (`hroot`): a purely
  chain-structural premise (for J's nest chain, with `xOf₁` reading the roots from the header's first `s` entries:
  the header's root absorbs are chain items of the logged chain, `nest_chain_absorb_logged`).

No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstFS

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (Role)
open ZK60.Circuit (GF)

section Data

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type}

/-- **U's row read from a log** (the prover's part cut at the two roots, as `vxLog`). -/
noncomputable def uxLog {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) (P : List (QB L × Dig))
    (aRoot hRoot : Dig) : ι → K :=
  UxJ tags L h64 U nA dA dH pos rows (cutAt absOf aRoot (proverLog A P), [], cutAt absOf hRoot (proverLog A P))
    (some aRoot.toList, none, some hRoot.toList)

/-- **U's log row is frozen once both roots' absorbs are logged.** -/
theorem uxLog_stable {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) (aRoot hRoot : Dig)
    (P P' : List (QB L × Dig)) (hpre : P <+: P') (ha : ∃ e ∈ P, absOf e.1 = some aRoot)
    (hh : ∃ e ∈ P, absOf e.1 = some hRoot) :
    uxLog tags L h64 A absOf U nA dA dH pos rows P' aRoot hRoot = uxLog tags L h64 A absOf U nA dA dH pos rows P aRoot hRoot := by
  unfold uxLog
  rw [cutAt_proverLog_stable A absOf aRoot P P' hpre ha, cutAt_proverLog_stable A absOf hRoot P P' hpre hh]

/-- **The bind's log-read data**: the claims `Cf x` and values `vf x` the statement names, and the source table read
from the log at the two roots it names. -/
noncomputable def datLog {K μ Qc Sx : Type} [Field K] [Algebra GF K] [Fintype μ] [Fintype Qc] {kr h : ℕ} {γ : Type}
    (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig) (P : List (QB L × Dig))
    (x : Sx) : ZK60.B6b.BindData K (Fin (2 ^ h)) μ Qc kr :=
  match aR x, hR x with
  | some a, some r => ⟨Cf x, vf x, vxLog tags L h64 A absOf nA dA dH pos kr rows P a r⟩
  | _, _ => ⟨Cf x, vf x, fun _ _ => 0⟩

/-- **U's row read from the log at the statement's roots** (zero when it names fewer than both). -/
noncomputable def uLog {K Sx : Type} [Field K] [Algebra GF K] {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (aR hR : Sx → Option Dig)
    (P : List (QB L × Dig)) (x : Sx) : Fin (2 ^ h) → K :=
  match aR x, hR x with
  | some a, some r => uxLog tags L h64 A absOf U nA dA dH pos rows P a r
  | _, _ => fun _ => 0

/-- **`hdat` from the roots' absorption**: when, on every reading of the step family, both roots the bind's header
names are absorbed in the logged part, the bind's log-read data and U's log row at the bind's header are frozen. -/
theorem hdat_of_roots {K μ Qc Sx It' : Type} [Field K] [Algebra GF K] [Fintype μ] [Fintype Qc] {kr h : ℕ}
    {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (U : K) (nA dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ)
    (rows : ℕ) (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig)
    (C : ChainEnc It' (QB L) Dig) (toT : It' → TItem) (S : Steps It') (s a₁ : ℕ)
    (xOf₁ : List (TItem × Dig) → Sx)
    (hroot : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It' × Dig)) (qs : List (QB L)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ Lr, JFam toT S τ Lr → ∀ a r, aR (xOf₁ (Lr.take a₁)) = some a → hR (xOf₁ (Lr.take a₁)) = some r →
          (∃ e ∈ P, absOf e.1 = some a) ∧ (∃ e ∈ P, absOf e.1 = some r)) :
    JFamEq C toT S s (fun P Lr =>
      (datLog tags L h64 A absOf nA dA dH pos rows Cf vf aR hR P (xOf₁ (Lr.take a₁)),
        uLog tags L h64 A absOf U nA dA dH pos rows aR hR P (xOf₁ (Lr.take a₁)))) := by
  intro H P P' τ qs hc hl hq hpre hans Lr hLr
  have hroot' := hroot H P P' τ qs hc hl hq hpre hans Lr hLr
  simp only [datLog, uLog]
  rcases hA : aR (xOf₁ (Lr.take a₁)) with _ | a <;> rcases hH : hR (xOf₁ (Lr.take a₁)) with _ | r
  · rfl
  · rfl
  · rfl
  · obtain ⟨ha, hh⟩ := hroot' a r hA hH
    simp only
    rw [vxLog_stable tags L h64 A absOf nA dA dH pos kr rows a r P P' hpre ha hh,
      uxLog_stable tags L h64 A absOf U nA dA dH pos rows a r P P' hpre ha hh]

end Data

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstData

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's log: one entry `(0, 0)` with the reader `some y`. -/
def nvLog : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0)]

/-- The component's non-vacuity (gate convention): the root-absorption premise of `hdat_of_roots` (via
`cutAt_proverLog_stable`'s form) is met on a concrete log (the root `1` is absorbed in the shorter log), and the cut it
freezes is NONEMPTY and the same on a longer log. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∃ e ∈ nvLog, (fun y : ℕ => some y) e.1 = some 1
  honestAccepts _ := cutAt (fun y : ℕ => some y) 1 (nvLog ++ [(3, 0)]) = cutAt (fun y : ℕ => some y) 1 nvLog
    ∧ cutAt (fun y : ℕ => some y) 1 nvLog = [(0, 0)]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨(1, 0), by simp [nvLog], rfl⟩, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.FirstData
