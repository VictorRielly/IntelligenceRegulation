/-
Distinct auxiliary columns for endpoint opening views with repeated challenge indices.

An arbitrary k-sample in an N-column table, k <= N, is recovered from k distinct
columns by a deterministic selection map. The pad block on the distinct columns
is surjective; the selection map recovers standard and zero-sum opening views,
including repeated samples, without changing coins or row combinations.
-/
import ZK60Formal.HidingOpeningSum
import ZK60Formal.HonestShieldZKVis
import ZK60Formal.Lib.NonVacuity
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DIndices

open scoped BigOperators

/-- Distinct columns covering every actual sampled column, with its recovery map. -/
structure Cover {k N : ℕ} (idx : Fin k → Fin N) where
  points : Fin k → Fin N
  injective : Function.Injective points
  select : Fin k → Fin k
  covers : ∀ j, points (select j) = idx j

/-- Extend the range of an arbitrary sample to exactly k distinct columns. -/
theorem cover_nonempty {k N : ℕ} (hkN : k ≤ N) (idx : Fin k → Fin N) :
    Nonempty (Cover idx) := by
  classical
  let s : Finset (Fin N) := Finset.univ.image idx
  have hs : s.card ≤ k := by
    exact Finset.card_image_le.trans (by simp)
  obtain ⟨u, hsu, _, hu⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ s) hs (by simpa using hkN)
  let e : u ≃ Fin k := u.equivFinOfCardEq hu
  have hmem (j : Fin k) : idx j ∈ u :=
    hsu (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  exact ⟨{
    points := fun j => (e.symm j).val
    injective := Subtype.val_injective.comp e.symm.injective
    select := fun j => e ⟨idx j, hmem j⟩
    covers := fun j => congrArg Subtype.val (e.symm_apply_apply ⟨idx j, hmem j⟩)
  }⟩

/-- A fixed choice of a covering family; it depends only on the sampled indices. -/
noncomputable def complete {k N : ℕ} (hkN : k ≤ N) (idx : Fin k → Fin N) : Cover idx :=
  Classical.choice (cover_nonempty hkN idx)

/-- The deployed token-plane column geometry admits every 256-sample. -/
noncomputable def complete11 (idx : Fin 256 → Fin (2 ^ 11)) : Cover idx :=
  complete (by decide) idx

/-- The deployed endpoint A/H column geometry admits every 256-sample. -/
noncomputable def complete14 (idx : Fin 256 → Fin (2 ^ 14)) : Cover idx :=
  complete (by decide) idx

/-- Recover sampled values from values on the distinct auxiliary columns. -/
def Cover.recover {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx) {V : Type}
    (values : Fin k → V) : Fin k → V :=
  fun j => values (C.select j)

theorem Cover.recover_values {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx)
    {V : Type} (values : Fin N → V) :
    C.recover (fun j => values (C.points j)) = fun j => values (idx j) := by
  funext j
  exact congrArg values (C.covers j)

/-- Recover matrix rows in the exact sampled order, including duplicates. -/
theorem Cover.recover_rows {k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx)
    {A V : Type} (E : Matrix (Fin N) A V) :
    (fun j => E (C.points (C.select j))) = fun j => E (idx j) :=
  C.recover_values E

/-- The auxiliary pad block is onto for every sample, without an injectivity
condition on that sample. Injectivity is required only of the column domain. -/
theorem Cover.pad_surjective {F : Type} [Field F] {k N Q : ℕ}
    {idx : Fin k → Fin N} (C : Cover idx) (hkQ : k ≤ Q)
    (x z : Fin N → F) (hx : Function.Injective x) (hz : ∀ j, z j ≠ 0) :
    Function.Surjective
      (fun p : Fin Q → F => fun j : Fin k =>
        ∑ l : Fin Q, z (C.points j) * x (C.points j) ^ (l : ℕ) * p l) := by
  exact Hiding.padBlock_surjective hkQ (fun j => x (C.points j))
    (fun j => z (C.points j)) (hx.comp C.injective) (fun j => hz (C.points j))

/-- The precise matrix condition used by endpoint `PcsStdData.hE` and
`PcsAHData.hEA/hEH`, with an arbitrary message block. -/
theorem Cover.matrix_pad_surjective {F : Type} [Field F] {k N n Q : ℕ}
    {idx : Fin k → Fin N} (C : Cover idx) (hkQ : k ≤ Q)
    (x z : Fin N → F) (hx : Function.Injective x) (hz : ∀ j, z j ≠ 0)
    (E : Matrix (Fin N) (Fin n ⊕ Fin Q) F)
    (hE : ∀ j l, E j (Sum.inr l) = z j * x j ^ (l : ℕ)) :
    Function.Surjective
      (fun p : Fin Q → F => fun j : Fin k => ∑ l, E (C.points j) (Sum.inr l) * p l) := by
  simpa only [hE] using C.pad_surjective hkQ x z hx hz

/-- At the deployed coset, the pad condition follows from static geometry;
no nondegeneracy or distinctness premise is imposed on the actual sample. -/
theorem Cover.coset_matrix_pad_surjective {m lr k Q : ℕ}
    {idx : Fin k → Fin (2 ^ (m + lr))} (C : Cover idx)
    (hmlr : m + lr ≤ 31) (hkQ : k ≤ Q)
    (E : Matrix (Fin (2 ^ (m + lr))) (Fin (2 ^ m) ⊕ Fin Q) ZK60.Circuit.GF)
    (hE : ∀ (j : Fin (2 ^ (m + lr))) (l : Fin Q),
      let x := (7 : ZK60.Circuit.GF) * (ZK60.Exec.rootFp (m + lr)).toGF ^ (j : ℕ)
      E j (Sum.inr l) = (x ^ (2 ^ m) - 1) * x ^ (l : ℕ)) :
    Function.Surjective
      (fun p : Fin Q → ZK60.Circuit.GF => fun j : Fin k =>
        ∑ l, E (C.points j) (Sum.inr l) * p l) :=
  C.matrix_pad_surjective hkQ
    (fun j => (7 : ZK60.Circuit.GF) * (ZK60.Exec.rootFp (m + lr)).toGF ^ (j : ℕ))
    (fun j => ((7 : ZK60.Circuit.GF) * (ZK60.Exec.rootFp (m + lr)).toGF ^ (j : ℕ)) ^ (2 ^ m) - 1)
    (ZK60.HonestShield.shdP_coset_points_injective hmlr)
    (fun j => ZK60.HonestShield.shdP_coset_zn_ne_zero hmlr (j : ℕ)) E hE

/-- Token-plane geometry: 256 pad coefficients, 2048 columns, arbitrary samples. -/
theorem token_pad_surjective (idx : Fin 256 → Fin (2 ^ 11))
    (E : Matrix (Fin (2 ^ 11)) (Fin (2 ^ 8) ⊕ Fin 256) ZK60.Circuit.GF)
    (hE : ∀ (j : Fin (2 ^ 11)) (l : Fin 256),
      let x := (7 : ZK60.Circuit.GF) * (ZK60.Exec.rootFp 11).toGF ^ (j : ℕ)
      E j (Sum.inr l) = (x ^ (2 ^ 8) - 1) * x ^ (l : ℕ)) :
    Function.Surjective
      (fun p : Fin 256 → ZK60.Circuit.GF => fun j : Fin 256 =>
        ∑ l, E ((complete11 idx).points j) (Sum.inr l) * p l) :=
  (complete11 idx).coset_matrix_pad_surjective (m := 8) (lr := 3) (by decide) le_rfl E hE

/-- All four endpoint A/H tables have this geometry and admit every 256-sample. -/
theorem endpoint_pad_surjective (idx : Fin 256 → Fin (2 ^ 14))
    (E : Matrix (Fin (2 ^ 14)) (Fin (2 ^ 12) ⊕ Fin 256) ZK60.Circuit.GF)
    (hE : ∀ (j : Fin (2 ^ 14)) (l : Fin 256),
      let x := (7 : ZK60.Circuit.GF) * (ZK60.Exec.rootFp 14).toGF ^ (j : ℕ)
      E j (Sum.inr l) = (x ^ (2 ^ 12) - 1) * x ^ (l : ℕ)) :
    Function.Surjective
      (fun p : Fin 256 → ZK60.Circuit.GF => fun j : Fin 256 =>
        ∑ l, E ((complete14 idx).points j) (Sum.inr l) * p l) :=
  (complete14 idx).coset_matrix_pad_surjective (m := 12) (lr := 2) (by decide) le_rfl E hE

/-- Keep row combinations and select the opened columns of a standard view. -/
def selectView {F K Dat Γ : Type} {n Q k m : ℕ} (select : Fin m → Fin k)
    (v : Hiding.View F K n Q k Dat Γ) : Hiding.View F K n Q m Dat Γ :=
  (v.1, v.2.1,
    (fun i j => v.2.2.1 i (select j)),
    (fun gs j => v.2.2.2.1 gs (select j)),
    fun s j => v.2.2.2.2 s (select j))

/-- Keep the zero-sum, evaluation, and proximity combinations of an H view. -/
def selectViewH {F K Dat Γ : Type} {n Q k m : ℕ} (select : Fin m → Fin k)
    (v : Hiding.ViewH F K n Q k Dat Γ) : Hiding.ViewH F K n Q m Dat Γ :=
  (v.1, v.2.1, v.2.2.1,
    (fun i j => v.2.2.2.1 i (select j)),
    (fun s j => v.2.2.2.2.1 s (select j)),
    (fun gs j => v.2.2.2.2.2.1 gs (select j)),
    fun s j => v.2.2.2.2.2.2 s (select j))

/-- Selection commutes with constructing a standard opening view. -/
theorem selectView_openingView {F K Dat Γ : Type} [Field F] [Field K] [Algebra F K]
    [Fintype Dat] [Fintype Γ] {n Q k m : ℕ} (select : Fin m → Fin k)
    (E : Matrix (Fin k) (Fin n ⊕ Fin Q) F) (w : Hiding.Weights K Dat Γ)
    (d : Dat → Fin n → F) (c : Hiding.Coins F n Q Dat Γ) :
    selectView select (Hiding.openingView E w d c) =
      Hiding.openingView (fun j => E (select j)) w d c := rfl

/-- Selection commutes with constructing a zero-sum H opening view. -/
theorem selectViewH_openingViewH {F K Dat Γ : Type} [Field F] [Field K] [Algebra F K]
    [Fintype Dat] [Fintype Γ] {n Q k m : ℕ} (select : Fin m → Fin k)
    (E : Matrix (Fin k) (Fin n ⊕ Fin Q) F) (Z : (Fin n → F) → (Fin n → F))
    (w : Hiding.WeightsH K Dat Γ) (d : Dat → Fin n → F) (c : Hiding.CoinsH F n Q Dat Γ) :
    selectViewH select (Hiding.openingViewH E Z w d c) =
      Hiding.openingViewH (fun j => E (select j)) Z w d c := rfl

/-- The auxiliary standard view recovers exactly the actual repeated-sample view. -/
theorem Cover.recover_openingView {F K Dat Γ : Type} [Field F] [Field K] [Algebra F K]
    [Fintype Dat] [Fintype Γ] {n Q k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx)
    (E : Matrix (Fin N) (Fin n ⊕ Fin Q) F) (w : Hiding.Weights K Dat Γ)
    (d : Dat → Fin n → F) (c : Hiding.Coins F n Q Dat Γ) :
    selectView C.select (Hiding.openingView (fun j => E (C.points j)) w d c) =
      Hiding.openingView (fun j => E (idx j)) w d c := by
  exact (selectView_openingView C.select (fun j => E (C.points j)) w d c).trans
    (congrArg (fun M : Matrix (Fin k) (Fin n ⊕ Fin Q) F => Hiding.openingView M w d c)
      (C.recover_rows E))

/-- The auxiliary H view recovers exactly the actual repeated-sample view. -/
theorem Cover.recover_openingViewH {F K Dat Γ : Type} [Field F] [Field K] [Algebra F K]
    [Fintype Dat] [Fintype Γ] {n Q k N : ℕ} {idx : Fin k → Fin N} (C : Cover idx)
    (E : Matrix (Fin N) (Fin n ⊕ Fin Q) F) (Z : (Fin n → F) → (Fin n → F))
    (w : Hiding.WeightsH K Dat Γ) (d : Dat → Fin n → F) (c : Hiding.CoinsH F n Q Dat Γ) :
    selectViewH C.select (Hiding.openingViewH (fun j => E (C.points j)) Z w d c) =
      Hiding.openingViewH (fun j => E (idx j)) Z w d c := by
  exact (selectViewH_openingViewH C.select (fun j => E (C.points j)) Z w d c).trans
    (congrArg (fun M : Matrix (Fin k) (Fin n ⊕ Fin Q) F => Hiding.openingViewH M Z w d c)
      (C.recover_rows E))

/-- A two-draw fixture with a repeated actual column. -/
def fixtureIdx : Fin 2 → Fin 3 := fun _ => 0

def fixtureCover : Cover fixtureIdx where
  points := Fin.castLE (by decide : 2 ≤ 3)
  injective := Fin.castLE_injective _
  select := fun _ => 0
  covers _ := rfl

/-- Requiring distinct actual challenges would reject this valid sample. -/
theorem fixture_repeats : ¬ Function.Injective fixtureIdx := by
  intro h
  have he := h (a₁ := 0) (a₂ := 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

/-- Copying the auxiliary columns in order fails; applying the recovery map works. -/
theorem fixture_recovery :
    fixtureCover.recover (fun j => (fixtureCover.points j).val) = (fun _ => 0) ∧
      (fun j => (fixtureCover.points j).val) ≠ (fun _ => 0) := by
  constructor
  · exact fixtureCover.recover_values Fin.val
  · intro h
    have he := congrFun h (1 : Fin 2)
    exact (by decide : (1 : ℕ) ≠ 0) he

theorem fixture_domain_injective :
    Function.Injective (fun j : Fin 3 => (j.val : ℚ)) := by
  intro a b h
  apply Fin.ext
  change (a.val : ℚ) = (b.val : ℚ) at h
  exact_mod_cast h

/-- The same repeated-sample fixture meets the auxiliary pad-surjectivity premise. -/
theorem fixture_pad_surjective :
    Function.Surjective
      (fun p : Fin 2 → ℚ => fun j : Fin 2 =>
        ∑ l : Fin 2, (fixtureCover.points j).val ^ (l : ℕ) * p l) := by
  simpa only [one_mul] using fixtureCover.pad_surjective le_rfl
    (fun j => (j.val : ℚ)) (fun _ => 1) fixture_domain_injective (fun _ => one_ne_zero)

/-- A repeated sample is covered by distinct columns, with a failure control
for the unselected auxiliary view. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 2 ≤ 3 ∧ ¬ Function.Injective fixtureIdx ∧
    Function.Injective (fun j : Fin 3 => (j.val : ℚ))
  honestAccepts _ := Function.Injective fixtureCover.points ∧
    (∀ j, fixtureCover.points (fixtureCover.select j) = fixtureIdx j) ∧
    fixtureCover.recover (fun j => (fixtureCover.points j).val) = (fun _ => 0) ∧
    (fun j => (fixtureCover.points j).val) ≠ (fun _ => 0) ∧
    Function.Surjective
      (fun p : Fin 2 → ℚ => fun j : Fin 2 =>
        ∑ l : Fin 2, (fixtureCover.points j).val ^ (l : ℕ) * p l)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, fixture_repeats, fixture_domain_injective⟩,
    fixtureCover.injective, fixtureCover.covers, fixture_recovery.1,
    fixture_recovery.2, fixture_pad_surjective⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DIndices
