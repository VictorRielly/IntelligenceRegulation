/-
Route (b1), D110, piece [D], `D2`: the public `M` opening data `ZkSD2Pub.mPub256` reads the mask functionals ONLY
through their terms' `toK` values (for the decomposition lane's `hdecomp_some`).

* `termsK f`: a functional's terms with every weight read in `shdP_K` (`Fp2.toK shdP_U`); the value is dropped.
* `fwt_termsK`: the opener's weight `fwt` of a functional is a function of `termsK`.
* `sum_fin_map`: a `Fin`-indexed sum over a list's entries is a function of the mapped list.
* **`mPub256_congr_terms`**: two functional lists with the same `termsK` lists give the same `mPub256`, whatever
  their values. So the deployed public half at the code's functionals (`ZkSD2Code.specFs`, value `0`) is the public
  half at the run's actual functionals (whose values are the masked sums) once their terms agree in `shdP_K`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one-term functionals with values `0` and `1` and the same terms give
the same `mPub256` at the OUT-C segment; failure control (`nonVacuity_discriminates`): a weight change changes
`termsK`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Pub

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Fun

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.HonestShield
open ZK60.HonestOpen (wtOf)
open ZK60.Sound (mW)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub

/-! ## 1. Terms read in `shdP_K` -/

/-- A functional's terms with every weight read in `shdP_K`. -/
noncomputable def termsK (f : Exec.Block.MaskFunctional) : List (ℕ × List shdP_K) :=
  f.terms.map fun t => (t.1, t.2.map (Fp2.toK shdP_U))

/-- The weight of terms read in `shdP_K` on mask `s`, position `j`. -/
noncomputable def fwtK (ts : List (ℕ × List shdP_K)) (s j : ℕ) : shdP_K :=
  (ts.map fun t => if t.1 = s then t.2.getD j 0 else 0).sum

theorem fwt_termsK (f : Exec.Block.MaskFunctional) (s j : ℕ) :
    fwt shdP_U (toMF f) s j = fwtK (termsK f) s j := by
  unfold fwt fwtK termsK toMF
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  show (if t.1 = s then (t.2.getD j Fp2.zero).toK shdP_U else 0) =
    (if t.1 = s then (t.2.map (Fp2.toK shdP_U)).getD j 0 else 0)
  rw [← Fp2.toK_zero shdP_U, List.getD_map]

/-! ## 2. Sums over a list's entries -/

/-- A `Fin`-indexed sum over a list's entries, re-indexed over the mapped list. -/
theorem sum_get_map {α β M : Type} [AddCommMonoid M] (g : α → β) (l : List α) (F : ℕ → β → M) :
    ∑ i : Fin l.length, F i (g (l.get i)) = ∑ i : Fin (l.map g).length, F i ((l.map g).get i) :=
  Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by
    simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]

/-- A `Fin`-indexed sum over a list's entries depends only on the mapped list. -/
theorem sum_fin_map {α β M : Type} [AddCommMonoid M] (g : α → β) (l₁ l₂ : List α) (h : l₁.map g = l₂.map g)
    (F : ℕ → β → M) :
    ∑ i : Fin l₁.length, F i (g (l₁.get i)) = ∑ i : Fin l₂.length, F i (g (l₂.get i)) := by
  rw [sum_get_map g l₁ F, sum_get_map g l₂ F, h]

/-! ## 3. `mPub256` reads the functionals only through `termsK` -/

private theorem mW_congr (S : ℕ) (fs₁ fs₂ : List Exec.Block.MaskFunctional)
    (h : fs₁.map termsK = fs₂.map termsK) (θ : shdP_K) (t : Fin S) (j : Fin mMsg) :
    mW 1 (wtOf shdP_U (fs₁.map toMF) S) θ t j = mW 1 (wtOf shdP_U (fs₂.map toMF) S) θ t j := by
  unfold mW wtOf
  have e : ∀ l : List Exec.Block.MaskFunctional, (l.map toMF).map (fwt shdP_U) = (l.map termsK).map fwtK :=
    fun l => by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun f _ => funext₂ fun a b => fwt_termsK f a b
  have h' := (e fs₁).trans ((congrArg (List.map fwtK) h).trans (e fs₂).symm)
  exact sum_fin_map (fwt shdP_U) _ _ h' (fun i w => θ ^ (i + 1) * w t j)

/-- **`mPub256` reads the functionals only through their terms' `toK` values.** -/
theorem mPub256_congr_terms (s : Fin 28) (fs₁ fs₂ : List Exec.Block.MaskFunctional)
    (h : fs₁.map termsK = fs₂.map termsK) (θ : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096) :
    mPub256 s fs₁ θ rs idx = mPub256 s fs₂ θ rs idx := by
  have hWre : (mPub0 s fs₁ θ rs).Wre = (mPub0 s fs₂ θ rs).Wre := by
    funext t j
    exact congrArg (fun w => ((Equiv.ofBijective (Hiding.fp2 shdP_U) shdP_hbij).symm w).1)
      (mW_congr _ fs₁ fs₂ h _ t j)
  have hWim : (mPub0 s fs₁ θ rs).Wim = (mPub0 s fs₂ θ rs).Wim := by
    funext t j
    exact congrArg (fun w => ((Equiv.ofBijective (Hiding.fp2 shdP_U) shdP_hbij).symm w).2)
      (mW_congr _ fs₁ fs₂ h _ t j)
  unfold mPub256
  rw [hWre, hWim]
  rfl

/-! ## 4. Non-vacuity -/

/-- A one-term functional with weight list `[w]` and value `x`. -/
def nvF (w x : Fp2) : Exec.Block.MaskFunctional := ⟨[(0, [w])], x⟩

/-- Premise: two functionals with the same terms and values `0` and `1`. Honest: the same `mPub256`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fp2 × Fp2
  premises p := [nvF Fp2.one p.1].map termsK = [nvF Fp2.one p.2].map termsK ∧ p.1 ≠ p.2
  honestAccepts p := mPub256 ⟨27, by decide⟩ [nvF Fp2.one p.1] Fp2.one [] (fun _ => 0) =
    mPub256 ⟨27, by decide⟩ [nvF Fp2.one p.2] Fp2.one [] (fun _ => 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(Fp2.zero, Fp2.one), ⟨rfl, by decide⟩, mPub256_congr_terms _ _ _ rfl _ _ _⟩

/-- **Failure control**: changing a weight from `1` to `0` changes `termsK`. -/
theorem nonVacuity_discriminates : [nvF Fp2.one Fp2.zero].map termsK ≠ [nvF Fp2.zero Fp2.zero].map termsK := by
  intro h
  have h1 : Fp2.one.toK shdP_U = Fp2.zero.toK shdP_U := by
    simp only [List.map_cons, List.map_nil, termsK, nvF, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      at h
    exact h
  rw [Fp2.toK_zero, Fp2.toK_one] at h1
  exact one_ne_zero h1

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Fun
