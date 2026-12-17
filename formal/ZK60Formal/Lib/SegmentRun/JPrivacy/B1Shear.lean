/-
The `σ`-shear test (D110 guardrail: before `D1`): the first rung's source pads against the tail chain's folds.

The Level-1 coins draw the first rung's row pads in `shdP_K`; the deployed run S installs only their base
coordinate (`DeployedV2.jInstallSourcePads`), while the fold weights `L`, the BAT draws and every later rung stay in
`shdP_K`. The planned coin re-parametrization `σ` of `JDeployedDagFSSaltWitnessS` (privacy lane record 9.1): keep the
first rung's coins and shear the tail chain's coins by `s(δ)`, `δ` the difference of the carried cells, so that the
model's tail view at `σ cs` is the deployed tail view at `cs` (`view_tail(T + δ, c) = view_tail(T, c + s(δ))`).
Tested here on a two-row toy over the deployed field `shdP_K`.

**Result: the planned shear fails; a shear that also moves the first rung's U constant word works.**
* `baseView_claim_eq`: BASE's view determines its claimed value (`λ ≠ 0`: `Σ w·(dm + λ·D) − Σ w·dm = λ·claim`).
* `tail_view_ne_of_claim_ne`: for a first rung in front of BASE, two carried-cell vectors with different next claims
  have different tail views at EVERY pair of tail coins, so no map of the tail coins (bijective or not) equates them.
  A tail shift `s(δ)` exists only when `δ` has next claim zero.
* `carry_claim_sub`: with the first rung's other coins fixed, the next claim moves with the pads by
  `Σ_t a_t·(x_t^n − 1)·Σ_l (rowFold L (p − p'))_l·x_t^l`. For `p' = base(p)` this reads the imaginary parts of the
  pads at the opened points; it is not zero in general.
* `toy_shear_fails`: a two-row chain over `shdP_K` (`tChain`, meeting `ChainAt.Ok`), base-valued data `0`, model pads
  `(U, 0)` (`U = shdP_U`), deployed pads their base coordinates `(0, 0)` (`basePad`): for every U word vector, U pad
  vector, fill and pair of tail coins, the model's tail view differs from the deployed one.
* Repair (option A): shear the first rung's U constant word by `c` with `c·(σ + Σ_t u_t) = −Δ` (`Δ` the claim move
  above, a function of the opened first-rung columns, so `build` can undo it; the deployed first-rung view is then a
  function of the model's at `σ cs`); the next claims agree and BASE's shift exists. At the toy, `c = U`:
  `toy_shearU_claim`, `toy_shearU_tail` (one tail coin shift `Δ` for all tail coins).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bTowerChain
import ZK60Formal.RunShieldBlkInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Shear

open ZK60 ZK60.B6b ZK60.Hiding ZK60.Lib ZK60.ProtocolClassify ZK60.Circuit

/-! ## 1. A tail shear needs equal next claims -/

section Generic

variable {F : Type} [Field F]

/-- **BASE's view determines its claimed value** when `λ ≠ 0`: the mask target and the message response give
`λ·Σ w·D`. -/
theorem baseView_claim_eq {n q N Q : ℕ} (X : Fin N → F) (s : Fin q → Fin N) (w : Fin n → F) (lam : F)
    (hl : lam ≠ 0) (D D' : Fin n → F) (c c' : BaseCoins F n Q)
    (h : baseView X s w lam D c = baseView X s w lam D' c') : ∑ i, w i * D i = ∑ i, w i * D' i := by
  have h1 : ∑ i, w i * c.1 i = ∑ i, w i * c'.1 i := congrArg Prod.fst h
  have h2 : c.1 + lam • D = c'.1 + lam • D' := congrArg (fun z => z.2.1) h
  have e : ∀ m E : Fin n → F, ∑ i, w i * (m + lam • E) i = ∑ i, w i * m i + lam * ∑ i, w i * E i := by
    intro m E
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have h3 := congrArg (fun z : Fin n → F => ∑ i, w i * z i) h2
  rw [e, e, h1] at h3
  exact mul_left_cancel₀ hl (add_left_cancel h3)

/-- **No tail map equates two carried-cell vectors with different next claims.** For a first rung in front of BASE
(`λ ≠ 0`, BASE's weights the next claim's through the layout), if the next claims of the carried cells at the rung
coins `z` and `z'` differ, the tail views differ at every pair of tail coins. -/
theorem tail_view_ne_of_claim_ne {a : FoldShape} {c : BaseShape} (r : RungAt F a (NextIdx [] c)) (b : BaseAt F c)
    (hn : (ChainAt.base b).NextOk (fun i => batWeight r.P (r.e i))) (hl : b.lam ≠ 0)
    (D : Fin a.r → Fin a.n → F) (z z' : LaterCoins F a.r a.Q a.k × (Fin r.fl → F))
    (hc : ∑ x, batWeight r.P x * carryCells r.P D z.1 z.2 x ≠ ∑ x, batWeight r.P x * carryCells r.P D z'.1 z'.2 x)
    (t t' : BaseCoins F c.n c.Q) :
    (ChainAt.cons r (ChainAt.base b)).view D (z, t) ≠ (ChainAt.cons r (ChainAt.base b)).view D (z', t') := by
  intro h
  have h2 := congrArg Prod.snd h
  change baseView b.X b.s b.w b.lam (fun i => carryCells r.P D z.1 z.2 (r.e i)) t
    = baseView b.X b.s b.w b.lam (fun i => carryCells r.P D z'.1 z'.2 (r.e i)) t' at h2
  have hcl := baseView_claim_eq b.X b.s b.w b.lam hl _ _ t t' h2
  have k1 := claim_toHead_layout (ChainAt.base b) r.P r.e hn (carryCells r.P D z.1 z.2)
  have k2 := claim_toHead_layout (ChainAt.base b) r.P r.e hn (carryCells r.P D z'.1 z'.2)
  change ∑ i, b.w i * carryCells r.P D z.1 z.2 (r.e i) = _ at k1
  change ∑ i, b.w i * carryCells r.P D z'.1 z'.2 (r.e i) = _ at k2
  exact hc (k1.symm.trans (hcl.trans k2))

/-- **How the next claim moves with the first rung's pads** (the other coins and the fill fixed): by
`Σ_t a_t·(x_t^n − 1)·Σ_l (rowFold L (p − p'))_l·x_t^l`. -/
theorem carry_claim_sub {r n q N Q k fl : ℕ} (hmn : 2 * k + 1 ≤ n) (P : LaterPub F r n q N)
    (D : Fin r → Fin n → F) (p p' : Fin r → Fin Q → F) (U : Fin (2 * k + 1) → F) (UP : Fin Q → F)
    (f f' : Fin fl → F) :
    ∑ x, batWeight P x * carryCells P D (p, U, UP) f x - ∑ x, batWeight P x * carryCells P D (p', U, UP) f' x
      = ∑ t, P.al t * ((P.X (P.s t) ^ n - 1) *
          ∑ l : Fin Q, rowFold P.L (p - p') l * P.X (P.s t) ^ (l : ℕ)) := by
  have hR : ∀ (Pa Pb : Fin Q → F) (E : Fin n → F) (z : F),
      rungEval E Pa z - rungEval E Pb z = (z ^ n - 1) * ∑ l : Fin Q, (Pa - Pb) l * z ^ (l : ℕ) := by
    intro Pa Pb E z
    simp only [rungEval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hF : rowFold P.L p - rowFold P.L p' = rowFold P.L (p - p') := by
    funext l
    simp only [rowFold, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [batClaim_eq hmn, batClaim_eq hmn]
  dsimp only
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hF, ← hR]
  ring

end Generic

/-! ## 2. The two-row toy over `shdP_K` -/

section Toy

/-- The base coordinate of a `shdP_K` element, read back in `shdP_K` (the word `jInstallSourcePads` installs: the
`c0` of `ofK`). -/
noncomputable def basePad (z : shdP_K) : shdP_K :=
  algebraMap GF shdP_K ((Equiv.ofBijective _ shdP_hbij).symm z).1

/-- `U` has base coordinate zero. -/
theorem basePad_U : basePad shdP_U = 0 := by
  have h : (Equiv.ofBijective _ shdP_hbij).symm shdP_U = ((0 : GF), (1 : GF)) := by
    rw [Equiv.symm_apply_eq]
    simp only [Equiv.ofBijective_apply, fp2, map_zero, map_one, zero_add, mul_one]
  rw [basePad, h, map_zero]

theorem basePad_zero : basePad 0 = 0 := by
  have h : (Equiv.ofBijective _ shdP_hbij).symm 0 = ((0 : GF), (0 : GF)) := by
    rw [Equiv.symm_apply_eq]
    simp only [Equiv.ofBijective_apply, fp2, map_zero, mul_zero, add_zero]
  rw [basePad, h, map_zero]

/-- `U ≠ 0` (`U² = 7` and `7` is not a square, so not `0`). -/
theorem shdP_U_ne_zero : shdP_U ≠ 0 := by
  intro h
  have h7 := shdP_hU
  rw [h, zero_pow two_ne_zero] at h7
  have : (7 : GF) = 0 := (map_eq_zero_iff (algebraMap GF shdP_K) (algebraMap GF shdP_K).injective).1 h7.symm
  exact Exec.seven_not_square 0 (by rw [this]; ring)

/-- The toy rung: two rows of width 3, one opened position on a one-point domain, one pad, one fold round. -/
abbrev tShape : FoldShape := ⟨2, 3, 1, 1, 1, 1⟩

/-- The rows' index bits (row 1 has its bit set). -/
def tIota : Fin 2 → Fin 1 → Bool := fun j _ => decide (j = 1)

theorem tIota_inj : Function.Injective tIota := by decide

/-- The toy transition over `shdP_K`: domain `{0}`, `ε = 1`, fold point `0` (so `L = (1, 0)`), claimed weights `1`,
BAT draws `σ = 1`, `a = 1`, `u = 0`. -/
noncomputable def tPub : LaterPub shdP_K 2 3 1 1 where
  X := fun _ => 0
  s := fun _ => 0
  eps := 1
  rho := fun _ => 0
  L := fun j => rowEqWeight 1 (fun _ => 0) (tIota j)
  cf := tabFold 1 (embedRows tIota (fun _ _ => 1)) (fun _ => 0)
  w := fun _ _ => 1
  sig := 1
  al := fun _ => 1
  be := fun _ => 0

theorem tPub_L0 : tPub.L 0 = 1 := by
  simp [tPub, rowEqWeight, tIota]

theorem tPub_L1 : tPub.L 1 = 0 := by
  simp [tPub, rowEqWeight, tIota]

/-- The toy rung at its challenges: the Rust's rounds `tabRounds`, no fill, the layout into BASE's row. -/
noncomputable def tRung : RungAt shdP_K tShape (NextIdx [] wBase) :=
  ⟨0, tPub, fun D => tabRounds 1 (embedRows tIota tPub.w) (embedRows tIota D) tPub.rho, wLayout⟩

/-- The toy BASE: width 8, the next claim's weights through the layout, `λ = 1`. -/
noncomputable def tBaseAt : BaseAt shdP_K wBase := ⟨fun _ => 0, fun _ => 0, fun j => batWeight tPub (wLayout j), 1⟩

/-- **The toy chain**: the two-row first rung in front of BASE. -/
noncomputable def tChain : ChainAt shdP_K [tShape] wBase := .cons tRung (.base tBaseAt)

/-- The toy chain's coins: the first rung's pads, U words, U pads and fill, then BASE's coins. -/
noncomputable def tCoins (p : Fin 2 → Fin 1 → shdP_K) (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K)
    (f : Fin 0 → shdP_K) (t : BaseCoins shdP_K 8 1) : tChain.Coins :=
  (((p, U, UP), f), t)

/-- The toy chain meets `ChainAt.Ok` (so the tower hiding `ChainAt.law_eq` applies to it). -/
theorem tChain_ok : tChain.Ok := by
  have hz3 : ∀ _ : Fin 1, (0 : shdP_K) ^ 3 - 1 ≠ 0 := fun _ => by simp
  have hz8 : ∀ _ : Fin 1, (0 : shdP_K) ^ 8 - 1 ≠ 0 := fun _ => by simp
  exact ⟨le_rfl, Function.injective_of_subsingleton _, hz3, le_rfl, le_rfl,
    fun D => tabRounds_foldChain le_rfl tIota_inj tPub.w tPub.rho D, rfl, le_rfl,
    Function.injective_of_subsingleton _, hz8⟩

/-- The model's first-rung pads: `U` on row 0, `0` on row 1. -/
noncomputable def tPads : Fin 2 → Fin 1 → shdP_K := fun j _ => if j = 0 then shdP_U else 0

/-- The deployed pads: their base coordinates. -/
theorem tPads_base : (fun j l => basePad (tPads j l)) = 0 := by
  funext j l
  by_cases hj : j = 0
  · simp [tPads, hj, basePad_U]
  · simp [tPads, hj, basePad_zero]

/-- The toy's claim move: `−U`. -/
theorem toy_claim_sub (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K) :
    ∑ x, batWeight tPub x * carryCells tPub (0 : Fin 2 → Fin 3 → shdP_K) ((tPads, U, UP) : LaterCoins shdP_K 2 1 1) f x
      - ∑ x, batWeight tPub x * carryCells tPub (0 : Fin 2 → Fin 3 → shdP_K) ((0, U, UP) : LaterCoins shdP_K 2 1 1) f' x = -shdP_U := by
  rw [carry_claim_sub (k := 1) le_rfl]
  simp only [Fin.sum_univ_one, rowFold, Fin.sum_univ_two, sub_zero, tPub_L0, tPub_L1, tPads]
  simp [tPub]

/-- **The planned shear fails at the toy.** With the first rung's coins kept, for every U word vector, U pad vector,
fill and pair of tail coins, the model's view (pads `(U, 0)`) and the deployed view (their base coordinates) differ:
already their tail parts differ, so no tail shear makes them equal. -/
theorem toy_shear_fails (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K)
    (t t' : BaseCoins shdP_K 8 1) :
    tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins tPads U UP f t)
      ≠ tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins (fun j l => basePad (tPads j l)) U UP f' t') := by
  rw [tPads_base]
  refine tail_view_ne_of_claim_ne tRung tBaseAt rfl one_ne_zero 0 ((tPads, U, UP), f) ((0, U, UP), f') ?_ t t'
  intro h
  have := toy_claim_sub U UP f f'
  exact shdP_U_ne_zero (neg_eq_zero.1 (this.symm.trans (sub_eq_zero.2 h)))

/-- The U constant-word shift by `U` (option A at the toy: `c·(σ + Σ_t u_t) = c = −(−U)`). -/
noncomputable def tShiftU : Fin 3 → shdP_K := fun i => if i = 0 then shdP_U else 0

/-- **Option A at the toy: the next claims agree** once the U constant word is shifted by `U`. -/
theorem toy_shearU_claim (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K) :
    ∑ x, batWeight tPub x * carryCells tPub (0 : Fin 2 → Fin 3 → shdP_K) ((tPads, U + tShiftU, UP) : LaterCoins shdP_K 2 1 1) f x
      = ∑ x, batWeight tPub x * carryCells tPub (0 : Fin 2 → Fin 3 → shdP_K) ((0, U, UP) : LaterCoins shdP_K 2 1 1) f' x := by
  rw [batClaim_eq (k := 1) le_rfl, batClaim_eq (k := 1) le_rfl]
  dsimp only
  have hu : uEval 1 tPub.rho (U + tShiftU) = uEval 1 tPub.rho U + shdP_U := by
    simp [uEval, uPrefix, uWord, tShiftU, tPub]
  rw [hu]
  simp only [Fin.sum_univ_one, rungEval, rowFold, Fin.sum_univ_two, tPub_L0, tPub_L1, tPads, uRow, uWord]
  simp [tPub]

/-- **Option A at the toy: BASE's shift exists.** One tail coin shift `Δ` makes the deployed tail view at every tail
coin `t` the model's tail view (pads `(U, 0)`, U constant word shifted by `U`) at `t + Δ`. -/
theorem toy_shearU_tail (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K) :
    ∃ Δ : BaseCoins shdP_K 8 1, ∀ t : BaseCoins shdP_K 8 1,
      (tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins 0 U UP f' t)).2
        = (tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins tPads (U + tShiftU) UP f (t + Δ))).2 := by
  have k1 := claim_toHead_layout (ChainAt.base tBaseAt) tPub wLayout rfl (carryCells tPub 0 (0, U, UP) f')
  have k2 := claim_toHead_layout (ChainAt.base tBaseAt) tPub wLayout rfl
    (carryCells tPub 0 (tPads, U + tShiftU, UP) f)
  change ∑ i, batWeight tPub (wLayout i) * carryCells tPub 0 (0, U, UP) f' (wLayout i) = _ at k1
  change ∑ i, batWeight tPub (wLayout i) * carryCells tPub 0 (tPads, U + tShiftU, UP) f (wLayout i) = _ at k2
  have hcl := k1.trans ((toy_shearU_claim U UP f f').symm.trans k2.symm)
  have hz8 : ∀ _ : Fin 1, (0 : shdP_K) ^ 8 - 1 ≠ 0 := fun _ => by simp
  obtain ⟨Δ, hΔ⟩ := baseView_shift (Q := 1) le_rfl (fun _ : Fin 1 => (0 : shdP_K))
    (Function.injective_of_subsingleton _) hz8 (fun _ => 0) (fun j => batWeight tPub (wLayout j)) 1 _ _ hcl
  exact ⟨Δ, fun t => hΔ t⟩

end Toy

/-! ## 3. Non-vacuity -/

/-- **Non-vacuity**: the toy chain meets `ChainAt.Ok` and BASE's `λ ≠ 0` (the premises of the tail-shear failure),
and at it the planned shear fails (bad event: every coin, mass `1`) while option A's claim equality and BASE shift
hold. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tChain.Ok ∧ (1 : shdP_K) ≠ 0 ∧ shdP_U ≠ 0
  honestAccepts _ :=
    (∀ (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K) (t t' : BaseCoins shdP_K 8 1),
      tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins tPads U UP f t)
        ≠ tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins (fun j l => basePad (tPads j l)) U UP f' t')) ∧
    ∀ (U : Fin 3 → shdP_K) (UP : Fin 1 → shdP_K) (f f' : Fin 0 → shdP_K),
      ∃ Δ : BaseCoins shdP_K 8 1, ∀ t : BaseCoins shdP_K 8 1,
        (tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins 0 U UP f' t)).2
          = (tChain.view (0 : Fin 2 → Fin 3 → shdP_K) (tCoins tPads (U + tShiftU) UP f (t + Δ))).2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨tChain_ok, one_ne_zero, shdP_U_ne_zero⟩, toy_shear_fails, toy_shearU_tail⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1Shear
