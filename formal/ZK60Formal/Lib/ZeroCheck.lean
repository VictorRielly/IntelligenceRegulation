/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the third foundation adapter: **the evaluation-point round and the
zero-check as components.**

`FSComposeBlock.lean` proves the evaluation-point round round-by-round sound (`mle_rbrWide`: a table that is nonzero
somewhere on the cube has its multilinear extension vanish at the point the round's `ℓ` digests derive with
probability at most `ℓ/|F|·(1 + p/2^128)^(2ℓ)`), and `FSComposeZeroCheck.lean` composes it with the sumcheck of
`eq(τ, ·)·R` on the claim `0` (`zc_handover`: a false `τ` claim makes the sumcheck's claim false). Here:

* **`mleIOP`**: the evaluation point as a component: one round of `ℓ` squeezes, no message; per-round error
  **`mleErr |F| ℓ p = ℓ/|F|·(1 + p/2^128)^(2ℓ)`** (D103); its proof is `mle_rbrWide`, unchanged.
* **`zeroCheckIOP`**: `mleIOP` on `R`'s cube values, then `sumcheckIOP` (`Lib/Sumcheck.lean`) of `eq(τ, ·)·R` on the
  claim `0` at degree `d + 1`, composed by `IOPComponent.seq`; the hand-off is `zc_handover`'s argument
  (`zeroCheck_hand`). Its claim: `R` vanishes on the cube (for `R` of individual degree `≤ d`); its verifier: the
  sumcheck's `scAccept` on the rounds after `τ`; its round errors: `mleErr` for `τ`, then `sumcheckErr` per round.
* The old schedule theorem `fs_zerocheck_chain_sound` (on a `ChainEnc (PItem ..)`, vacuous, D103) is superseded by
  `IOPComponent.fs_sound` on this component.
* **Witness** (`GF(4)`, `n = 1`, `d = 0`, `R = 0`): the honest two-round transcript is accepted
  (`ZeroCheck.nonVacuity`), and `zeroCheck_fs_sound_fixture` applies `IOPComponent.fs_sound` through `finCodec` on
  the code's chain.
* **False-claim fixture** (`GF(16)`, `R = 1`, nonzero on the whole cube): `gfZeroCheckF_false`; the zero message is
  accepted at `τ = 0`, `r = 1` (`eq(0, 1)·1 = 0`; `gfZeroCheckF_cheat`, so accepting the false claim is possible);
  `zeroCheck_fs_sound_false` applies `IOPComponent.fs_sound` with that prover, and `zeroCheck_false_bound_lt_one`
  evaluates the bound below `1` (`mleErr + sumcheckErr ≤ 4/16`, the whole bound `≤ 6/16`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.FSComposeZeroCheck
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **The evaluation point's error** at field size `cardF`, `ℓ` coordinates and `challenge_fp2` modulus `p`:
`ℓ/|F|·(1 + p/2^128)^(2ℓ)` (D103). -/
noncomputable def mleErr (cardF ℓ p : ℕ) : ℝ≥0∞ :=
  (ℓ : ℝ≥0∞) / cardF * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * ℓ)

section Components

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The evaluation-point round as a component**: one round of `ℓ` squeezes, no message; the claim: the table `P y`
vanishes on the cube; the state and the check: its multilinear extension vanishes at the derived point. -/
noncomputable def mleIOP {Y M : Type} (p : ℕ) [NeZero p] (ι : ZMod p × ZMod p ≃ F) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (P : Y → (Fin ℓ → Bool) → F) (d₀ : Dg) : IOPComponent Y M Dg where
  rounds := 1
  width _ := ℓ
  width_pos _ := hℓ
  hasMsg _ := false
  lang y := ∀ b, P y b = 0
  state := mleSt p ι P d₀
  err _ := mleErr (Fintype.card F) ℓ p
  rbr := (mle_rbrWide (M := M) p ι P d₀).toT
  start _ hy := hy
  accepts := mleSt p ι P d₀
  final _ _ _ h := h

variable {d n : ℕ} {X : Type}

/-- **The zero-check's hand-off** (`zc_handover`'s argument): the sumcheck's claim `Σ eq(τ, ·)·R = 0` true makes the
`τ` round's claim `mleAt R τ = 0` true. -/
theorem zeroCheck_hand (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F) (hn : 0 < n)
    (R : X → (Fin n → F) → F) (hR : ∀ x, IndDegLE d (R x)) (d₀ : Dg) :
    ∀ x (τ₁ : List ((Fin (d + 2) → F) × List Dg)),
      τ₁.length = (mleIOP (M := Fin (d + 2) → F) p ι hn (zcTable (d := d) R ∘ fun x => (x, [])) d₀).rounds →
      (sumcheckIOP (d := d + 1) hd ι (zcStmt p ι d₀ R) d₀).state (x, τ₁) [] →
      (mleIOP (M := Fin (d + 2) → F) p ι hn (zcTable (d := d) R ∘ fun x => (x, [])) d₀).state x τ₁ := by
  intro x τ₁ hτ hS
  obtain ⟨⟨m, ds⟩, rfl⟩ : ∃ e, τ₁ = [e] := List.length_eq_one_iff.mp hτ
  have hS' : ¬ IndDegLE (d + 1) (zcStmt (d := d) p ι d₀ R (x, [(m, ds)])).1
      ∨ (zcStmt (d := d) p ι d₀ R (x, [(m, ds)])).2 = cubeSum (zcStmt (d := d) p ι d₀ R (x, [(m, ds)])).1 := hS
  rcases hS' with h | h
  · exact absurd ((hR x).eq_mul _) h
  · show mleAt (zcTable (d := d) R (x, [])) (fun j => fp2Field p (2 ^ 128) ι (vecOf d₀ n ds j)) = 0
    simp only [zcStmt] at h
    rw [cubeSum_eq_mul] at h
    exact h.symm

/-- **The zero-check as a component**: the evaluation point `τ` on `R`'s cube values, then the sumcheck of
`eq(τ, ·)·R` on the claim `0` (round degree `d + 1`), for relations `R` of individual degree `≤ d`. -/
noncomputable def zeroCheckIOP (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F) (hn : 0 < n)
    (R : X → (Fin n → F) → F) (hR : ∀ x, IndDegLE d (R x)) (d₀ : Dg) :
    IOPComponent X (Fin (d + 2) → F) Dg :=
  (mleIOP (M := Fin (d + 2) → F) p ι hn (zcTable (d := d) R ∘ fun x => (x, [])) d₀).seq
    (sumcheckIOP (d := d + 1) hd ι (zcStmt p ι d₀ R) d₀) (zeroCheck_hand p hd ι hn R hR d₀)

/-- The zero-check's rounds: `τ`, then `n` sumcheck rounds. -/
theorem zeroCheckIOP_rounds (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F) (hn : 0 < n)
    (R : X → (Fin n → F) → F) (hR : ∀ x, IndDegLE d (R x)) (d₀ : Dg) :
    (zeroCheckIOP p hd ι hn R hR d₀).rounds = 1 + n := rfl

/-- The zero-check's errors: the `τ` term and `n` sumcheck rounds. -/
theorem zeroCheckIOP_err_sum (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (hn : 0 < n) (R : X → (Fin n → F) → F) (hR : ∀ x, IndDegLE d (R x)) (d₀ : Dg) :
    ∑ i ∈ range (zeroCheckIOP p hd ι hn R hR d₀).rounds, (zeroCheckIOP p hd ι hn R hR d₀).err i
      = mleErr (Fintype.card F) n p + (n : ℝ≥0∞) * sumcheckErr (Fintype.card F) (d + 1) p := by
  show ∑ i ∈ range (1 + n), seqE 1 (fun _ => mleErr (Fintype.card F) n p)
    (fun _ => sumcheckErr (Fintype.card F) (d + 1) p) i = _
  rw [add_comm 1 n, Finset.sum_range_succ']
  simp only [seqE, show (0 : ℕ) < 1 from Nat.one_pos, ↓reduceIte, show ∀ i : ℕ, ¬ (i + 1 < 1) from fun i => by omega,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [add_comm]

/-- The zero-check's budget: the `τ` term and `n` sumcheck rounds. -/
theorem zeroCheckIOP_budget_total (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (hn : 0 < n) (R : X → (Fin n → F) → F) (hR : ∀ x, IndDegLE d (R x)) (d₀ : Dg) :
    (zeroCheckIOP p hd ι hn R hR d₀).budget.total ()
      = mleErr (Fintype.card F) n p + (n : ℝ≥0∞) * sumcheckErr (Fintype.card F) (d + 1) p := by
  rw [IOPComponent.budget_total, zeroCheckIOP_err_sum]

end Components

/-! ## The witness: `GF(4)`, one variable, `d = 0`, `R = 0` -/

section Witness

theorem gf4_char0 : 0 + 1 < ringChar GF4 := gf4_char

/-- **The witness zero-check**: `R = 0` over one variable, degree `0`, round degree `1`. -/
noncomputable def gfZeroCheck : IOPComponent Unit (Fin 2 → GF4) Dg :=
  zeroCheckIOP (d := 0) (n := 1) 2 gf4_char0 gf4Equiv Nat.one_pos (fun _ _ => 0) (fun _ _ _ => ⟨0, by simp, fun _ => by simp⟩) (0, 0)

/-- The honest transcript (the `τ` round, then one sumcheck round with the zero message) is accepted. -/
theorem gfZeroCheck_accepts (dτ dg : Dg) : gfZeroCheck.accepts () [(zeroMsg, [dτ]), (zeroMsg, [dg])] := by
  show scAccept (chalTr (fp2Field 2 (2 ^ 128) gf4Equiv) (0, 0) ([(zeroMsg, [dτ]), (zeroMsg, [dg])].drop 1)) 1
    (zcStmt (d := 0) 2 gf4Equiv (0, 0) (fun (_ : Unit) _ => (0 : GF4)) ((), [(zeroMsg, [dτ]), (zeroMsg, [dg])].take 1)).1
    (zcStmt (d := 0) 2 gf4Equiv (0, 0) (fun (_ : Unit) _ => (0 : GF4)) ((), [(zeroMsg, [dτ]), (zeroMsg, [dg])].take 1)).2
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, chalTr, List.map_cons,
    List.map_nil, scAccept]
  refine ⟨by simp [zeroMsg, zcStmt], ?_⟩
  rw [interpEval_zero]
  simp [zcStmt]

/-- The zero-query prover of the fixture: the true statement `()` with two zero messages. -/
noncomputable def zcProver : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF4) × Unit) :=
  .ret ((), [zeroMsg, zeroMsg], ())

/-- **`IOPComponent.fs_sound` applied to the zero-check component** on the code's chain through `finCodec`. -/
theorem zeroCheck_fs_sound_fixture :
    prH (fun H => ¬ gfZeroCheck.lang (zcProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfZeroCheck.rounds gfZeroCheck.width
          gfZeroCheck.width_pos gfZeroCheck.hasMsg zeroMsg (fun x τ (_ : Unit) => gfZeroCheck.accepts x τ)
          bitChainDg H (zcProver.run H).1 (zcProver.run H).2.1 (zcProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * (mleErr (Fintype.card GF4) 1 2 + sumcheckErr (Fintype.card GF4) 1 2)
        + ∑ i ∈ range gfZeroCheck.rounds, gfZeroCheck.err i
        + collBound (0 + ℓW gfZeroCheck.rounds gfZeroCheck.width + 1) Dg
        + collBound (0 + ℓW gfZeroCheck.rounds gfZeroCheck.width + 1 + 1) Dg :=
  gfZeroCheck.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun i _ => by
    show seqE 1 _ _ i ≤ _
    unfold seqE
    split
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl) 0 zcProver trivial

end Witness

/-! ## False-claim fixture over `GF(16)` -/

section FalseClaim

theorem gf16_char0 : 0 + 1 < ringChar GF16 := gf16_char

/-- The false relation: the constant `1`, nonzero everywhere on the cube. -/
noncomputable def oneRel16 : Unit → (Fin 1 → GF16) → GF16 := fun _ _ => 1

theorem oneRel16_deg : ∀ x, IndDegLE 0 (oneRel16 x) :=
  fun _ _ _ => ⟨Polynomial.C 1, by simp, fun _ => by simp [oneRel16]⟩

/-- **The false-claim zero-check**: `R = 1` over one variable, degree `0`, over `GF(16)`. -/
noncomputable def gfZeroCheckF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  zeroCheckIOP (d := 0) (n := 1) 4 gf16_char0 gf16Equiv Nat.one_pos oneRel16 oneRel16_deg (0, 0)

/-- The claim is false: `R = 1` does not vanish on the cube. -/
theorem gfZeroCheckF_false : ¬ gfZeroCheckF.lang () := fun h => one_ne_zero (h (fun _ => false))

/-- The zero round message over `GF(16)`. -/
noncomputable def zeroMsg16 : Fin 2 → GF16 := fun _ => 0

/-- **The cheat is accepted** at a `τ` digest deriving `0` and a sumcheck digest deriving `1`: the zero message's
value `0` is `eq(0, 1)·R(1) = 0`, though `Σ eq(0, ·)·R = 1`. -/
theorem gfZeroCheckF_cheat (dτ dr : Dg) (hτ : fp2Field 4 (2 ^ 128) gf16Equiv dτ = 0)
    (hr : fp2Field 4 (2 ^ 128) gf16Equiv dr = 1) :
    gfZeroCheckF.accepts () [(zeroMsg16, [dτ]), (zeroMsg16, [dr])] := by
  show zeroMsg16 0 + zeroMsg16 1 = 0
    ∧ interpEval zeroMsg16 (fp2Field 4 (2 ^ 128) gf16Equiv dr)
      = eqPoly (fun j : Fin 1 => fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 1 [dτ] j))
          (Fin.cons (fp2Field 4 (2 ^ 128) gf16Equiv dr) Fin.elim0 : Fin 1 → GF16)
        * oneRel16 () (Fin.cons (fp2Field 4 (2 ^ 128) gf16Equiv dr) Fin.elim0 : Fin 1 → GF16)
  have hpt : (fun j : Fin 1 => fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 1 [dτ] j)) = fun _ => 0 := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hτ
  refine ⟨by simp [zeroMsg16], ?_⟩
  rw [hpt, hr]
  simp [interpEval, zeroMsg16, eqPoly, oneRel16, Fin.cons_zero]

theorem exists_digest16 (c : GF16) : ∃ d : Dg, fp2Field 4 (2 ^ 128) gf16Equiv d = c :=
  fp2Field_surjective 4 (2 ^ 128) (by norm_num) gf16Equiv c

/-- The cheating prover: no query, the false statement `()`, two zero messages. -/
noncomputable def zcCheatProver16 : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF16) × Unit) :=
  .ret ((), [zeroMsg16, zeroMsg16], ())

/-- **`IOPComponent.fs_sound` applied to the false claim**, with the cheating prover. -/
theorem zeroCheck_fs_sound_false :
    prH (fun H => ¬ gfZeroCheckF.lang (zcCheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfZeroCheckF.rounds gfZeroCheckF.width
          gfZeroCheckF.width_pos gfZeroCheckF.hasMsg zeroMsg16 (fun x τ (_ : Unit) => gfZeroCheckF.accepts x τ)
          bitChainDg H (zcCheatProver16.run H).1 (zcCheatProver16.run H).2.1 (zcCheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * (mleErr (Fintype.card GF16) 1 4 + sumcheckErr (Fintype.card GF16) 1 4)
        + ∑ i ∈ range gfZeroCheckF.rounds, gfZeroCheckF.err i
        + collBound (0 + ℓW gfZeroCheckF.rounds gfZeroCheckF.width + 1) Dg
        + collBound (0 + ℓW gfZeroCheckF.rounds gfZeroCheckF.width + 1 + 1) Dg :=
  gfZeroCheckF.fs_sound _ (by decide) bitChainDg zeroMsg16 _ (fun i _ => by
    show seqE 1 _ _ i ≤ _
    unfold seqE
    split
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl) 0 zcCheatProver16 trivial

/-- **The evaluated bound is below `1`**: the rounds' errors at most `4/16`. -/
theorem zeroCheck_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * (mleErr (Fintype.card GF16) 1 4 + sumcheckErr (Fintype.card GF16) 1 4)
        + ∑ i ∈ range gfZeroCheckF.rounds, gfZeroCheckF.err i
        + collBound (0 + ℓW gfZeroCheckF.rounds gfZeroCheckF.width + 1) Dg
        + collBound (0 + ℓW gfZeroCheckF.rounds gfZeroCheckF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (2 * 1 + 2 * (1 * (0 + 1))) ((zeroCheckIOP_err_sum (d := 0) (n := 1) 4 gf16_char0 gf16Equiv Nat.one_pos oneRel16
      oneRel16_deg (0, 0)).le.trans (by
    rw [mleErr, sumcheckErr, card_GF16]
    calc _ ≤ ((2 * 1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) + ((2 * (1 * (0 + 1)) : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) :=
          add_le_add (frac_bias_le 1 16 (by norm_num) (by norm_num))
            (nfrac_bias_le 1 (0 + 1) 16 (by norm_num) (by norm_num))
      _ = ((2 * 1 + 2 * (1 * (0 + 1)) : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.div_add_div_same, Nat.cast_add])) (by norm_num)
    (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace ZeroCheck

/-- **Premises and honest acceptance of the zero-check component**: the fixture is the two rounds' challenge digests;
the premise is the true claim (`R = 0` vanishes on the cube); honest acceptance: the verifier accepts the honest
two-round transcript at those digests. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg × Dg
  premises _ := gfZeroCheck.lang ()
  honestAccepts dd := gfZeroCheck.accepts () [(zeroMsg, [dd.1]), (zeroMsg, [dd.2])]

/-- The fixture digests `((0, 0), (0, 0))`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((0, 0), (0, 0)), fun _ => rfl, gfZeroCheck_accepts (0, 0) (0, 0)⟩

end ZeroCheck

end ZK60.Lib
