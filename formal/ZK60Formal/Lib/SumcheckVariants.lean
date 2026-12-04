/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the second foundation adapter: **the CFS-masked and the extended
sumcheck as components.**

`SoundSumcheck.lean`'s `sumcheck_sound_masked` and `sumcheck_sound_extended` say that the code's two sumcheck variants
turn a false claim into a false claim of a plain sumcheck, deterministically: the masked sumcheck runs on `f + c·g` with
the claim `S + c·Σ g` (the CFS mask `g`, the coefficient `c`); the extended one on `fe` over one more variable, with
`fe(·, 0) = f` and `fe(·, 1) = 0` on the cube. Here each is the plain component `sumcheckIOP` (`Lib/Sumcheck.lean`)
on the transformed statement, with the claim of the ORIGINAL statement as its language (`IOPComponent.withLang`):

* `IOPComponent.withLang`: a component whose claim is replaced by a stronger one (a false new claim gives a false old
  one); every other field unchanged.
* `masked_claim_false`, `extended_claim_false`: the two transforms (the proofs of the two lemmas' last steps).
* **`maskedSumcheckIOP`**: `n` rounds, per-round error `sumcheckErr |F| d p` (the mask does not change the bound).
* **`extendedSumcheckIOP`**: `n + 1` rounds at `sumcheckErr |F| d p`: the extension costs one round.
* The interactive theorems `sumcheck_sound_masked` / `sumcheck_sound_extended` are unchanged (they speak of
  `SoundSumcheck.lean`'s interactive `Accepts`, not of a component); their deterministic steps are the two lemmas here.
* **Witnesses** (`GF(4)`, degree 1, zero polynomials): the honest transcripts are accepted
  (`SumcheckVariants.nonVacuity`), and `masked_fs_sound_fixture` / `extended_fs_sound_fixture` apply
  `IOPComponent.fs_sound` through `finCodec` on the code's chain.
* **False-claim fixtures** (over `GF(16)`, `Lib/Sumcheck.lean`'s numbers): the masked claim `S = 1 ≠ Σ 0` and the
  extended claim `C = 1 ≠ Σ 0` are false (`gfMaskedF_false`, `gfExtendedF_false`); the cheating message `0, 1` is
  accepted at a challenge digest deriving `0` (`gfMaskedF_cheat`, `gfExtendedF_cheat`); `masked_fs_sound_false` /
  `extended_fs_sound_false` apply `IOPComponent.fs_sound` with the cheating prover, and the evaluated bounds are below
  `1` (`masked_false_bound_lt_one`, `extended_false_bound_lt_one`, each `≤ 4/16`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **A component with a stronger claim**: `lang'` with `¬ lang' x → ¬ c.lang x`; every other field unchanged. -/
def IOPComponent.withLang {Stmt Msg D : Type} [Fintype D] [Nonempty D] (c : IOPComponent Stmt Msg D)
    (lang' : Stmt → Prop) (h : ∀ x, ¬ lang' x → ¬ c.lang x) : IOPComponent Stmt Msg D where
  rounds := c.rounds
  width := c.width
  width_pos := c.width_pos
  hasMsg := c.hasMsg
  lang := lang'
  state := c.state
  err := c.err
  rbr := c.rbr
  start x hx := c.start x (h x hx)
  accepts := c.accepts
  final := c.final

section Transforms

variable {F : Type} [Field F]

/-- **The masked claim is false when the claim is** (`sumcheck_sound_masked`'s step): for `f`, `g` of individual
degree `≤ d` and any `c`, a false `S` gives a false `S + c·Σ g` about `f + c·g`, still of degree `≤ d`. -/
theorem masked_claim_false {n d : ℕ} {f g : (Fin n → F) → F} (hf : IndDegLE d f) (hg : IndDegLE d g) (c : F)
    {S : F} (hS : S ≠ cubeSum f) :
    IndDegLE d (fun x => f x + c * g x) ∧ S + c * cubeSum g ≠ cubeSum (fun x => f x + c * g x) := by
  refine ⟨hf.add_smul hg c, ?_⟩
  rw [cubeSum_add_smul]
  exact fun h => hS (add_right_cancel h)

/-- **The extended claim is false when the claim is** (`sumcheck_sound_extended`'s step): if `fe` restricts to `f` at
`y = 0` and vanishes at `y = 1` on the cube, `Σ fe = Σ f`. -/
theorem extended_claim_false {n : ℕ} {fe : (Fin (n + 1) → F) → F} (f : (Fin n → F) → F)
    (h0 : ∀ b : Fin n → Bool, fe (Fin.snoc (fun i => bit (b i)) 0) = f (fun i => bit (b i)))
    (h1 : ∀ b : Fin n → Bool, fe (Fin.snoc (fun i => bit (b i)) 1) = 0) {C : F} (hC : C ≠ cubeSum f) :
    C ≠ cubeSum fe := by
  have : cubeSum fe = cubeSum f := by
    rw [cubeSum_snoc]
    simp only [cubeSum, h0, h1, sum_const_zero, add_zero]
  rw [this]
  exact hC

end Transforms

section Components

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} {X : Type}

/-- The masked statement `(f + c·g, S + c·Σ g)` of a statement `(f, g, c, S)`. -/
def maskStmt {n : ℕ} (stmt : X → ((Fin n → F) → F) × ((Fin n → F) → F) × F × F) (x : X) :
    ((Fin n → F) → F) × F :=
  (fun y => (stmt x).1 y + (stmt x).2.2.1 * (stmt x).2.1 y,
    (stmt x).2.2.2 + (stmt x).2.2.1 * cubeSum (stmt x).2.1)

/-- **The CFS-masked sumcheck as a component**: the plain sumcheck on the masked statement; its claim: `f` or `g`
outside the degree promise, or `S = Σ f`. Per-round error `sumcheckErr |F| d p`. -/
noncomputable def maskedSumcheckIOP {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin n → F) → F) × ((Fin n → F) → F) × F × F) (d₀ : Dg) :
    IOPComponent X (Fin (d + 1) → F) Dg :=
  (sumcheckIOP hd ι (maskStmt stmt) d₀).withLang
    (fun x => ¬ IndDegLE d (stmt x).1 ∨ ¬ IndDegLE d (stmt x).2.1 ∨ (stmt x).2.2.2 = cubeSum (stmt x).1)
    (fun x hx => by
      simp only [not_or, not_not] at hx
      obtain ⟨hf, hg, hS⟩ := hx
      obtain ⟨hdeg, hne⟩ := masked_claim_false hf hg (stmt x).2.2.1 hS
      show ¬ (¬ IndDegLE d (maskStmt stmt x).1 ∨ (maskStmt stmt x).2 = cubeSum (maskStmt stmt x).1)
      rintro (h | h)
      · exact h hdeg
      · exact hne h)

/-- **The extended sumcheck as a component**: the plain sumcheck on `(fe, C)` over `n + 1` variables; its claim: `fe`
outside the degree promise, or not an extension of `f` (`fe(·, 0) = f`, `fe(·, 1) = 0` on the cube), or `C = Σ f`.
`n + 1` rounds at `sumcheckErr |F| d p`. -/
noncomputable def extendedSumcheckIOP {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin (n + 1) → F) → F) × ((Fin n → F) → F) × F) (d₀ : Dg) :
    IOPComponent X (Fin (d + 1) → F) Dg :=
  (sumcheckIOP hd ι (fun x => ((stmt x).1, (stmt x).2.2)) d₀).withLang
    (fun x => ¬ IndDegLE d (stmt x).1
      ∨ ¬ ((∀ b : Fin n → Bool, (stmt x).1 (Fin.snoc (fun i => bit (b i)) 0) = (stmt x).2.1 (fun i => bit (b i)))
        ∧ ∀ b : Fin n → Bool, (stmt x).1 (Fin.snoc (fun i => bit (b i)) 1) = 0)
      ∨ (stmt x).2.2 = cubeSum (stmt x).2.1)
    (fun x hx => by
      simp only [not_or, not_not] at hx
      obtain ⟨hfe, ⟨h0, h1⟩, hC⟩ := hx
      have hne := extended_claim_false (stmt x).2.1 h0 h1 hC
      show ¬ (¬ IndDegLE d (stmt x).1 ∨ (stmt x).2.2 = cubeSum (stmt x).1)
      rintro (h | h)
      · exact h hfe
      · exact hne h)

/-- The masked component's per-round error is the plain one. -/
theorem maskedSumcheckIOP_err {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin n → F) → F) × ((Fin n → F) → F) × F × F) (d₀ : Dg) (i : ℕ) :
    (maskedSumcheckIOP hd ι stmt d₀).err i = sumcheckErr (Fintype.card F) d p := rfl

/-- The extended component has one more round, each at the plain error. -/
theorem extendedSumcheckIOP_rounds {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin (n + 1) → F) → F) × ((Fin n → F) → F) × F) (d₀ : Dg) :
    (extendedSumcheckIOP hd ι stmt d₀).rounds = n + 1 := rfl

end Components

/-! ## Witnesses on `GF(4)` -/

section Witness

/-- The masked witness statement: `f = g = 0`, `c = 0`, `S = 0`, one variable. -/
noncomputable def zeroMaskStmt : Unit → ((Fin 1 → GF4) → GF4) × ((Fin 1 → GF4) → GF4) × GF4 × GF4 :=
  fun _ => (fun _ => 0, fun _ => 0, 0, 0)

/-- The extended witness statement: `fe = 0` over one variable, `f = 0` over none, `C = 0`. -/
noncomputable def zeroExtStmt : Unit → ((Fin 1 → GF4) → GF4) × ((Fin 0 → GF4) → GF4) × GF4 :=
  fun _ => (fun _ => 0, fun _ => 0, 0)

noncomputable def gfMasked : IOPComponent Unit (Fin 2 → GF4) Dg :=
  maskedSumcheckIOP (d := 1) gf4_char gf4Equiv zeroMaskStmt (0, 0)

noncomputable def gfExtended : IOPComponent Unit (Fin 2 → GF4) Dg :=
  extendedSumcheckIOP (d := 1) gf4_char gf4Equiv zeroExtStmt (0, 0)

theorem gfMasked_accepts (dg : Dg) : gfMasked.accepts () [(zeroMsg, [dg])] := by
  show scAccept (chalTr (fp2Field 2 (2 ^ 128) gf4Equiv) (0, 0) [(zeroMsg, [dg])]) 1
    (maskStmt zeroMaskStmt ()).1 (maskStmt zeroMaskStmt ()).2
  simp only [chalTr, List.map_cons, List.map_nil, scAccept]
  refine ⟨by simp [zeroMsg, maskStmt, zeroMaskStmt], ?_⟩
  rw [interpEval_zero]
  simp [maskStmt, zeroMaskStmt]

theorem gfExtended_accepts (dg : Dg) : gfExtended.accepts () [(zeroMsg, [dg])] := by
  show scAccept (chalTr (fp2Field 2 (2 ^ 128) gf4Equiv) (0, 0) [(zeroMsg, [dg])]) 1 (zeroExtStmt ()).1
    (zeroExtStmt ()).2.2
  simp only [chalTr, List.map_cons, List.map_nil, scAccept]
  refine ⟨by simp [zeroMsg, zeroExtStmt], ?_⟩
  rw [interpEval_zero]
  simp [zeroExtStmt]

/-- **`IOPComponent.fs_sound` applied to the masked component** on the code's chain through `finCodec`. -/
theorem masked_fs_sound_fixture :
    prH (fun H => ¬ gfMasked.lang (gfProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfMasked.rounds gfMasked.width
          gfMasked.width_pos gfMasked.hasMsg zeroMsg (fun x τ (_ : Unit) => gfMasked.accepts x τ) bitChainDg H
          (gfProver.run H).1 (gfProver.run H).2.1 (gfProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF4) 1 2 + ∑ i ∈ range gfMasked.rounds, gfMasked.err i
        + collBound (0 + ℓW gfMasked.rounds gfMasked.width + 1) Dg
        + collBound (0 + ℓW gfMasked.rounds gfMasked.width + 1 + 1) Dg :=
  gfMasked.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun _ _ => le_rfl) 0 gfProver trivial

/-- **`IOPComponent.fs_sound` applied to the extended component** on the code's chain through `finCodec`. -/
theorem extended_fs_sound_fixture :
    prH (fun H => ¬ gfExtended.lang (gfProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfExtended.rounds gfExtended.width
          gfExtended.width_pos gfExtended.hasMsg zeroMsg (fun x τ (_ : Unit) => gfExtended.accepts x τ) bitChainDg H
          (gfProver.run H).1 (gfProver.run H).2.1 (gfProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF4) 1 2 + ∑ i ∈ range gfExtended.rounds, gfExtended.err i
        + collBound (0 + ℓW gfExtended.rounds gfExtended.width + 1) Dg
        + collBound (0 + ℓW gfExtended.rounds gfExtended.width + 1 + 1) Dg :=
  gfExtended.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun _ _ => le_rfl) 0 gfProver trivial

end Witness

/-! ## False-claim fixtures over `GF(16)` -/

section FalseClaim

/-- The masked false claim: `f = g = 0`, `c = 0`, the claimed sum `S = 1 ≠ Σ f`. -/
noncomputable def falseMaskStmt16 : Unit → ((Fin 1 → GF16) → GF16) × ((Fin 1 → GF16) → GF16) × GF16 × GF16 :=
  fun _ => (fun _ => 0, fun _ => 0, 0, 1)

/-- The extended false claim: `fe = 0` over one variable, `f = 0` over none, `C = 1 ≠ Σ f`. -/
noncomputable def falseExtStmt16 : Unit → ((Fin 1 → GF16) → GF16) × ((Fin 0 → GF16) → GF16) × GF16 :=
  fun _ => (fun _ => 0, fun _ => 0, 1)

noncomputable def gfMaskedF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  maskedSumcheckIOP (d := 1) gf16_char gf16Equiv falseMaskStmt16 (0, 0)

noncomputable def gfExtendedF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  extendedSumcheckIOP (d := 1) gf16_char gf16Equiv falseExtStmt16 (0, 0)

/-- The masked claim is false: both polynomials have degree `≤ 1`, and `1 ≠ 0 = Σ f`. -/
theorem gfMaskedF_false : ¬ gfMaskedF.lang () := by
  rintro (h | h | h)
  · exact h (fun _ _ => ⟨0, by simp, fun _ => by simp [falseMaskStmt16]⟩)
  · exact h (fun _ _ => ⟨0, by simp, fun _ => by simp [falseMaskStmt16]⟩)
  · simp [falseMaskStmt16, cubeSum] at h

/-- The extended claim is false: `fe` has degree `≤ 1` and extends `f`, and `1 ≠ 0 = Σ f`. -/
theorem gfExtendedF_false : ¬ gfExtendedF.lang () := by
  rintro (h | h | h)
  · exact h (fun _ _ => ⟨0, by simp, fun _ => by simp [falseExtStmt16]⟩)
  · exact h ⟨fun _ => rfl, fun _ => rfl⟩
  · simp [falseExtStmt16, cubeSum] at h

/-- **The masked cheat is accepted** at a challenge digest deriving `0`. -/
theorem gfMaskedF_cheat (d : Dg) (hd0 : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    gfMaskedF.accepts () [(cheatMsg16, [d])] := by
  show cheatMsg16 0 + cheatMsg16 1 = 1 + 0 * cubeSum (fun _ : Fin 1 → GF16 => (0 : GF16))
    ∧ interpEval cheatMsg16 (fp2Field 4 (2 ^ 128) gf16Equiv d) = 0 + 0 * 0
  refine ⟨by simp [cheatMsg16], ?_⟩
  rw [hd0, interpEval_zero_node gf16_char]
  simp [cheatMsg16]

/-- **The extended cheat is accepted** at a challenge digest deriving `0`. -/
theorem gfExtendedF_cheat (d : Dg) (hd0 : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    gfExtendedF.accepts () [(cheatMsg16, [d])] := by
  show cheatMsg16 0 + cheatMsg16 1 = 1 ∧ interpEval cheatMsg16 (fp2Field 4 (2 ^ 128) gf16Equiv d) = 0
  refine ⟨by simp [cheatMsg16], ?_⟩
  rw [hd0, interpEval_zero_node gf16_char]
  simp [cheatMsg16]

/-- **`IOPComponent.fs_sound` applied to the masked false claim**, with the cheating prover. -/
theorem masked_fs_sound_false :
    prH (fun H => ¬ gfMaskedF.lang (cheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfMaskedF.rounds gfMaskedF.width
          gfMaskedF.width_pos gfMaskedF.hasMsg cheatMsg16 (fun x τ (_ : Unit) => gfMaskedF.accepts x τ) bitChainDg H
          (cheatProver16.run H).1 (cheatProver16.run H).2.1 (cheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfMaskedF.rounds, gfMaskedF.err i
        + collBound (0 + ℓW gfMaskedF.rounds gfMaskedF.width + 1) Dg
        + collBound (0 + ℓW gfMaskedF.rounds gfMaskedF.width + 1 + 1) Dg :=
  gfMaskedF.fs_sound _ (by decide) bitChainDg cheatMsg16 _ (fun _ _ => le_rfl) 0 cheatProver16 trivial

/-- **The masked bound is below `1`** (at most `4/16`). -/
theorem masked_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfMaskedF.rounds, gfMaskedF.err i
        + collBound (0 + ℓW gfMaskedF.rounds gfMaskedF.width + 1) Dg
        + collBound (0 + ℓW gfMaskedF.rounds gfMaskedF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one 2 (by
    show ∑ _i ∈ range 1, sumcheckErr (Fintype.card GF16) 1 4 ≤ _
    rw [Finset.sum_range_one, sumcheckErr, card_GF16]
    exact frac_bias_le 1 16 (by norm_num) (by norm_num)) (by norm_num) (by decide)

/-- **`IOPComponent.fs_sound` applied to the extended false claim**, with the cheating prover. -/
theorem extended_fs_sound_false :
    prH (fun H => ¬ gfExtendedF.lang (cheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfExtendedF.rounds gfExtendedF.width
          gfExtendedF.width_pos gfExtendedF.hasMsg cheatMsg16 (fun x τ (_ : Unit) => gfExtendedF.accepts x τ)
          bitChainDg H (cheatProver16.run H).1 (cheatProver16.run H).2.1 (cheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfExtendedF.rounds, gfExtendedF.err i
        + collBound (0 + ℓW gfExtendedF.rounds gfExtendedF.width + 1) Dg
        + collBound (0 + ℓW gfExtendedF.rounds gfExtendedF.width + 1 + 1) Dg :=
  gfExtendedF.fs_sound _ (by decide) bitChainDg cheatMsg16 _ (fun _ _ => le_rfl) 0 cheatProver16 trivial

/-- **The extended bound is below `1`** (at most `4/16`). -/
theorem extended_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfExtendedF.rounds, gfExtendedF.err i
        + collBound (0 + ℓW gfExtendedF.rounds gfExtendedF.width + 1) Dg
        + collBound (0 + ℓW gfExtendedF.rounds gfExtendedF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one 2 (by
    show ∑ _i ∈ range 1, sumcheckErr (Fintype.card GF16) 1 4 ≤ _
    rw [Finset.sum_range_one, sumcheckErr, card_GF16]
    exact frac_bias_le 1 16 (by norm_num) (by norm_num)) (by norm_num) (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace SumcheckVariants

/-- **Premises and honest acceptance of the two variants**: the fixture is the round's challenge digest; the premises
are the true original claims (`0 = Σ 0`) with the degree promise and, for the extension, the two restriction
conditions; honest acceptance: both verifiers accept the honest one-round transcript at that digest. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg
  premises _ := gfMasked.lang () ∧ gfExtended.lang ()
  honestAccepts dg := gfMasked.accepts () [(zeroMsg, [dg])] ∧ gfExtended.accepts () [(zeroMsg, [dg])]

/-- The fixture digest `(0, 0)`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 0), ⟨Or.inr (Or.inr (by simp [zeroMaskStmt, cubeSum])), Or.inr (Or.inr (by simp [zeroExtStmt, cubeSum]))⟩,
    gfMasked_accepts (0, 0), gfExtended_accepts (0, 0)⟩

end SumcheckVariants

end ZK60.Lib
