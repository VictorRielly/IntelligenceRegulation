/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the fourth foundation adapter: **the batching round as a component,
and the batched zero-check as a composition of three components.**

`FSComposeBlock.lean` proves the batching round round-by-round sound (`batch_rbrWide`): if one of `k` relations is
nonzero somewhere, their combination with the `k` coefficients the round's digests derive (`challenge_fp2_vec`)
vanishes everywhere with probability at most `1/|F|·(1 + p/2^128)^(2k)` (`batch_prob`). Here:

* **`batchIOP`**: one round of `k` squeezes, no message; its claim: every relation vanishes everywhere; its state and
  its check: the combination vanishes everywhere. Per-round error **`batchErr |F| k p = 1/|F|·(1 + p/2^128)^(2k)`**
  (D103); its proof is `batch_rbrWide`, unchanged.
* **`batchedZeroCheckIOP`**: `batchIOP` (the coefficients `μ`) on the cube values of `k` relations of individual
  degree `≤ d`, then `zeroCheckIOP` (`Lib/ZeroCheck.lean`) on the combination `Σ μ_i·R_i` (`bzRel`, still of degree
  `≤ d`), by `IOPComponent.seq` with the hand-off `batchedZeroCheck_hand`. Its claim: every relation vanishes on the
  cube. Budget (`batchedZeroCheckIOP_budget_total`): `batchErr |F| k p + (mleErr |F| n p + n·sumcheckErr |F| (d + 1) p)`.
* **Witness** (`GF(4)`, `k = 2`, `n = 1`, `d = 0`, both relations `0`): the honest transcripts are accepted
  (`Batch.nonVacuity`), and `batch_fs_sound_fixture` / `batchedZeroCheck_fs_sound_fixture` apply
  `IOPComponent.fs_sound` through `finCodec` on the code's chain.
* **False-claim fixtures** (`GF(16)`, the relations `0` and `1`): both claims are false (`gfBatchF_false`,
  `gfBZF_false`); a coefficient digest deriving `μ₁ = 0` makes the cheat accepted (`gfBatchF_cheat`, `gfBZF_cheat`:
  the combination vanishes, so the zero messages pass); `batch_fs_sound_false` / `batchedZeroCheck_fs_sound_false`
  apply `IOPComponent.fs_sound` with the cheating provers, and the evaluated bounds are below `1`
  (`batch_false_bound_lt_one`: errors `≤ 2/16`; `batchedZeroCheck_false_bound_lt_one`: errors `≤ 6/16`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.ZeroCheck
import ZK60Formal.StageExtractCore
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **The batching round's error** at field size `cardF`, `k` coefficients and `challenge_fp2` modulus `p`:
`1/|F|·(1 + p/2^128)^(2k)` (D103). -/
noncomputable def batchErr (cardF k p : ℕ) : ℝ≥0∞ :=
  (1 : ℝ≥0∞) / cardF * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * k)

section Components

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The batching round as a component**: one round of `k` squeezes, no message; the claim: every relation `R y i`
vanishes everywhere; the state and the check: their combination with the derived coefficients vanishes everywhere. -/
noncomputable def batchIOP {Y M β : Type} (p : ℕ) [NeZero p] (ι : ZMod p × ZMod p ≃ F) {k : ℕ} (hk : 0 < k)
    (R : Y → Fin k → β → F) (d₀ : Dg) : IOPComponent Y M Dg where
  rounds := 1
  width _ := k
  width_pos _ := hk
  hasMsg _ := false
  lang y := ∀ i z, R y i z = 0
  state := batchSt p ι R d₀
  err _ := batchErr (Fintype.card F) k p
  rbr := (batch_rbrWide (M := M) p ι R d₀).toT
  start _ hy := hy
  accepts := batchSt p ι R d₀
  final _ _ _ h := h

/-- The batching round's errors: one round at `batchErr`. -/
theorem batchIOP_err_sum {Y M β : Type} (p : ℕ) [NeZero p] (ι : ZMod p × ZMod p ≃ F) {k : ℕ} (hk : 0 < k)
    (R : Y → Fin k → β → F) (d₀ : Dg) :
    ∑ i ∈ range (batchIOP (M := M) p ι hk R d₀).rounds, (batchIOP (M := M) p ι hk R d₀).err i
      = batchErr (Fintype.card F) k p := by
  show ∑ _i ∈ range 1, batchErr (Fintype.card F) k p = _
  rw [Finset.sum_range_one]

/-- The batching round's budget. -/
theorem batchIOP_budget_total {Y M β : Type} (p : ℕ) [NeZero p] (ι : ZMod p × ZMod p ≃ F) {k : ℕ} (hk : 0 < k)
    (R : Y → Fin k → β → F) (d₀ : Dg) :
    (batchIOP (M := M) p ι hk R d₀).budget.total () = batchErr (Fintype.card F) k p := by
  rw [IOPComponent.budget_total, batchIOP_err_sum]

/-- **The batching coefficients** read off the transcript before the zero-check: the `μ` round's digests. -/
def bzCoef {M : Type} (p : ℕ) (ι : ZMod p × ZMod p ≃ F) (d₀ : Dg) {k : ℕ} : List (M × List Dg) → Fin k → F
  | [(_, ds)] => fun i => fp2Field p (2 ^ 128) ι (vecOf d₀ k ds i)
  | _ => fun _ => 0

variable {d n k : ℕ} {X : Type}

/-- **The combination** `Σ μ_i·R_i` with the coefficients of the `μ` round, the zero-check's relation. -/
def bzRel (p : ℕ) (ι : ZMod p × ZMod p ≃ F) (d₀ : Dg) (Rs : X → Fin k → (Fin n → F) → F)
    (y : X × List ((Fin (d + 2) → F) × List Dg)) (z : Fin n → F) : F :=
  ∑ i, bzCoef p ι d₀ y.2 i * Rs y.1 i z

omit [Fintype F] [DecidableEq F] in
/-- The combination keeps the relations' individual degree. -/
theorem bzRel_deg (p : ℕ) (ι : ZMod p × ZMod p ≃ F) (d₀ : Dg) (Rs : X → Fin k → (Fin n → F) → F)
    (hRs : ∀ x i, IndDegLE d (Rs x i)) : ∀ y, IndDegLE d (bzRel (d := d) p ι d₀ Rs y) :=
  fun y => ZK60.StageX.IndDegLE.wsum (fun i => hRs y.1 i) _

/-- The relations' cube values, as the batching round's table. -/
def bzTable (Rs : X → Fin k → (Fin n → F) → F) (x : X) (i : Fin k) (b : Fin n → Bool) : F :=
  Rs x i (fun j => bit (b j))

/-- **The batched zero-check's hand-off**: the zero-check's claim `Σ μ_i·R_i = 0` on the cube true makes the batching
round's state true. -/
theorem batchedZeroCheck_hand (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F) (hk : 0 < k)
    (hn : 0 < n) (Rs : X → Fin k → (Fin n → F) → F) (hRs : ∀ x i, IndDegLE d (Rs x i)) (d₀ : Dg) :
    ∀ x (τ₁ : List ((Fin (d + 2) → F) × List Dg)),
      τ₁.length = (batchIOP (M := Fin (d + 2) → F) p ι hk (bzTable Rs) d₀).rounds →
      (zeroCheckIOP p hd ι hn (bzRel p ι d₀ Rs) (bzRel_deg p ι d₀ Rs hRs) d₀).state (x, τ₁) [] →
      (batchIOP (M := Fin (d + 2) → F) p ι hk (bzTable Rs) d₀).state x τ₁ := by
  intro x τ₁ hτ hS
  obtain ⟨⟨m, ds⟩, rfl⟩ : ∃ e, τ₁ = [e] := List.length_eq_one_iff.mp hτ
  have h0 : ∀ b : Fin n → Bool, bzRel (d := d) p ι d₀ Rs (x, [(m, ds)]) (fun i => bit (b i)) = 0 := hS
  exact h0

/-- **The batched zero-check as a component**: the coefficients `μ` on the relations' cube values, then the
zero-check of `Σ μ_i·R_i`. Its claim: every relation vanishes on the cube. -/
noncomputable def batchedZeroCheckIOP (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (hk : 0 < k) (hn : 0 < n) (Rs : X → Fin k → (Fin n → F) → F) (hRs : ∀ x i, IndDegLE d (Rs x i)) (d₀ : Dg) :
    IOPComponent X (Fin (d + 2) → F) Dg :=
  (batchIOP (M := Fin (d + 2) → F) p ι hk (bzTable Rs) d₀).seq
    (zeroCheckIOP p hd ι hn (bzRel p ι d₀ Rs) (bzRel_deg p ι d₀ Rs hRs) d₀)
    (batchedZeroCheck_hand p hd ι hk hn Rs hRs d₀)

/-- The batched zero-check's claim is that every relation vanishes on the cube. -/
theorem batchedZeroCheckIOP_lang (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (hk : 0 < k) (hn : 0 < n) (Rs : X → Fin k → (Fin n → F) → F) (hRs : ∀ x i, IndDegLE d (Rs x i)) (d₀ : Dg)
    (x : X) :
    (batchedZeroCheckIOP p hd ι hk hn Rs hRs d₀).lang x ↔ ∀ i (b : Fin n → Bool), Rs x i (fun j => bit (b j)) = 0 :=
  Iff.rfl

/-- The batched zero-check's budget: the batching term, the `τ` term and `n` sumcheck rounds. -/
theorem batchedZeroCheckIOP_budget_total (p : ℕ) [NeZero p] (hd : d + 1 < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (hk : 0 < k) (hn : 0 < n) (Rs : X → Fin k → (Fin n → F) → F) (hRs : ∀ x i, IndDegLE d (Rs x i)) (d₀ : Dg) :
    (batchedZeroCheckIOP p hd ι hk hn Rs hRs d₀).budget.total ()
      = batchErr (Fintype.card F) k p
        + (mleErr (Fintype.card F) n p + (n : ℝ≥0∞) * sumcheckErr (Fintype.card F) (d + 1) p) := by
  rw [IOPComponent.budget_total, batchedZeroCheckIOP, seq_err_sum, batchIOP_err_sum, zeroCheckIOP_err_sum]

end Components

/-! ## The witness: `GF(4)`, two relations, both `0` -/

section Witness

/-- The witness relations' table: two relations on one point, both `0`. -/
noncomputable def gfBatchTable : Unit → Fin 2 → Unit → GF4 := fun _ _ _ => 0

/-- **The witness batching round**: two coefficients over `GF(4)`. -/
noncomputable def gfBatch : IOPComponent Unit (Fin 2 → GF4) Dg :=
  batchIOP (M := Fin 2 → GF4) 2 gf4Equiv (k := 2) two_pos gfBatchTable (0, 0)

/-- The honest one-round transcript is accepted at any two coefficient digests. -/
theorem gfBatch_accepts (d₁ d₂ : Dg) : gfBatch.accepts () [(zeroMsg, [d₁, d₂])] := by
  intro z
  simp [gfBatchTable]

/-- The witness relations of the batched zero-check: two relations over one variable, both `0`. -/
noncomputable def gfRels : Unit → Fin 2 → (Fin 1 → GF4) → GF4 := fun _ _ _ => 0

theorem gfRels_deg : ∀ x i, IndDegLE 0 (gfRels x i) := fun _ _ _ _ => ⟨0, by simp, fun _ => by simp [gfRels]⟩

/-- **The witness batched zero-check**: two relations, one variable, degree `0`. -/
noncomputable def gfBZ : IOPComponent Unit (Fin 2 → GF4) Dg :=
  batchedZeroCheckIOP (d := 0) (n := 1) (k := 2) 2 gf4_char0 gf4Equiv two_pos Nat.one_pos gfRels gfRels_deg (0, 0)

/-- The honest transcript (the `μ` round, the `τ` round, one sumcheck round with the zero message) is accepted. -/
theorem gfBZ_accepts (dμ₁ dμ₂ dτ dg : Dg) :
    gfBZ.accepts () [(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])] := by
  show scAccept (chalTr (fp2Field 2 (2 ^ 128) gf4Equiv) (0, 0)
      (([(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])].drop 1).drop 1)) 1
    (zcStmt (d := 0) 2 gf4Equiv (0, 0) (bzRel (d := 0) 2 gf4Equiv (0, 0) gfRels)
      (((), [(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])].take 1),
        ([(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])].drop 1).take 1)).1
    (zcStmt (d := 0) 2 gf4Equiv (0, 0) (bzRel (d := 0) 2 gf4Equiv (0, 0) gfRels)
      (((), [(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])].take 1),
        ([(zeroMsg, [dμ₁, dμ₂]), (zeroMsg, [dτ]), (zeroMsg, [dg])].drop 1).take 1)).2
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, chalTr, List.map_cons,
    List.map_nil, scAccept]
  refine ⟨by simp [zeroMsg, zcStmt], ?_⟩
  rw [interpEval_zero]
  simp [zcStmt, bzRel, gfRels]

/-- **`IOPComponent.fs_sound` applied to the batching component** on the code's chain through `finCodec`. -/
theorem batch_fs_sound_fixture :
    prH (fun H => ¬ gfBatch.lang (gfProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfBatch.rounds gfBatch.width
          gfBatch.width_pos gfBatch.hasMsg zeroMsg (fun x τ (_ : Unit) => gfBatch.accepts x τ) bitChainDg H
          (gfProver.run H).1 (gfProver.run H).2.1 (gfProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * batchErr (Fintype.card GF4) 2 2 + ∑ i ∈ range gfBatch.rounds, gfBatch.err i
        + collBound (0 + ℓW gfBatch.rounds gfBatch.width + 1) Dg
        + collBound (0 + ℓW gfBatch.rounds gfBatch.width + 1 + 1) Dg :=
  gfBatch.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun _ _ => le_rfl) 0 gfProver trivial

/-- The zero-query prover of the batched fixture: the true statement `()` with three zero messages. -/
noncomputable def bzProver : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF4) × Unit) :=
  .ret ((), [zeroMsg, zeroMsg, zeroMsg], ())

/-- **`IOPComponent.fs_sound` applied to the batched zero-check** on the code's chain through `finCodec`; `εmax` is
the sum of the three rounds' kinds of error. -/
theorem batchedZeroCheck_fs_sound_fixture :
    prH (fun H => ¬ gfBZ.lang (bzProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfBZ.rounds gfBZ.width
          gfBZ.width_pos gfBZ.hasMsg zeroMsg (fun x τ (_ : Unit) => gfBZ.accepts x τ) bitChainDg H
          (bzProver.run H).1 (bzProver.run H).2.1 (bzProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * (batchErr (Fintype.card GF4) 2 2
          + (mleErr (Fintype.card GF4) 1 2 + sumcheckErr (Fintype.card GF4) 1 2))
        + ∑ i ∈ range gfBZ.rounds, gfBZ.err i
        + collBound (0 + ℓW gfBZ.rounds gfBZ.width + 1) Dg
        + collBound (0 + ℓW gfBZ.rounds gfBZ.width + 1 + 1) Dg :=
  gfBZ.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun i _ => by
    show seqE 1 _ (seqE 1 _ _) i ≤ _
    unfold seqE
    split
    · exact le_add_right le_rfl
    · split
      · exact le_add_left (le_add_right le_rfl)
      · exact le_add_left (le_add_left le_rfl)) 0 bzProver trivial

end Witness

/-! ## False-claim fixtures over `GF(16)` -/

section FalseClaim

/-- The false relations' table: on one point, the relation `0`, then the relation `1`. -/
noncomputable def falseTable16 : Unit → Fin 2 → Unit → GF16 := fun _ i _ => ((i : ℕ) : GF16)

/-- **The false-claim batching round**: two coefficients over `GF(16)`. -/
noncomputable def gfBatchF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  batchIOP (M := Fin 2 → GF16) 4 gf16Equiv (k := 2) two_pos falseTable16 (0, 0)

/-- The claim is false: the second relation is `1`. -/
theorem gfBatchF_false : ¬ gfBatchF.lang () := fun h => by simpa [falseTable16] using h 1 ()

/-- **The cheat is accepted** when the second coefficient's digest derives `0`. -/
theorem gfBatchF_cheat (d₁ d₂ : Dg) (h₂ : fp2Field 4 (2 ^ 128) gf16Equiv d₂ = 0) :
    gfBatchF.accepts () [(zeroMsg16, [d₁, d₂])] := by
  intro z
  show ∑ i : Fin 2, fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 2 [d₁, d₂] i) * falseTable16 () i z = 0
  rw [Fin.sum_univ_two]
  show fp2Field 4 (2 ^ 128) gf16Equiv d₁ * falseTable16 () 0 z + fp2Field 4 (2 ^ 128) gf16Equiv d₂ * falseTable16 () 1 z
    = 0
  rw [h₂]
  simp [falseTable16]

/-- The cheating prover of the batching round: the false statement `()`, one (unread) message. -/
noncomputable def batchCheatProver16 : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF16) × Unit) :=
  .ret ((), [zeroMsg16], ())

/-- **`IOPComponent.fs_sound` applied to the false batching claim.** -/
theorem batch_fs_sound_false :
    prH (fun H => ¬ gfBatchF.lang (batchCheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfBatchF.rounds gfBatchF.width
          gfBatchF.width_pos gfBatchF.hasMsg zeroMsg16 (fun x τ (_ : Unit) => gfBatchF.accepts x τ) bitChainDg H
          (batchCheatProver16.run H).1 (batchCheatProver16.run H).2.1 (batchCheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * batchErr (Fintype.card GF16) 2 4 + ∑ i ∈ range gfBatchF.rounds, gfBatchF.err i
        + collBound (0 + ℓW gfBatchF.rounds gfBatchF.width + 1) Dg
        + collBound (0 + ℓW gfBatchF.rounds gfBatchF.width + 1 + 1) Dg :=
  gfBatchF.fs_sound _ (by decide) bitChainDg zeroMsg16 _ (fun _ _ => le_rfl) 0 batchCheatProver16 trivial

/-- `batchErr` over `GF(16)` at `k = 2`, `p = 4`: at most `2/16`. -/
theorem batchErr16_le : batchErr (Fintype.card GF16) 2 4 ≤ ((2 * 1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
  rw [batchErr, card_GF16]
  calc (1 : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * (1 + ((4 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * 2)
      = ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * (1 + ((4 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * 2) := by
        rw [Nat.cast_one]
    _ ≤ _ := frac_bias_le 1 16 (by norm_num) (by norm_num)

/-- **The evaluated bound is below `1`**: the round's error at most `2/16`. -/
theorem batch_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * batchErr (Fintype.card GF16) 2 4 + ∑ i ∈ range gfBatchF.rounds, gfBatchF.err i
        + collBound (0 + ℓW gfBatchF.rounds gfBatchF.width + 1) Dg
        + collBound (0 + ℓW gfBatchF.rounds gfBatchF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (2 * 1) ((batchIOP_err_sum (M := Fin 2 → GF16) 4 gf16Equiv two_pos falseTable16 (0, 0)).le.trans
    batchErr16_le) (by norm_num) (by decide)

/-- The false relations of the batched zero-check: over one variable, the constants `0` and `1`. -/
noncomputable def falseRels16 : Unit → Fin 2 → (Fin 1 → GF16) → GF16 := fun _ i _ => ((i : ℕ) : GF16)

theorem falseRels16_deg : ∀ x i, IndDegLE 0 (falseRels16 x i) :=
  fun _ i _ _ => ⟨Polynomial.C ((i : ℕ) : GF16), by simp, fun _ => by simp [falseRels16]⟩

/-- **The false-claim batched zero-check**: two relations, one variable, degree `0`, over `GF(16)`. -/
noncomputable def gfBZF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  batchedZeroCheckIOP (d := 0) (n := 1) (k := 2) 4 gf16_char0 gf16Equiv two_pos Nat.one_pos falseRels16
    falseRels16_deg (0, 0)

/-- The claim is false: the second relation is `1` on the cube. -/
theorem gfBZF_false : ¬ gfBZF.lang () := fun h => by simpa [bzTable, falseRels16] using h 1 (fun _ => false)

/-- **The cheat is accepted** when the second coefficient's digest derives `0`: the combination `μ₀·0 + 0·1`
vanishes, and the zero messages pass its zero-check. -/
theorem gfBZF_cheat (dμ₁ dμ₂ dτ dr : Dg) (h₂ : fp2Field 4 (2 ^ 128) gf16Equiv dμ₂ = 0) :
    gfBZF.accepts () [(zeroMsg16, [dμ₁, dμ₂]), (zeroMsg16, [dτ]), (zeroMsg16, [dr])] := by
  have hb : bzRel (d := 0) 4 gf16Equiv (0, 0) falseRels16 ((), [(zeroMsg16, [dμ₁, dμ₂])]) = fun _ => 0 := by
    funext z
    show ∑ i : Fin 2, fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 2 [dμ₁, dμ₂] i) * falseRels16 () i z = 0
    rw [Fin.sum_univ_two]
    show fp2Field 4 (2 ^ 128) gf16Equiv dμ₁ * falseRels16 () 0 z
      + fp2Field 4 (2 ^ 128) gf16Equiv dμ₂ * falseRels16 () 1 z = 0
    rw [h₂]
    simp [falseRels16]
  show zeroMsg16 0 + zeroMsg16 1 = 0
    ∧ interpEval zeroMsg16 (fp2Field 4 (2 ^ 128) gf16Equiv dr)
      = eqPoly (fun j : Fin 1 => fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 1 [dτ] j))
          (Fin.cons (fp2Field 4 (2 ^ 128) gf16Equiv dr) Fin.elim0 : Fin 1 → GF16)
        * bzRel (d := 0) 4 gf16Equiv (0, 0) falseRels16 ((), [(zeroMsg16, [dμ₁, dμ₂])])
          (Fin.cons (fp2Field 4 (2 ^ 128) gf16Equiv dr) Fin.elim0 : Fin 1 → GF16)
  rw [hb]
  refine ⟨by simp [zeroMsg16], ?_⟩
  simp [interpEval, zeroMsg16]

/-- The cheating prover of the batched zero-check: the false statement `()`, three zero messages. -/
noncomputable def bzCheatProver16 : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF16) × Unit) :=
  .ret ((), [zeroMsg16, zeroMsg16, zeroMsg16], ())

/-- **`IOPComponent.fs_sound` applied to the false batched zero-check claim.** -/
theorem batchedZeroCheck_fs_sound_false :
    prH (fun H => ¬ gfBZF.lang (bzCheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfBZF.rounds gfBZF.width
          gfBZF.width_pos gfBZF.hasMsg zeroMsg16 (fun x τ (_ : Unit) => gfBZF.accepts x τ) bitChainDg H
          (bzCheatProver16.run H).1 (bzCheatProver16.run H).2.1 (bzCheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * (batchErr (Fintype.card GF16) 2 4
          + (mleErr (Fintype.card GF16) 1 4 + sumcheckErr (Fintype.card GF16) 1 4))
        + ∑ i ∈ range gfBZF.rounds, gfBZF.err i
        + collBound (0 + ℓW gfBZF.rounds gfBZF.width + 1) Dg
        + collBound (0 + ℓW gfBZF.rounds gfBZF.width + 1 + 1) Dg :=
  gfBZF.fs_sound _ (by decide) bitChainDg zeroMsg16 _ (fun i _ => by
    show seqE 1 _ (seqE 1 _ _) i ≤ _
    unfold seqE
    split
    · exact le_add_right le_rfl
    · split
      · exact le_add_left (le_add_right le_rfl)
      · exact le_add_left (le_add_left le_rfl)) 0 bzCheatProver16 trivial

/-- **The evaluated bound is below `1`**: the rounds' errors at most `6/16`. -/
theorem batchedZeroCheck_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * (batchErr (Fintype.card GF16) 2 4
          + (mleErr (Fintype.card GF16) 1 4 + sumcheckErr (Fintype.card GF16) 1 4))
        + ∑ i ∈ range gfBZF.rounds, gfBZF.err i
        + collBound (0 + ℓW gfBZF.rounds gfBZF.width + 1) Dg
        + collBound (0 + ℓW gfBZF.rounds gfBZF.width + 1 + 1) Dg < 1 := by
  have hsum := (IOPComponent.budget_total gfBZF).symm.trans
    (batchedZeroCheckIOP_budget_total (d := 0) (n := 1) (k := 2) 4 gf16_char0 gf16Equiv two_pos Nat.one_pos
      falseRels16 falseRels16_deg (0, 0))
  refine fs_bound_lt_one (2 * 1 + (2 * 1 + 2 * (1 * (0 + 1)))) (hsum.le.trans ?_) (by norm_num) (by decide)
  rw [mleErr, sumcheckErr]
  calc _ ≤ ((2 * 1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞)
        + (((2 * 1 : ℕ) : ℝ≥0∞) / ((Fintype.card GF16 : ℕ) : ℝ≥0∞)
          + ((2 * (1 * (0 + 1)) : ℕ) : ℝ≥0∞) / ((Fintype.card GF16 : ℕ) : ℝ≥0∞)) :=
        add_le_add batchErr16_le
          (add_le_add (frac_bias_le 1 (Fintype.card GF16) (by norm_num) (by norm_num))
            (nfrac_bias_le 1 (0 + 1) (Fintype.card GF16) (by norm_num) (by norm_num)))
    _ = ((2 * 1 + (2 * 1 + 2 * (1 * (0 + 1))) : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
        rw [card_GF16, ENNReal.div_add_div_same, ENNReal.div_add_div_same, Nat.cast_add, Nat.cast_add]

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Batch

/-- **Premises and honest acceptance of the batching component and the batched zero-check**: the fixture is the
rounds' challenge digests; the premises are the true claims (both relations `0`, the second on the cube) with the
relations' degree promise; honest acceptance: both verifiers accept their honest transcripts at those digests. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg × Dg × Dg × Dg
  premises _ := gfBatch.lang () ∧ gfBZ.lang () ∧ ∀ x i, IndDegLE 0 (gfRels x i)
  honestAccepts dd := gfBatch.accepts () [(zeroMsg, [dd.1, dd.2.1])]
    ∧ gfBZ.accepts () [(zeroMsg, [dd.1, dd.2.1]), (zeroMsg, [dd.2.2.1]), (zeroMsg, [dd.2.2.2])]

/-- The fixture digests all `(0, 0)`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((0, 0), (0, 0), (0, 0), (0, 0)), ⟨fun _ _ => rfl, fun _ _ => rfl, gfRels_deg⟩,
    gfBatch_accepts (0, 0) (0, 0), gfBZ_accepts (0, 0) (0, 0) (0, 0) (0, 0)⟩

end Batch

end ZK60.Lib
