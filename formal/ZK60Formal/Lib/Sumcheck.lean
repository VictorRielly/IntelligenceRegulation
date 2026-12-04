/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the first foundation adapter: **the plain sumcheck as a component.**

`FSSumcheck.lean` proves the sumcheck round-by-round sound (`sumcheck_rbr`, at most `d` escaping challenges per round)
and `FSComposeBlock.lean` carried it to digests with the code's `challenge_fp2` (`sumcheck_rbrWide_code`). Here that
proof, with the bridge it uses (`chalTr`, `rbrWide_of_rbrSound`) and the state on digest transcripts (`scStW`), moves
unchanged into this module, and the sumcheck becomes an `IOPComponent`:

* **`sumcheckIOP`**: `n` rounds of one squeeze each, every round a message (the round polynomial's `d + 1` values); the
  claim: `f` outside the degree promise, or `C = Σ f`; the state `scStW`; the verifier `scAccept` (the code's
  `zkp_core::sumcheck::verify` with its terminal check, read through `chalTr`); per-round error
  **`sumcheckErr |F| d p = d/|F|·(1 + p/2^128)²`**, a function of the parameters (D103);
  `sumcheckIOP_budget_total`: `n·sumcheckErr`.
* `FSComposeBlock.lean`'s `sumcheck_rbrWide_code` keeps its name and statement as a one-line corollary of the
  component.
* **Witness** (`GF4 = GaloisField 2 2`, `d = 1`, one variable, `f = 0`, claim `0`): the honest one-round transcript
  is accepted (`Sumcheck.nonVacuity`), and `sumcheck_fs_sound_fixture` applies `IOPComponent.fs_sound` to the
  component through `finCodec` on the code's chain (`bitChain` read with the `Dg` digests).
* **False-claim fixture** (coordinator, 2026-12-03: a true claim makes the bounded event empty): over
  `GF16 = GaloisField 2 4` (`p = 4`), `f = 0` with the claim `1 ≠ Σ f`; `gfSumcheckF_false`; a cheating message is
  accepted at a challenge digest deriving `0` (`gfSumcheckF_cheat`, so the event is possible);
  `sumcheck_fs_sound_false` applies `IOPComponent.fs_sound` with that cheating prover, and `sumcheck_false_bound_lt_one`
  evaluates the bound below `1` (`≤ 4/16`). The shared numbers: `fp2Field_surjective`, `frac_bias_le`,
  `nfrac_bias_le`, `collBound_Dg_le`, `fs_bound_lt_one`; `natCast_div_le_div`, `one_add_pow_le` and
  `fp2_bias_pow_le_two` move here unchanged from `FSComposeBlock.lean`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.IOPComponent
import ZK60Formal.FSSumcheck
import ZK60Formal.FSCodecBytes
import ZK60Formal.Lib.NonVacuity
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace ZK60.Sound

open scoped ENNReal
open Finset Prob Code

/-! ## One challenge per round, on digests -/

section Bridge

variable {X M Ch Mf D : Type} [Fintype D] [Nonempty D]

/-- **One challenge per round**, read from the round's first digest through `chal`. -/
def chalTr (chal : D → Ch) (d₀ : D) (τ : List (M × List D)) : List (M × Ch) :=
  τ.map (fun e => (e.1, chal (e.2.headD d₀)))

/-- **From one challenge per round to digests.** A protocol that is `RbrSound` with `e` escaping challenges per round,
each challenge read through `chal` (at most `K` digests per value) from a round of one squeeze, is `RbrWide` with
width `1` and error `e·K/|D|`. -/
theorem rbrWide_of_rbrSound [DecidableEq Ch] {n e : ℕ} {L : X → Prop} {accept : X → List (M × Ch) → Mf → Prop}
    {St : X → List (M × Ch) → Prop} (hR : RbrSound n L accept St e) (chal : D → Ch) (K : ℕ)
    (hK : ∀ c, (univ.filter (fun dg : D => chal dg = c)).card ≤ K) (d₀ : D) :
    RbrWide n (fun _ => 1) (fun x τ => St x (chalTr chal d₀ τ)) (((e * K : ℕ) : ℝ≥0∞) / Fintype.card D) where
  round x τ m hτ hns := by
    have hτ' : (chalTr chal d₀ τ).length < n := by rw [chalTr, List.length_map]; exact hτ
    have hE := (hR.round x (chalTr chal d₀ τ) m hτ' hns).comap chal hK
    show (PMF.uniformOfFintype (Fin 1 → D)).toOuterMeasure
      {b | St x (chalTr chal d₀ (τ ++ [(m, List.ofFn b)]))} ≤ _
    have hset : {b : Fin 1 → D | St x (chalTr chal d₀ (τ ++ [(m, List.ofFn b)]))}
        = {b | St x (chalTr chal d₀ τ ++ [(m, chal (Equiv.funUnique (Fin 1) D b))])} := by
      ext b
      simp [chalTr, List.ofFn_succ, Equiv.funUnique_apply, Fin.default_eq_zero]
    rw [hset, prob_equiv_comp (Equiv.funUnique (Fin 1) D) (fun dg => St x (chalTr chal d₀ τ ++ [(m, chal dg)]))]
    exact hE.prob_le

end Bridge

/-! ## The sumcheck, one `challenge_fp2` squeeze per round -/

section SumcheckCode

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} {X : Type}

/-- **The sumcheck's state on digest transcripts**, the challenges read by the code's `challenge_fp2`. -/
def scStW (p : ℕ) (ι : ZMod p × ZMod p ≃ F) {n : ℕ} (stmt : X → ((Fin n → F) → F) × F) (d₀ : Dg) (x : X)
    (τ : List ((Fin (d + 1) → F) × List Dg)) : Prop :=
  ¬ IndDegLE d (stmt x).1 ∨ scState (chalTr (fp2Field p (2 ^ 128) ι) d₀ τ) n (stmt x).1 (stmt x).2

/-- **The sumcheck on digests**, with the code's `challenge_fp2`: per-round error `d/|F|·(1 + p/2^128)²` (the proof of
`FSComposeBlock.lean`'s `sumcheck_rbrWide_code`, moved here unchanged; that name is now a corollary of
`ZK60.Lib.sumcheckIOP`). -/
theorem sumcheck_rbrWide_code_proof {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin n → F) → F) × F) (d₀ : Dg) :
    RbrWide n (fun _ => 1) (scStW (d := d) p ι stmt d₀)
      ((d : ℝ≥0∞) / Fintype.card F * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2) := by
  have : Nonempty F := ⟨0⟩
  have hF : Fintype.card F = p ^ 2 := by
    rw [← Fintype.card_congr ι, Fintype.card_prod, ZMod.card, sq]
  refine (rbrWide_of_rbrSound (sumcheck_rbr hd stmt) (fp2Field p (2 ^ 128) ι) ((2 ^ 128 / p + 1) ^ 2)
    (card_fp2Field_fiber_le (2 ^ 128) p ι) d₀).mono ?_
  rw [div_card_eq_mul_bias (Ch := F)]
  gcongr
  exact biasFactor_fp2_le (2 ^ 128) p hF

end SumcheckCode

/-! ## Numbers (moved unchanged from `FSComposeBlock.lean`, same names) -/

section Numbers

/-- Fractions of naturals compare by cross-multiplication. -/
theorem natCast_div_le_div {x y u v : ℕ} (hy : y ≠ 0) (hv : v ≠ 0) (h : x * v ≤ u * y) :
    (x : ℝ≥0∞) / y ≤ (u : ℝ≥0∞) / v := by
  have hy' : (y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hy
  have hv' : (v : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv
  rw [ENNReal.le_div_iff_mul_le (Or.inl hv') (Or.inl (ENNReal.natCast_ne_top v)), ← ENNReal.mul_div_right_comm,
    ENNReal.div_le_iff hy' (ENNReal.natCast_ne_top y)]
  exact_mod_cast h

/-- **A Bernoulli bound from above**: `(1 + x)^k ≤ 1 + 2kx` while `2kx ≤ 1`. -/
theorem one_add_pow_le (x : ℝ≥0∞) : ∀ k : ℕ, 2 * (k : ℝ≥0∞) * x ≤ 1 → (1 + x) ^ k ≤ 1 + 2 * (k : ℝ≥0∞) * x
  | 0, _ => by simp
  | k + 1, h => by
    have hk : 2 * (k : ℝ≥0∞) * x ≤ 1 :=
      le_trans (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast Nat.le_succ k :
        (k : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞))) le_rfl) h
    calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ _
      _ ≤ (1 + 2 * (k : ℝ≥0∞) * x) * (1 + x) := by gcongr; exact one_add_pow_le x k hk
      _ = 1 + 2 * (k : ℝ≥0∞) * x + x + (2 * (k : ℝ≥0∞) * x) * x := by ring
      _ ≤ 1 + 2 * (k : ℝ≥0∞) * x + x + 1 * x := by gcongr
      _ = 1 + 2 * ((k + 1 : ℕ) : ℝ≥0∞) * x := by push_cast; ring

/-- **The code's `challenge_fp2` bias, many times over**: `(1 + p/2^128)^k ≤ 2` for `p ≤ 2^64` and `k ≤ 2^62`. -/
theorem fp2_bias_pow_le_two {p k : ℕ} (hp : p ≤ 2 ^ 64) (hk : k ≤ 2 ^ 62) :
    (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k ≤ 2 := by
  have hx : 2 * (k : ℝ≥0∞) * ((p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ≤ 1 := by
    rw [← mul_div_assoc, show (2 : ℝ≥0∞) * k * p = ((2 * k * p : ℕ) : ℝ≥0∞) by push_cast; ring,
      ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _), one_mul]
    have : 2 * k * p ≤ 2 ^ 128 := by
      calc 2 * k * p ≤ 2 * 2 ^ 62 * 2 ^ 64 := by gcongr
        _ ≤ 2 ^ 128 := by norm_num
    exact_mod_cast this
  calc (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k
      ≤ 1 + 2 * (k : ℝ≥0∞) * ((p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) := one_add_pow_le _ k hx
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := one_add_one_eq_two

end Numbers

end ZK60.Sound

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **The plain sumcheck's per-round error** at field size `cardF`, degree `d` and `challenge_fp2` modulus `p`:
`d/|F|·(1 + p/2^128)²` (D103). -/
noncomputable def sumcheckErr (cardF d p : ℕ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) / cardF * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2

section SumcheckComponent

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} {X : Type}

/-- **The plain sumcheck as a component**: `n` rounds of one `challenge_fp2` squeeze; the claim, the state `scStW`
and the verifier `scAccept` read through `chalTr`; per-round error `sumcheckErr |F| d p`. -/
noncomputable def sumcheckIOP {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin n → F) → F) × F) (d₀ : Dg) : IOPComponent X (Fin (d + 1) → F) Dg where
  rounds := n
  width _ := 1
  width_pos _ := Nat.one_pos
  hasMsg _ := true
  lang x := ¬ IndDegLE d (stmt x).1 ∨ (stmt x).2 = cubeSum (stmt x).1
  state := scStW (d := d) p ι stmt d₀
  err _ := sumcheckErr (Fintype.card F) d p
  rbr := (sumcheck_rbrWide_code_proof hd ι stmt d₀).toT
  start x hx := (sumcheck_rbr hd stmt).start x hx
  accepts x τ := scAccept (chalTr (fp2Field p (2 ^ 128) ι) d₀ τ) n (stmt x).1 (stmt x).2
  final x τ hl ha := by
    by_contra hns
    exact (sumcheck_rbr hd stmt).final x (chalTr (fp2Field p (2 ^ 128) ι) d₀ τ) ()
      (by rw [chalTr, List.length_map]; exact hl) hns ha

/-- The component's budget: `n` rounds at `sumcheckErr`. -/
theorem sumcheckIOP_budget_total {n p : ℕ} [NeZero p] (hd : d < ringChar F) (ι : ZMod p × ZMod p ≃ F)
    (stmt : X → ((Fin n → F) → F) × F) (d₀ : Dg) :
    (sumcheckIOP hd ι stmt d₀).budget.total () = (n : ℝ≥0∞) * sumcheckErr (Fintype.card F) d p := by
  rw [IOPComponent.budget_total]
  show ∑ _i ∈ range n, sumcheckErr (Fintype.card F) d p = _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SumcheckComponent

/-! ## The witness: `GF(4)`, one variable, the zero polynomial -/

section Witness

/-- The field with four elements. -/
abbrev GF4 : Type := GaloisField 2 2

noncomputable instance : Fintype GF4 := Fintype.ofFinite _

noncomputable instance : DecidableEq GF4 := Classical.decEq _

theorem card_GF4 : Fintype.card GF4 = 2 ^ 2 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]

/-- `GF(4)` as two `ZMod 2` coordinates (any bijection; the witness reads no particular one). -/
noncomputable def gf4Equiv : ZMod 2 × ZMod 2 ≃ GF4 :=
  Fintype.equivOfCardEq (by rw [card_GF4, Fintype.card_prod, ZMod.card]; norm_num)

theorem gf4_char : 1 < ringChar GF4 := by
  rw [ringChar.eq GF4 2]
  norm_num

/-- The witness statement: one variable, `f = 0`, claim `0`. -/
noncomputable def zeroStmt : Unit → ((Fin 1 → GF4) → GF4) × GF4 := fun _ => (fun _ => 0, 0)

/-- **The witness sumcheck**: degree `1`, one round, over `GF(4)`. -/
noncomputable def gfSumcheck : IOPComponent Unit (Fin 2 → GF4) Dg :=
  sumcheckIOP (d := 1) gf4_char gf4Equiv zeroStmt (0, 0)

/-- The honest round message for `f = 0`: the zero polynomial's two values. -/
noncomputable def zeroMsg : Fin 2 → GF4 := fun _ => 0

theorem interpEval_zero (r : GF4) : interpEval (d := 1) zeroMsg r = 0 := by
  simp [interpEval, zeroMsg]

/-- The honest transcript at any challenge digest is accepted. -/
theorem gfSumcheck_accepts (dg : Dg) : gfSumcheck.accepts () [(zeroMsg, [dg])] := by
  show scAccept (chalTr (fp2Field 2 (2 ^ 128) gf4Equiv) (0, 0) [(zeroMsg, [dg])]) 1 (fun _ => 0) 0
  simp only [chalTr, List.map_cons, List.map_nil, scAccept]
  refine ⟨by simp [zeroMsg], ?_⟩
  rw [interpEval_zero]

theorem card_msg_le : Fintype.card (Fin 2 → GF4) ≤ 256 := by
  rw [Fintype.card_fun, card_GF4, Fintype.card_fin]
  norm_num

/-- The code's chain on `QB 64` read with the `Dg` digests (both have `2^256` elements). -/
noncomputable def bitChainDg : ChainEnc (ZK60.Exec.ItB 64) (ZK60.Exec.QB 64) Dg :=
  bitChain.mapD (Fintype.equivOfCardEq (by rw [card_Dig]; simp [Dg]))

/-- The zero-query prover of the fixture: the true statement `()` with the honest message. -/
noncomputable def gfProver : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF4) × Unit) := .ret ((), [zeroMsg], ())

/-- **`IOPComponent.fs_sound` applied to the sumcheck component** on the code's chain through `finCodec`. -/
theorem sumcheck_fs_sound_fixture :
    prH (fun H => ¬ gfSumcheck.lang (gfProver.run H).1
        ∧ (finCodec Unit (Fin 2 → GF4) (by simp) card_msg_le).acceptsW gfSumcheck.rounds gfSumcheck.width
          gfSumcheck.width_pos gfSumcheck.hasMsg zeroMsg (fun x τ (_ : Unit) => gfSumcheck.accepts x τ) bitChainDg H
          (gfProver.run H).1 (gfProver.run H).2.1 (gfProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF4) 1 2 + ∑ i ∈ range gfSumcheck.rounds, gfSumcheck.err i
        + collBound (0 + ℓW gfSumcheck.rounds gfSumcheck.width + 1) Dg
        + collBound (0 + ℓW gfSumcheck.rounds gfSumcheck.width + 1 + 1) Dg :=
  gfSumcheck.fs_sound _ (by decide) bitChainDg zeroMsg _ (fun _ _ => le_rfl) 0 gfProver trivial

end Witness

/-! ## False-claim fixtures: a sixteen-element field and the numbers -/

section FalseClaim

/-- The field with sixteen elements: the false-claim fixtures' errors evaluate below `1` there. -/
abbrev GF16 : Type := GaloisField 2 4

noncomputable instance : Fintype GF16 := Fintype.ofFinite _

noncomputable instance : DecidableEq GF16 := Classical.decEq _

theorem card_GF16 : Fintype.card GF16 = 16 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]
  norm_num

/-- `GF(16)` as two `ZMod 4` coordinates (any bijection), the code's `challenge_fp2` at `p = 4`. -/
noncomputable def gf16Equiv : ZMod 4 × ZMod 4 ≃ GF16 :=
  Fintype.equivOfCardEq (by simp [card_GF16, ZMod.card])

theorem gf16_char : 1 < ringChar GF16 := by
  rw [ringChar.eq GF16 2]
  norm_num

/-- **Every field element is a `challenge_fp2` of some digest**, once `p ≤ N`. -/
theorem fp2Field_surjective {F : Type} (p N : ℕ) [NeZero p] (hp : p ≤ N) (ι : ZMod p × ZMod p ≃ F) :
    Function.Surjective (fp2Field p N ι) := by
  intro c
  refine ⟨(⟨(ι.symm c).1.val, lt_of_lt_of_le (ZMod.val_lt _) hp⟩, ⟨(ι.symm c).2.val, lt_of_lt_of_le (ZMod.val_lt _) hp⟩),
    ?_⟩
  simp only [fp2Field, fp2Chal, ZMod.natCast_zmod_val, Prod.mk.eta, Equiv.apply_symm_apply]

/-- A round error over a small modulus, the bias at most `2`: `a/c·(1 + p/2^128)^k ≤ 2a/c`. -/
theorem frac_bias_le (a c : ℕ) {k p : ℕ} (hp : p ≤ 2 ^ 64) (hk : k ≤ 2 ^ 62) :
    (a : ℝ≥0∞) / c * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k ≤ ((2 * a : ℕ) : ℝ≥0∞) / c :=
  calc (a : ℝ≥0∞) / c * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k ≤ (a : ℝ≥0∞) / c * 2 :=
        mul_le_mul' le_rfl (fp2_bias_pow_le_two hp hk)
    _ = ((2 * a : ℕ) : ℝ≥0∞) / c := by rw [Nat.cast_mul, Nat.cast_two, mul_comm, mul_div_assoc]

/-- `n` rounds of such an error: `n·(a/c·(1 + p/2^128)^k) ≤ 2na/c`. -/
theorem nfrac_bias_le (n a c : ℕ) {k p : ℕ} (hp : p ≤ 2 ^ 64) (hk : k ≤ 2 ^ 62) :
    (n : ℝ≥0∞) * ((a : ℝ≥0∞) / c * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k)
      ≤ ((2 * (n * a) : ℕ) : ℝ≥0∞) / c :=
  calc (n : ℝ≥0∞) * ((a : ℝ≥0∞) / c * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ k)
        ≤ (n : ℝ≥0∞) * (((2 * a : ℕ) : ℝ≥0∞) / c) := mul_le_mul' le_rfl (frac_bias_le a c hp hk)
    _ = ((2 * (n * a) : ℕ) : ℝ≥0∞) / c := by
        rw [← mul_div_assoc, ← Nat.cast_mul, show n * (2 * a) = 2 * (n * a) by ring]

/-- A collision term on `2^256` digests for at most `2^64` items is at most `1/16`. -/
theorem collBound_Dg_le {T : ℕ} (hT : T ≤ 2 ^ 64) :
    collBound T Dg ≤ ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
  unfold collBound
  rw [show Fintype.card Dg = 2 ^ 128 * 2 ^ 128 by simp [Dg]]
  refine natCast_div_le_div (by positivity) (by norm_num) ?_
  have h1 : T * (T - 1) / 2 ≤ 2 ^ 64 * 2 ^ 64 :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul hT (by omega))
  calc T * (T - 1) / 2 * 16 ≤ 2 ^ 64 * 2 ^ 64 * 16 := Nat.mul_le_mul_right _ h1
    _ ≤ 1 * (2 ^ 128 * 2 ^ 128) := by norm_num

/-- **A zero-query Fiat–Shamir bound below `1`**: the rounds' errors at most `s/16` with `s + 2 < 16`, and the two
collision terms of at most `2^64` items. -/
theorem fs_bound_lt_one {ε S : ℝ≥0∞} {T : ℕ} (s : ℕ) (hS : S ≤ (s : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞)) (hs : s + 2 < 16)
    (hT : T + 1 ≤ 2 ^ 64) :
    ((0 : ℕ) : ℝ≥0∞) * ε + S + collBound T Dg + collBound (T + 1) Dg < 1 := by
  rw [Nat.cast_zero, zero_mul, zero_add]
  calc S + collBound T Dg + collBound (T + 1) Dg
      ≤ (s : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞)
        + ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) :=
        add_le_add (add_le_add hS (collBound_Dg_le (by omega))) (collBound_Dg_le hT)
    _ = ((s + 1 + 1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, Nat.cast_add, Nat.cast_add]
    _ < 1 := ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast (by omega : s + 1 + 1 < 16))

/-- The node `0` of the round interpolation: the message's first value. -/
theorem interpEval_zero_node {F : Type} [Field F] {d : ℕ} (hd : d < ringChar F) (s : Fin (d + 1) → F) :
    interpEval s 0 = s 0 := by
  have h := Lagrange.eval_interpolate_at_node (s := univ) (v := node d) s (node_injective hd).injOn (mem_univ 0)
  have h0 : node (F := F) d 0 = 0 := by simp [node]
  rw [h0] at h
  rw [interpEval_eq, roundPoly]
  exact h

/-- **The false-claim statement**: one variable, `f = 0` (degree `≤ 1`), the claimed sum `1 ≠ 0 = Σ f`. -/
noncomputable def falseStmt16 : Unit → ((Fin 1 → GF16) → GF16) × GF16 := fun _ => (fun _ => 0, 1)

/-- **The false-claim sumcheck**: degree `1`, one round, over `GF(16)`. -/
noncomputable def gfSumcheckF : IOPComponent Unit (Fin 2 → GF16) Dg :=
  sumcheckIOP (d := 1) gf16_char gf16Equiv falseStmt16 (0, 0)

/-- The claim is false: `f = 0` has degree `≤ 1` and sums to `0 ≠ 1`. -/
theorem gfSumcheckF_false : ¬ gfSumcheckF.lang () := by
  rintro (h | h)
  · exact h (fun _ _ => ⟨0, by simp, fun _ => by simp [falseStmt16]⟩)
  · simp [falseStmt16, cubeSum] at h

/-- The cheating round message: the values `0, 1`, which sum to the false claim `1`. -/
noncomputable def cheatMsg16 : Fin 2 → GF16 := ![0, 1]

/-- **The cheat is accepted** at a challenge digest deriving `0` (`s(0) = 0 = f(0)`): accepting the false claim is
possible, so the event the theorem bounds is not empty by construction. -/
theorem gfSumcheckF_cheat (d : Dg) (hd0 : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    gfSumcheckF.accepts () [(cheatMsg16, [d])] := by
  show cheatMsg16 0 + cheatMsg16 1 = 1 ∧ interpEval cheatMsg16 (fp2Field 4 (2 ^ 128) gf16Equiv d) = 0
  refine ⟨by simp [cheatMsg16], ?_⟩
  rw [hd0, interpEval_zero_node gf16_char]
  simp [cheatMsg16]

theorem exists_cheat_digest : ∃ d : Dg, fp2Field 4 (2 ^ 128) gf16Equiv d = 0 :=
  fp2Field_surjective 4 (2 ^ 128) (by norm_num) gf16Equiv 0

theorem card_msg16_le : Fintype.card (Fin 2 → GF16) ≤ 256 := by
  rw [Fintype.card_fun, card_GF16, Fintype.card_fin]
  norm_num

/-- The cheating prover: no query, the false statement `()` with the cheating message. -/
noncomputable def cheatProver16 : OC (ZK60.Exec.QB 64) Dg (Unit × List (Fin 2 → GF16) × Unit) :=
  .ret ((), [cheatMsg16], ())

/-- **`IOPComponent.fs_sound` applied to the false claim**, with the cheating prover. -/
theorem sumcheck_fs_sound_false :
    prH (fun H => ¬ gfSumcheckF.lang (cheatProver16.run H).1
        ∧ (finCodec Unit (Fin 2 → GF16) (by simp) card_msg16_le).acceptsW gfSumcheckF.rounds gfSumcheckF.width
          gfSumcheckF.width_pos gfSumcheckF.hasMsg cheatMsg16 (fun x τ (_ : Unit) => gfSumcheckF.accepts x τ)
          bitChainDg H (cheatProver16.run H).1 (cheatProver16.run H).2.1 (cheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfSumcheckF.rounds, gfSumcheckF.err i
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1) Dg
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1 + 1) Dg :=
  gfSumcheckF.fs_sound _ (by decide) bitChainDg cheatMsg16 _ (fun _ _ => le_rfl) 0 cheatProver16 trivial

/-- **The evaluated bound is below `1`** (at most `4/16`). -/
theorem sumcheck_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfSumcheckF.rounds, gfSumcheckF.err i
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1) Dg
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one 2 (by
    show ∑ _i ∈ range 1, sumcheckErr (Fintype.card GF16) 1 4 ≤ _
    rw [Finset.sum_range_one, sumcheckErr, card_GF16]
    exact frac_bias_le 1 16 (by norm_num) (by norm_num)) (by norm_num) (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Sumcheck

/-- **Premises and honest acceptance of the sumcheck component**: the fixture is the round's challenge digest; the
premise is the true claim (`0 = Σ 0`) with `f` of degree `≤ 1`; honest acceptance: the verifier `scAccept` accepts
the honest one-round transcript at that digest. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg
  premises _ := gfSumcheck.lang () ∧ IndDegLE 1 (zeroStmt ()).1
  honestAccepts dg := gfSumcheck.accepts () [(zeroMsg, [dg])]

/-- The fixture digest `(0, 0)`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 0), ⟨Or.inr (by simp [zeroStmt, cubeSum]), fun _ _ => ⟨0, by simp, fun _ => by simp [zeroStmt]⟩⟩, gfSumcheck_accepts (0, 0)⟩

end Sumcheck

end ZK60.Lib
