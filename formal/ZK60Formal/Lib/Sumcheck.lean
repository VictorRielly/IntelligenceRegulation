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
