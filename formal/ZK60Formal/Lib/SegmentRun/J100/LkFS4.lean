/-
J100, piece 8: **LogUp's three rounds as width-2 rounds at K4 on the code's chain** (the round level of the
Fiat–Shamir twin of `RelW16Chain.fs_sq_knowledge` / `LookupW16FS.block_logup_fs_knowledgeR`), and the finding that
the chain composition needs a step rule with width-2 steps at those squeezes.

* `chal4Tr` (each round's two digests read as one K4 challenge, `Chal4.chal4`), **`rbrWide_chal4`**: a protocol with
  at most `e` escaping challenges per round is round-by-round sound on rounds of two squeezes with error
  `e/|E|·(1 + p/2^128)⁴` (`Chal4.chal4_prob_le`);
* `sq4R` (`n` rounds of two squeezes, no message), `sq4Sub` (a `RelW16Chain.SqX` over `Fp4.K4` as a code-chain
  sub-protocol, `ExecOpeningFS.toCSub`), **`sq4Sub_rbr`** (`rbrWide_toCode`);
* LogUp: `lkSq4` (the state `lkSt3` of the lists the log and header name, three rounds, escape count
  `|ι| + 2|π| + 2|κ|`), **`lkSq4_rbr`** (from `TowerK4.lkSt3_rbr_K4`, `N < p`), **`lkSq4Sub_rbr`**, `lkSq4Sub_eps`:
  its error IS `Budget100.lkErr4 (|ι| + 2|π| + 2|κ|)`.

**FINDING (the composition)**: the code-chain reader `cRdStep` starts a round of width `w` only at a squeeze whose
step width `W k` is `w`. Under `W1` (every squeeze its own step: `fs_sq_knowledge`'s rule, `stepsOne`) a width-2 round
never starts (`cRd_W1_refuses`); under a rule with `W k = 2` at those squeezes, two squeezes complete the round
(`cRd_W2_reads`). So the twin of `fs_sq_knowledge` must run on a step rule with two-wide steps at LogUp's (and the
tower's) K4 squeezes, as `M`'s wide runs do (`pr.W`, `WinCs` at any width rule): a choice of the executable's squeeze
encoding, recorded for the plan (item 5), not made here.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over `K4`, a one-round `SqX` whose state is "the challenge is `0`":
`sq4Sub_rbr` applies, the start is doomed, the all-zero squeezes are a member of the escape event
(`Chal4.chal4_zero`), and the error `1/p⁴·b⁴ < 1`; the reader fixtures `cRd_W1_refuses` and `cRd_W2_reads`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.TowerK4
import ZK60Formal.Lib.SegmentRun.J100.Budget100
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.LkFS4

open ZK60.Sound ZK60.Exec ZK60.B6b ZK60.Lib.SegmentRun.J100.Chal4 ZK60.Lib.SegmentRun.J100.Fp4
open ZK60.Lib.SegmentRun.J100.TowerK4 (lkSt3_rbr_K4)
open ZK60.Lib.SegmentRun.J100.Budget100 (lkErr4)
open ZK60.Exec.Block (lkSt3)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. One K4 challenge per round of two squeezes -/

section Gen

variable {E : Type} [Fintype E] [Nonempty E] {X M : Type}

/-- **Each round's two digests read as one K4 challenge.** -/
def chal4Tr (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) (τ : List (M × List Dg)) : List (M × E) :=
  τ.map (fun e => (e.1, chal4 p e4 (vecOf dg0 2 e.2)))

/-- **Escape counts per round give round-by-round soundness on rounds of two squeezes**, error `e/|E|·b⁴`. -/
theorem rbrWide_chal4 (p : ℕ) [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ E) {n e : ℕ}
    (St : X → List (M × E) → Prop)
    (hround : ∀ x τ m, τ.length < n → ¬ St x τ → EscapesWithin (fun c => St x (τ ++ [(m, c)])) e) :
    RbrWide n (fun _ => 2) (fun x τ => St x (chal4Tr p e4 τ)) ((e : ℝ≥0∞) / Fintype.card E * fp2Bias p ^ 4) where
  round x τ m hτ hns := by
    have hτ' : (chal4Tr p e4 τ).length < n := by rw [chal4Tr, List.length_map]; exact hτ
    have hE := hround x (chal4Tr p e4 τ) m hτ' hns
    show (PMF.uniformOfFintype (Fin 2 → Dg)).toOuterMeasure {b | St x (chal4Tr p e4 (τ ++ [(m, List.ofFn b)]))} ≤ _
    have hset : {b : Fin 2 → Dg | St x (chal4Tr p e4 (τ ++ [(m, List.ofFn b)]))}
        = {b | St x (chal4Tr p e4 τ ++ [(m, chal4 p e4 b)])} := by
      ext b
      simp only [chal4Tr, List.map_append, List.map_cons, List.map_nil, vecOf_ofFn, Set.mem_ofPred_eq]
    rw [hset]
    exact (chal4_prob_le p e4 (fun c => St x (chal4Tr p e4 τ ++ [(m, c)]))).trans (mul_le_mul' hE.prob_le le_rfl)

end Gen

/-! ## 2. Squeeze-run sub-protocols over `K4` on the code's chain -/

section Sq4

variable {L : ℕ}

/-- `n` rounds of two squeezes and no message. -/
def sq4R (n : ℕ) : Rounds := ⟨n, fun _ => 2, fun _ => false, fun _ => []⟩

/-- **A squeeze-run sub-protocol over `K4` on the code's chain** at the log `Lg`: rounds of two squeezes, each read as
one K4 challenge (`chal4Tr` of the digests' halves); never released. -/
noncomputable def sq4Sub (sx : SqX K4 L) (Lg : List (QB L × Dig)) : CSub Dig :=
  toCSub sx.a (sq4R sx.n) ((sx.e : ℝ≥0∞) / Fintype.card K4 * fp2Bias gP ^ 4)
    (fun hdr τ => sx.St Lg hdr (chal4Tr gP e4 τ)) id id (fun _ => False)

/-- **Round-by-round sound on the code's chain**, error `e/|K4|·b⁴`. -/
theorem sq4Sub_rbr (sx : SqX K4 L) (hR : sx.Rbr) (Lg : List (QB L × Dig)) :
    RbrWide (sq4Sub sx Lg).R.n (sq4Sub sx Lg).R.w (sq4Sub sx Lg).St (sq4Sub sx Lg).ε :=
  rbrWide_toCode sx.a (sq4R sx.n) _ _ id id (fun _ => False)
    (rbrWide_chal4 gP e4 (fun hdr τ => sx.St Lg hdr τ) (fun hdr τ m hτ hns => hR Lg hdr τ m hτ hns))

/-- `EscapesWithin` at a larger count. -/
theorem escapes_mono {C : Type} {S : C → Prop} {e e' : ℕ} (h : EscapesWithin S e) (he : e ≤ e') :
    EscapesWithin S e' := by
  obtain ⟨B, hB, hS⟩ := h
  exact ⟨B, hB.trans he, hS⟩

/-- **LogUp's three rounds over `K4`** at window `a`, its lists named by the log and the header. -/
def lkSq4 {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (a : ℕ)
    (Ad : List (QB L × Dig) → List (TItem × Dig) → ι ⊕ (π ⊕ π) → Tup K4)
    (Td : List (QB L × Dig) → List (TItem × Dig) → κ → Tup K4)
    (md : List (QB L × Dig) → List (TItem × Dig) → κ → K4) : SqX K4 L where
  a := a
  n := 3
  e := Fintype.card ι + 2 * Fintype.card π + 2 * Fintype.card κ
  St Lg hdr τ := lkSt3 (Ad Lg hdr) (Td Lg hdr) (md Lg hdr) τ

/-- **LogUp's rounds over `K4` escape on at most `N + 2M` challenges** (`N < p`). -/
theorem lkSq4_rbr {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (a : ℕ)
    (Ad : List (QB L × Dig) → List (TItem × Dig) → ι ⊕ (π ⊕ π) → Tup K4)
    (Td : List (QB L × Dig) → List (TItem × Dig) → κ → Tup K4)
    (md : List (QB L × Dig) → List (TItem × Dig) → κ → K4) (hN : Fintype.card ι + 2 * Fintype.card π < gP) :
    (lkSq4 a Ad Td md).Rbr := by
  classical
  intro Lg hdr τ m hτ hns
  refine escapes_mono (lkSt3_rbr_K4 (Ad Lg hdr) (Td Lg hdr) (md Lg hdr) hN τ m hτ hns) ?_
  have := Finset.card_image_le (s := Finset.univ) (f := Td Lg hdr)
  rw [Finset.card_univ] at this
  show Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image (Td Lg hdr)).card
    ≤ Fintype.card ι + 2 * Fintype.card π + 2 * Fintype.card κ
  omega

/-- **LogUp's rounds at K4 on the code's chain are round-by-round sound.** -/
theorem lkSq4Sub_rbr {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (a : ℕ)
    (Ad : List (QB L × Dig) → List (TItem × Dig) → ι ⊕ (π ⊕ π) → Tup K4)
    (Td : List (QB L × Dig) → List (TItem × Dig) → κ → Tup K4)
    (md : List (QB L × Dig) → List (TItem × Dig) → κ → K4) (hN : Fintype.card ι + 2 * Fintype.card π < gP)
    (Lg : List (QB L × Dig)) :
    RbrWide (sq4Sub (lkSq4 a Ad Td md) Lg).R.n (sq4Sub (lkSq4 a Ad Td md) Lg).R.w
      (sq4Sub (lkSq4 a Ad Td md) Lg).St (sq4Sub (lkSq4 a Ad Td md) Lg).ε :=
  sq4Sub_rbr _ (lkSq4_rbr a Ad Td md hN) Lg

/-- **Its error is `Budget100.lkErr4 (N + 2M)`**, `M = |κ|`. -/
theorem lkSq4Sub_eps {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ] (a : ℕ)
    (Ad : List (QB L × Dig) → List (TItem × Dig) → ι ⊕ (π ⊕ π) → Tup K4)
    (Td : List (QB L × Dig) → List (TItem × Dig) → κ → Tup K4)
    (md : List (QB L × Dig) → List (TItem × Dig) → κ → K4) (Lg : List (QB L × Dig)) :
    (sq4Sub (lkSq4 a Ad Td md) Lg).ε = lkErr4 (Fintype.card ι + 2 * Fintype.card π + 2 * Fintype.card κ) := rfl

end Sq4

/-! ## 3. The reader and the step rule (the finding) -/

section Reader

/-- **Under `W1` a round of two squeezes never starts**: the first squeeze is a one-wide step. -/
theorem cRd_W1_refuses (n : ℕ) (k : UInt64) (d : Dig) :
    cRdStep (sq4R (n + 1)) W1 (some ([], none, [])) (TItem.squeeze k, d) = none := by
  simp [cRdStep, sq4R, W1]

/-- **Under a rule with two-wide steps, two squeezes complete the round.** -/
theorem cRd_W2_reads (k1 k2 : UInt64) (d1 d2 : Dig) :
    cRdStep (sq4R 1) (fun _ => 2) (cRdStep (sq4R 1) (fun _ => 2) (some ([], none, [])) (TItem.squeeze k1, d1))
      (TItem.squeeze k2, d2) = some ([([], [d1, d2])], none, []) := by
  simp [cRdStep, sq4R]

end Reader

/-! ## 4. Fixtures -/

section Fixture

/-- The fixture: one round, one escaping challenge, the state "every challenge drawn is `0`, and one is drawn". -/
def zSq : SqX K4 0 where
  a := 0
  n := 1
  e := 1
  St _ _ τ := τ ≠ [] ∧ ∀ x ∈ τ, x.2 = 0

theorem zSq_rbr : zSq.Rbr := by
  intro Lg hdr τ m hτ _
  have hτ0 : τ = [] := List.length_eq_zero_iff.mp (by simp only [zSq] at hτ; omega)
  subst hτ0
  refine ⟨{0}, by show ({0} : Finset K4).card ≤ 1; simp, fun c hc => ?_⟩
  simp only [zSq, List.nil_append, List.mem_singleton, forall_eq] at hc
  simpa using hc.2

/-- **The start is doomed.** -/
theorem zSq_doomed : ¬ (sq4Sub zSq []).St [] [] := fun h => h.1 rfl

/-- **The bad event has a member**: the all-zero squeezes complete the round alive. -/
theorem zSq_member (m : List UInt8) :
    (sq4Sub zSq []).St [] [(m, [dig0, dig0])] := by
  refine ⟨by simp [chal4Tr], fun x hx => ?_⟩
  simp only [chal4Tr, List.map_cons, List.map_nil, List.mem_singleton] at hx
  subst hx
  have h : (vecOf dg0 2 ([dig0, dig0].map halves) : Fin 2 → Dg) = zeroSq := by
    funext j
    fin_cases j <;> rfl
  show chal4 gP e4 (vecOf dg0 2 ([dig0, dig0].map halves)) = 0
  rw [h]
  exact chal4_zero

/-- **The error at the fixture is below `1`.** -/
theorem zSq_err_lt : (sq4Sub zSq []).ε < 1 := by
  show ((1 : ℕ) : ℝ≥0∞) / Fintype.card K4 * fp2Bias gP ^ 4 < 1
  rw [card_K4]
  calc ((1 : ℕ) : ℝ≥0∞) / ((gP ^ 4 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ 4
      ≤ ((1 : ℕ) : ℝ≥0∞) / ((gP ^ 4 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) :=
        mul_le_mul' le_rfl fp2Bias_four_le
    _ = ((1 * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 4 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
        exact_mod_cast (show 1 * 3 < gP ^ 4 * 2 by norm_num)

/-- The component's non-vacuity (gate convention): over `K4`, the one-round fixture `zSq` is round-by-round sound on
the code's chain (`sq4Sub_rbr`), its start doomed, the all-zero squeezes a member of the escape event, the error
below `1`; under `W1` a two-squeeze round never starts, under two-wide steps it completes. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises _ := RbrWide (sq4Sub zSq []).R.n (sq4Sub zSq []).R.w (sq4Sub zSq []).St (sq4Sub zSq []).ε
    ∧ (sq4Sub zSq []).ε < 1
  honestAccepts m := ¬ (sq4Sub zSq []).St [] [] ∧ (sq4Sub zSq []).St [] [(m, [dig0, dig0])]
    ∧ cRdStep (sq4R 1) W1 (some ([], none, [])) (TItem.squeeze 0, dig0) = none
    ∧ cRdStep (sq4R 1) (fun _ => 2) (cRdStep (sq4R 1) (fun _ => 2) (some ([], none, [])) (TItem.squeeze 0, dig0))
      (TItem.squeeze 1, dig0) = some ([([], [dig0, dig0])], none, [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], ⟨sq4Sub_rbr zSq zSq_rbr [], zSq_err_lt⟩, zSq_doomed, zSq_member [], cRd_W1_refuses 0 0 dig0,
    cRd_W2_reads 0 1 dig0 dig0⟩

end Fixture

end ZK60.Lib.SegmentRun.J100.LkFS4
