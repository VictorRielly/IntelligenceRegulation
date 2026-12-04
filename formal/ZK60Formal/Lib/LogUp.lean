/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the fifth foundation adapter: **LogUp as a component.**

`FSLogUp.lean` proves LogUp round-by-round sound on digests (`logup_rbrWide`): two rounds with no message, the fold
challenges `(β, γ)` (two `challenge_fp2` squeezes), then `α` (one), each round at most
`luEps = (N + 2M − 1)/|F|·(1 + p/2^128)^4` (`N` lookups, `M` distinct table tuples; the fold round's own term
`2M/|F|·(1 + p/2^128)^4` is below it once `N ≥ 1`). Here:

* **`logupErr |F| N M p = (N + 2M − 1)/|F|·(1 + p/2^128)^4`** (D103); `logupErr_eq`: `luEps` is `logupErr` at
  `N = |ι| + 2|π|` and `M = |T(κ)|`.
* **`logupIOP`**: the two rounds as a component, its messages read through any message type (`M`, so it composes on
  one transcript with components that send messages); the claim: no looked-up tuple lies outside the table (the
  negation of `luFalse`, which also asks `N < char F`); the state `luSt`; the verifier: some helpers pass every
  relation and the sum claim at the folded tuples and `α` (`luAccept`; the helpers are the final message); per-round
  error `logupErr`. `logupIOP_budget_total`: `2·logupErr`.
* **`logup_fs_sound`**: Fiat–Shamir on the code's chain through any codec for the verifier that reads the helpers as
  the final message (the replacement of `FSLogUp.lean`'s `fs_logup_chain_sound`, whose chain hypothesis is vacuous,
  D103): from `IOPComponent.fs_sound` and `acceptsW_mono`.
* **Witness** (`GF(4)`, one lookup of the zero tuple, the table `{0}` with multiplicity `1`): at the fold digests
  `(0, 0)` and an `α` digest deriving `1`, the helpers `1, 1` pass (`LogUp.nonVacuity`); `logup_fs_sound_fixture`
  applies `logup_fs_sound` through `finCodec` on the code's chain.
* **False-claim fixture** (`GF(16)`, `p = 4`): the lookup `(1, 0, 0, 0)` is not in the table `{0}`
  (`gfLogUpF_false`); with multiplicity `0`, an `α` digest deriving the table value `0` lets the helpers `1, 1` pass
  (`gfLogUpF_cheat`: the zero-multiplicity pole); `logup_fs_sound_false` applies `logup_fs_sound` with that cheating
  prover, and `logup_false_bound_lt_one` evaluates the bound below `1` (two rounds, errors `≤ 8/16`). Over `GF(4)` the
  two rounds' `2·(N + 2M − 1)/|F|` would already be `≥ 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.FSLogUp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **LogUp's per-round error** at field size `cardF`, `N` lookups, `M` distinct table tuples and `challenge_fp2`
modulus `p`: `(N + 2M − 1)/|F|·(1 + p/2^128)^4` (D103). -/
noncomputable def logupErr (cardF N M p : ℕ) : ℝ≥0∞ :=
  ((N + 2 * M - 1 : ℕ) : ℝ≥0∞) / cardF * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 4

/-- **The verifier on the code chain is monotone in the protocol's verifier.** -/
theorem acceptsW_mono {X M It Q D : Type} {K : ℕ} (cd : PCodec X M It K) {n : ℕ} {w : ℕ → ℕ} {hw : ∀ i, 0 < w i}
    {hasMsg : ℕ → Bool} {m₀ : M} {Mf : Type} {V V' : X → List (M × List D) → Mf → Prop}
    (hV : ∀ x τ mf, V x τ mf → V' x τ mf) {C : ChainEnc It Q D} {G : Q → D} {x : X} {ms : List M} {mf : Mf}
    (h : cd.acceptsW n w hw hasMsg m₀ V C G x ms mf) : cd.acceptsW n w hw hasMsg m₀ V' C G x ms mf := by
  obtain ⟨hl, ptr, hd, ha⟩ := h
  exact ⟨hl, ptr, hd, hV _ _ _ ha⟩

section Component

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]
variable {X M : Type}

omit [Field F] in
/-- `luEps` is `logupErr` at `N = |ι| + 2|π|` lookups and `M = |T(κ)|` table tuples. -/
theorem logupErr_eq (p : ℕ) (T : κ → Tup F) :
    luEps (ι := ι) (π := π) p T
      = logupErr (Fintype.card F) (Fintype.card ι + 2 * Fintype.card π) (univ.image T).card p := rfl

/-- The transcript with its messages forgotten (LogUp's rounds carry none). -/
def luForget (τ : List (M × List Dg)) : List (Unit × List Dg) := τ.map (fun e => ((fun _ : M => ()) e.1, e.2))

/-- **LogUp as a component**: `(β, γ)`, then `α`; the claim: no looked-up tuple outside the table; the state `luSt`;
the verifier: some helpers pass (`luAccept`); per-round error `logupErr`. -/
noncomputable def logupIOP (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (T : κ → Tup F)
    (lu : X → (ι ⊕ (π ⊕ π) → Tup F) × (κ → F)) : IOPComponent X M Dg where
  rounds := 2
  width := luW
  width_pos := luW_pos
  hasMsg := luMsg
  lang x := ¬ luFalse (lu x).1 T
  state x τ := luSt (fp2Field p (2 ^ 128) eF) T lu (id x) (luForget τ)
  err _ := logupErr (Fintype.card F) (Fintype.card ι + 2 * Fintype.card π) (univ.image T).card p
  rbr := ((logup_rbrWide p eF T lu).comap id (fun _ : M => ())).toT
  start _ hx := hx
  accepts x τ := ∃ H : Helpers ι π κ F, luAccept (fp2Field p (2 ^ 128) eF) T lu x (luForget τ) H
  final x τ hl ha := by
    obtain ⟨H, hH⟩ := ha
    by_contra hns
    exact logup_final (fp2Field p (2 ^ 128) eF) T lu x (luForget τ) H (by rw [luForget, List.length_map]; exact hl)
      hns hH

/-- LogUp's budget: two rounds at `logupErr`. -/
theorem logupIOP_budget_total (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (T : κ → Tup F)
    (lu : X → (ι ⊕ (π ⊕ π) → Tup F) × (κ → F)) :
    (logupIOP (M := M) p eF T lu).budget.total ()
      = 2 * logupErr (Fintype.card F) (Fintype.card ι + 2 * Fintype.card π) (univ.image T).card p := by
  rw [IOPComponent.budget_total]
  show ∑ _i ∈ range 2, logupErr (Fintype.card F) (Fintype.card ι + 2 * Fintype.card π) (univ.image T).card p = _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

variable {It Q : Type} [Fintype Q] [DecidableEq Q] {K : ℕ}

/-- **LogUp under Fiat–Shamir on any code chain, the helpers as the final message.** A prover making at most `q` hash
queries outputs a statement with some looked-up tuple outside the table (`N < char F`) and helpers that the chain
verifier accepts with probability at most `q·logupErr + 2·logupErr + coll`. -/
theorem logup_fs_sound (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (T : κ → Tup F)
    (lu : X → (ι ⊕ (π ⊕ π) → Tup F) × (κ → F)) (cd : PCodec X M It K)
    (hK : ctr luW 2 ≤ K) (C : ChainEnc It Q Dg) (m₀ : M) (q : ℕ)
    (A : OC Q Dg (X × List M × Helpers ι π κ F)) (hA : A.Bounded q) :
    prH (fun H => luFalse (lu (A.run H).1).1 T
        ∧ cd.acceptsW 2 luW luW_pos luMsg m₀
          (fun x τ Hl => luAccept (fp2Field p (2 ^ 128) eF) T lu x (luForget τ) Hl) C H
          (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * logupErr (Fintype.card F) (Fintype.card ι + 2 * Fintype.card π) (univ.image T).card p
        + ∑ i ∈ range (logupIOP (M := M) p eF T lu).rounds, (logupIOP (M := M) p eF T lu).err i
        + collBound (q + ℓW 2 luW + 1) Dg + collBound (q + ℓW 2 luW + 1 + 1) Dg := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    ((logupIOP (M := M) p eF T lu).fs_sound cd hK C m₀ _ (fun _ _ => le_rfl) q A hA)
  rintro G ⟨h1, h2⟩
  exact ⟨not_not.mpr h1, acceptsW_mono cd (fun x τ Hl hl => ⟨Hl, hl⟩) h2⟩

end Component

/-! ## The witness: `GF(4)`, one lookup of the zero tuple in the table `{0}` -/

section Witness

/-- The zero tuple. -/
noncomputable def tup0 : Tup GF4 := ⟨0, 0, 0, 0⟩

/-- The witness table: the zero tuple. -/
noncomputable def gfTable : Unit → Tup GF4 := fun _ => tup0

/-- The witness statement: one single lookup of the zero tuple, multiplicity `1`. -/
noncomputable def gfLookups : Unit → (Unit ⊕ (Empty ⊕ Empty) → Tup GF4) × (Unit → GF4) := fun _ => (fun _ => tup0, fun _ => 1)

/-- **The witness LogUp component**. -/
noncomputable def gfLogUp : IOPComponent Unit Unit Dg := logupIOP 2 gf4Equiv gfTable gfLookups

/-- The honest helpers at `α = 1`: `1/(1 − 0)` for the lookup and the table entry. -/
noncomputable def gfHelpers : Helpers Unit Empty Unit GF4 := ⟨fun _ => 1, fun k => k.elim, fun _ => 1⟩

/-- An `α` digest deriving `1`. -/
theorem exists_alpha_one : ∃ d : Dg, fp2Field 2 (2 ^ 128) gf4Equiv d = 1 :=
  fp2Field_surjective 2 (2 ^ 128) (by norm_num) gf4Equiv 1

/-- The honest helpers pass at any fold digests and an `α` digest deriving `1`. -/
theorem gfLogUp_accepts (d0 d1 d2 : Dg) (h2 : fp2Field 2 (2 ^ 128) gf4Equiv d2 = 1) :
    gfLogUp.accepts () [((), [d0, d1]), ((), [d2])] := by
  refine ⟨gfHelpers, ?_⟩
  show HelperRel (fun l => ZK60.Sound.fold (fp2Field 2 (2 ^ 128) gf4Equiv d0) (fp2Field 2 (2 ^ 128) gf4Equiv d1) ((gfLookups ()).1 l))
    (fun j => ZK60.Sound.fold (fp2Field 2 (2 ^ 128) gf4Equiv d0) (fp2Field 2 (2 ^ 128) gf4Equiv d1) (gfTable j)) (gfLookups ()).2
    (fp2Field 2 (2 ^ 128) gf4Equiv d2) gfHelpers
  rw [h2]
  refine ⟨fun _ => ?_, fun k => k.elim, fun _ => ?_, ?_⟩
  · simp [gfHelpers, gfLookups, ZK60.Sound.fold, tup0]
  · simp [gfHelpers, gfLookups, gfTable, ZK60.Sound.fold, tup0]
  · simp [gfHelpers]

/-- The claim holds: the lookup is the table tuple. -/
theorem gfLogUp_lang : gfLogUp.lang () := by
  rintro ⟨⟨l, hl⟩, -⟩
  exact hl () rfl

theorem card_unit_le : Fintype.card Unit ≤ 256 := by simp

/-- The zero-query prover of the fixture: the true statement `()`, two (unread) messages, the honest helpers. -/
noncomputable def luProver : OC (ZK60.Exec.QB 64) Dg (Unit × List Unit × Helpers Unit Empty Unit GF4) := .ret ((), [(), ()], gfHelpers)

/-- **`logup_fs_sound` applied on the fixture** (`finCodec` on the code's chain, the zero-query prover). -/
theorem logup_fs_sound_fixture :
    prH (fun H => luFalse (gfLookups (luProver.run H).1).1 gfTable
        ∧ (finCodec Unit Unit card_unit_le card_unit_le).acceptsW 2 luW luW_pos luMsg ()
          (fun x τ Hl => luAccept (fp2Field 2 (2 ^ 128) gf4Equiv) gfTable gfLookups x (luForget τ) Hl) bitChainDg H
          (luProver.run H).1 (luProver.run H).2.1 (luProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * logupErr (Fintype.card GF4) (Fintype.card Unit + 2 * Fintype.card Empty)
          (univ.image gfTable).card 2
        + ∑ i ∈ range gfLogUp.rounds, gfLogUp.err i
        + collBound (0 + ℓW 2 luW + 1) Dg + collBound (0 + ℓW 2 luW + 1 + 1) Dg :=
  logup_fs_sound 2 gf4Equiv gfTable gfLookups _ (by decide) bitChainDg () 0 luProver trivial

end Witness

/-! ## False-claim fixture over `GF(16)` -/

section FalseClaim

/-- The tuple `(1, 0, 0, 0)` and the zero tuple over `GF(16)`. -/
noncomputable def tup1F : Tup GF16 := ⟨1, 0, 0, 0⟩

noncomputable def tup0F : Tup GF16 := ⟨0, 0, 0, 0⟩

/-- The false-claim table: the zero tuple. -/
noncomputable def gfTableF : Unit → Tup GF16 := fun _ => tup0F

/-- The false-claim statement: one lookup of `(1, 0, 0, 0)`, multiplicity `0`. -/
noncomputable def gfLookupsF : Unit → (Unit ⊕ (Empty ⊕ Empty) → Tup GF16) × (Unit → GF16) :=
  fun _ => (fun _ => tup1F, fun _ => 0)

/-- **The false-claim LogUp component** over `GF(16)`. -/
noncomputable def gfLogUpF : IOPComponent Unit Unit Dg := logupIOP 4 gf16Equiv gfTableF gfLookupsF

/-- The claim is false: `(1, 0, 0, 0)` is not the table tuple, and one lookup is below the characteristic `2`. -/
theorem gfLogUpF_false : ¬ gfLogUpF.lang () := by
  intro h
  apply h
  refine ⟨⟨Sum.inl (), fun _ he => ?_⟩, ?_⟩
  · have := congrArg Tup.x he
    simp [gfTableF, gfLookupsF, tup0F, tup1F] at this
  · rw [ringChar.eq GF16 2]
    simp

/-- The cheating helpers at `α = 0`: `1·(0 − 1) = 1` in characteristic `2`, `1·(0 − 0) = 0`, and `1 − 1 = 0`. -/
noncomputable def gfHelpersF : Helpers Unit Empty Unit GF16 := ⟨fun _ => 1, fun k => k.elim, fun _ => 1⟩

theorem neg_one_gf16 : (-1 : GF16) = 1 := CharTwo.neg_eq 1

/-- **The cheat is accepted** at any fold digests and an `α` digest deriving the table value `0`. -/
theorem gfLogUpF_cheat (d0 d1 d2 : Dg) (h2 : fp2Field 4 (2 ^ 128) gf16Equiv d2 = 0) :
    gfLogUpF.accepts () [((), [d0, d1]), ((), [d2])] := by
  refine ⟨gfHelpersF, ?_⟩
  show HelperRel
    (fun l => ZK60.Sound.fold (fp2Field 4 (2 ^ 128) gf16Equiv d0) (fp2Field 4 (2 ^ 128) gf16Equiv d1)
      ((gfLookupsF ()).1 l))
    (fun j => ZK60.Sound.fold (fp2Field 4 (2 ^ 128) gf16Equiv d0) (fp2Field 4 (2 ^ 128) gf16Equiv d1) (gfTableF j))
    (gfLookupsF ()).2 (fp2Field 4 (2 ^ 128) gf16Equiv d2) gfHelpersF
  rw [h2]
  refine ⟨fun _ => ?_, fun k => k.elim, fun _ => ?_, ?_⟩
  · simp [gfHelpersF, gfLookupsF, ZK60.Sound.fold, tup1F, neg_one_gf16]
  · simp [gfHelpersF, gfLookupsF, gfTableF, ZK60.Sound.fold, tup0F]
  · simp [gfHelpersF]

/-- The cheating prover: the false statement `()`, two (unread) messages, the cheating helpers. -/
noncomputable def luCheatProver : OC (ZK60.Exec.QB 64) Dg (Unit × List Unit × Helpers Unit Empty Unit GF16) :=
  .ret ((), [(), ()], gfHelpersF)

/-- **`logup_fs_sound` applied to the false claim**, with the cheating prover. -/
theorem logup_fs_sound_false :
    prH (fun H => luFalse (gfLookupsF (luCheatProver.run H).1).1 gfTableF
        ∧ (finCodec Unit Unit card_unit_le card_unit_le).acceptsW 2 luW luW_pos luMsg ()
          (fun x τ Hl => luAccept (fp2Field 4 (2 ^ 128) gf16Equiv) gfTableF gfLookupsF x (luForget τ) Hl) bitChainDg H
          (luCheatProver.run H).1 (luCheatProver.run H).2.1 (luCheatProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * logupErr (Fintype.card GF16) (Fintype.card Unit + 2 * Fintype.card Empty)
          (univ.image gfTableF).card 4
        + ∑ i ∈ range gfLogUpF.rounds, gfLogUpF.err i
        + collBound (0 + ℓW 2 luW + 1) Dg + collBound (0 + ℓW 2 luW + 1 + 1) Dg :=
  logup_fs_sound 4 gf16Equiv gfTableF gfLookupsF _ (by decide) bitChainDg () 0 luCheatProver trivial

/-- `N + 2M − 1 = 2` for one lookup and one table tuple. -/
theorem gfLogUpF_count :
    Fintype.card Unit + 2 * Fintype.card Empty + 2 * (univ.image gfTableF).card - 1 = 2 := by
  simp [gfTableF]

/-- **The evaluated bound is below `1`**: two rounds at `2/16·(1 + 4/2^128)^4 ≤ 4/16` each. -/
theorem logup_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * logupErr (Fintype.card GF16) (Fintype.card Unit + 2 * Fintype.card Empty)
          (univ.image gfTableF).card 4
        + ∑ i ∈ range gfLogUpF.rounds, gfLogUpF.err i
        + collBound (0 + ℓW 2 luW + 1) Dg + collBound (0 + ℓW 2 luW + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (2 * 2 + 2 * 2) (by
    show ∑ _i ∈ range 2, logupErr (Fintype.card GF16) (Fintype.card Unit + 2 * Fintype.card Empty)
      (univ.image gfTableF).card 4 ≤ _
    rw [Finset.sum_range_succ, Finset.sum_range_one, logupErr, gfLogUpF_count]
    calc _ ≤ ((2 * 2 : ℕ) : ℝ≥0∞) / ((Fintype.card GF16 : ℕ) : ℝ≥0∞)
          + ((2 * 2 : ℕ) : ℝ≥0∞) / ((Fintype.card GF16 : ℕ) : ℝ≥0∞) :=
          add_le_add (frac_bias_le 2 _ (by norm_num) (by norm_num)) (frac_bias_le 2 _ (by norm_num) (by norm_num))
      _ = ((2 * 2 + 2 * 2 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
          rw [card_GF16, ENNReal.div_add_div_same, Nat.cast_add]) (by norm_num) (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace LogUp

/-- **Premises and honest acceptance of the LogUp component**: the fixture is the three challenge digests; the
premises: the claim holds (the lookup is in the table) and the `α` digest derives `1`; honest acceptance: the
verifier accepts the transcript at those digests (some helpers, here `1, 1`, pass). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg × Dg × Dg
  premises dd := gfLogUp.lang () ∧ fp2Field 2 (2 ^ 128) gf4Equiv dd.2.2 = 1
  honestAccepts dd := gfLogUp.accepts () [((), [dd.1, dd.2.1]), ((), [dd.2.2])]

/-- The fold digests `(0, 0)` and an `α` digest deriving `1`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨d2, h2⟩ := exists_alpha_one
  exact ⟨((0, 0), (0, 0), d2), ⟨gfLogUp_lang, h2⟩, gfLogUp_accepts (0, 0) (0, 0) d2 h2⟩

end LogUp

end ZK60.Lib
