/-
D102 step 7, lane J7 later rungs (bridge B7 of the J7 tower record; D63, profile J `w16b6j-dev-v1`), piece L1:
**BASE's window core**, round by round on digest transcripts, and the split that places its two rounds on the code's
chain.

BASE (`verifyBase`, `B6bTowerExec.lean`; `tower.rs:404-447`) absorbs its geometry, its data root, its independent mask
root and the targets `[T, Mt]`, draws `λ` (one `challenge_fp2`), absorbs the masked MESSAGE and the masked PADS, then
draws the positions (`challenge_indices`). The J2 model has the two rounds as separate lemmas (`BaseRung.lambda_round`,
`BaseRung.col_round`, `B6bTowerSound.lean`) and no `RbrWide`; `verifyBase_ok_iff_J2` (`B6bTowerExecSpec.lean`) reads
the program's acceptance as `col_round`'s event.

**What is proved.**
* `LBaseRd` (how BASE's digest transcript is read: widths, the default digest, the message decoders `gMt` (round 0:
  the mask target) and `gR` (round 1: the responses), the challenge derivations), `LBaseData` (data row, mask row,
  target), **`lbaseSt`** (BASE's state: before, `Good`; after `λ`, `AliveL`; after the positions, the acceptance event
  of `col_round`), `lbaseErr`;
* **`lbase_rbrWide`**: `RbrWide 2` with error `max (A/|E|·βL) (((N − (e + 1))/N)^t·βJ)`, for any derivations with bias
  factors (premises `hL`, `hJ`); **`lbase_rbrWide_code`** (the code's derivations: `λ` one `challenge_fp2`, the
  positions `challenge_indices`; biases `(1 + p/2^128)²` and `1`); `lbaseCSub`, **`lbaseCSub_rbr`** (on the code's
  chain, `rbrWide_toCode`).
* **The split with a header-read message** (`tailStE`, `tailSubE`). BASE's positions round has TWO absorbs before
  its squeezes, and unlike the first rung's interstitial absorbs the first one (the masked message) is prover data the
  round's state needs. `First3.tailSub` hands the tail's message to the protocol unchanged; `tailSubE` hands
  `ext hdr msg` instead (`hdr` the tail's header, which holds the masked-message absorb), so the round's message is the
  masked message and pads together. **`tailSubE_rbr`** (same error), **`tailE_hand`** (the tail's start claim makes the
  head alive: the hand-off), **`splitE_alive`** (on `hd ++ es ++ ins ++ bat` the tail is alive when the protocol's
  state of the head's reading and the extended tail rounds is). BASE's two windows: `headSub (lbaseCSub ..) 1` (window
  at the targets absorb) and `tailSubE .. 1 aP .. ext` (window at the pads absorb).

Fixtures (`nonVacuity`): over the field of four elements at the one-point code `enc = id` (`h = 0`), every premise of
`lbase_rbrWide_code` holds (`lbase_fix_rbr`), the honest run (zero rows, zero claim, zero responses) is alive after
both rounds at every digest, the start state with target `1` is doomed (`lbase_fix_doomed`: the bad event has a
member), and the evaluated error is below `1` (`lbase_fix_err_lt`: `≤ 3/8`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.First3

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open Code Prob
open scoped ENNReal

/-! ## 1. BASE's rounds on digest transcripts -/

section BaseCore

/-- **How BASE's digest transcript is read**: `t` positions; the round widths (`wL` for `λ`, `wJ` for the positions);
a default digest; the message decoders (`gMt`: round 0's message, the mask target; `gR`: round 1's message, the
responses); the challenge derivations. -/
structure LBaseRd (E ι μ M D : Type) where
  t : ℕ
  wL : ℕ
  wJ : ℕ
  d₀ : D
  gMt : M → E
  gR : M → μ → E
  chL : (Fin wL → D) → E
  chJ : (Fin wJ → D) → Fin t → ι

/-- **BASE's data**: the committed data row `d₀` and mask row `m` (the extracted words), the incoming target `T`. -/
structure LBaseData (E ι : Type) where
  d₀ : ι → E
  m : ι → E
  T : E

namespace LBaseRd

variable {E ι μ M D : Type} [Field E] (Rd : LBaseRd E ι μ M D)

/-- The round widths: `λ`, then the positions. -/
def wB : ℕ → ℕ := fun i => if i = 0 then Rd.wL else Rd.wJ

/-- `λ`, from round 0's digests. -/
def lamB : List (M × List D) → E
  | [] => 0
  | e :: _ => Rd.chL (vecOf Rd.d₀ Rd.wL e.2)

/-- The mask target, round 0's message. -/
def mtB : List (M × List D) → E
  | [] => 0
  | e :: _ => Rd.gMt e.1

/-- The responses, round 1's message. -/
def respB (τ : List (M × List D)) : μ → E := ((τ[1]?).map (fun e => Rd.gR e.1)).getD 0

/-- The positions, from round 1's digests. -/
def posB (τ : List (M × List D)) : Fin Rd.t → ι :=
  Rd.chJ (vecOf Rd.d₀ Rd.wJ (((τ[1]?).map Prod.snd).getD []))

theorem wB_zero : Rd.wB 0 = Rd.wL := rfl

theorem wB_one : Rd.wB 1 = Rd.wJ := rfl

theorem lamB_one (m : M) (b : Fin Rd.wL → D) :
    Rd.lamB [(m, List.ofFn b)] = Rd.chL b := by
  simp [lamB, vecOf_ofFn]

theorem lamB_two (e₀ e₁ : M × List D) : Rd.lamB [e₀, e₁] = Rd.lamB [e₀] := rfl

theorem mtB_two (e₀ e₁ : M × List D) : Rd.mtB [e₀, e₁] = Rd.mtB [e₀] := rfl

theorem respB_two (e₀ : M × List D) (m : M) (ds : List D) : Rd.respB [e₀, (m, ds)] = Rd.gR m := rfl

theorem posB_two (e₀ : M × List D) (m : M) (b : Fin Rd.wJ → D) : Rd.posB [e₀, (m, List.ofFn b)] = Rd.chJ b := by
  simp [posB, vecOf_ofFn]

end LBaseRd

variable {E ι μ M D Sx : Type} [Field E] [Fintype ι]

/-- **BASE's state on digest transcripts** (`B6bTowerSound.lean`'s round predicates): before, the statement is true
(`Good`); after `λ`, `AliveL` at the mask target the round's message names; after the positions, the acceptance event
of `col_round`: the claim check `claim r = Mt + λ·T` and every column check `λ·d₀(J q) + m(J q) = enc r (J q)`. -/
def lbaseSt (Rd : LBaseRd E ι μ M D) (H : Sx → BaseRung E ι μ) (dat : Sx → LBaseData E ι) (x : Sx)
    (τ : List (M × List D)) : Prop :=
  if τ.length = 0 then (H x).Good (dat x).d₀ (dat x).T
  else if τ.length = 1 then (H x).AliveL (dat x).m (dat x).d₀ (Rd.mtB τ) (dat x).T (Rd.lamB τ)
  else (H x).claim (Rd.respB τ) = Rd.mtB τ + Rd.lamB τ * (dat x).T
    ∧ ∀ q, Rd.lamB τ * (dat x).d₀ (Rd.posB τ q) + (dat x).m (Rd.posB τ q) = (H x).enc (Rd.respB τ) (Rd.posB τ q)

variable (Rd : LBaseRd E ι μ M D) (H : Sx → BaseRung E ι μ) (dat : Sx → LBaseData E ι) (x : Sx)

theorem lbaseSt_nil : lbaseSt Rd H dat x [] ↔ (H x).Good (dat x).d₀ (dat x).T := by
  unfold lbaseSt
  rw [if_pos List.length_nil]

theorem lbaseSt_one (e₀ : M × List D) :
    lbaseSt Rd H dat x [e₀] ↔ (H x).AliveL (dat x).m (dat x).d₀ (Rd.mtB [e₀]) (dat x).T (Rd.lamB [e₀]) := by
  unfold lbaseSt
  rw [if_neg (by simp), if_pos (by simp)]

theorem lbaseSt_two (e₀ e₁ : M × List D) :
    lbaseSt Rd H dat x [e₀, e₁] ↔ (H x).claim (Rd.respB [e₀, e₁]) = Rd.mtB [e₀] + Rd.lamB [e₀] * (dat x).T
      ∧ ∀ q, Rd.lamB [e₀] * (dat x).d₀ (Rd.posB [e₀, e₁] q) + (dat x).m (Rd.posB [e₀, e₁] q)
        = (H x).enc (Rd.respB [e₀, e₁]) (Rd.posB [e₀, e₁] q) := by
  unfold lbaseSt
  rw [if_neg (by simp), if_neg (by simp)]
  rfl

/-- **BASE's per-round error**: the maximum of `λ`'s `A/|E|` and the positions' `((N − (e + 1))/N)^t`, each times its
derivation's bias factor. -/
noncomputable def lbaseErr (E ι : Type) [Fintype E] [Fintype ι] (A e t : ℕ) (βL βJ : ℝ≥0∞) : ℝ≥0∞ :=
  max ((A : ℝ≥0∞) / Fintype.card E * βL)
    ((((Fintype.card ι - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t * βJ)

/-- **BASE is round-by-round sound** (2 rounds, vector challenges), for any derivations with bias factors `βL`, `βJ`,
with error `lbaseErr`: `lambda_round` and `col_round` of `B6bTowerSound.lean`, one per round. Premises on the code
(per statement): the correlated-agreement count `A ≥ 1`, injectivity, distance `d > 2e`. -/
theorem lbase_rbrWide [Fintype E] [DecidableEq E] [DecidableEq ι] [Nonempty ι] [Fintype D] [Nonempty D]
    {A d e : ℕ} (hA : 1 ≤ A) (hca : ∀ x, CAOn Unit (H x).code (H x).e A)
    (hinj : ∀ x, Function.Injective (H x).enc) (hd : ∀ x, MinDist (H x).code d) (h2 : ∀ x, 2 * (H x).e < d)
    (he : ∀ x, (H x).e = e) (βL βJ : ℝ≥0∞)
    (hL : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wL → D)).toOuterMeasure {b | Ev (Rd.chL b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βL)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ) :
    RbrWide 2 Rd.wB (lbaseSt Rd H dat) (lbaseErr E ι A e Rd.t βL βJ) where
  round x τ msg hτ hns := by
    rcases (by omega : τ.length = 0 ∨ τ.length = 1) with h0 | h1
    · -- round `λ`
      obtain rfl : τ = [] := List.length_eq_zero_iff.mp h0
      have hng : ¬ (H x).Good (dat x).d₀ (dat x).T := fun h => hns ((lbaseSt_nil Rd H dat x).mpr h)
      refine (le_of_eq (prob_ofFn_congr (D := D) Rd.wB_zero
        (fun ds => lbaseSt Rd H dat x ([] ++ [(msg, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hL fun lam => (H x).AliveL (dat x).m (dat x).d₀ (Rd.gMt msg) (dat x).T lam).trans ?_)
      · have hb' : lbaseSt Rd H dat x [(msg, List.ofFn b)] := hb
        rw [lbaseSt_one, Rd.lamB_one msg b] at hb'
        exact hb'
      · exact le_trans (mul_le_mul' ((H x).lambda_round hA (hca x) hng _ _) le_rfl) (le_max_left _ _)
    · -- the positions
      obtain ⟨e₀, rfl⟩ := List.length_eq_one_iff.mp h1
      have hdead : ¬ (H x).AliveL (dat x).m (dat x).d₀ (Rd.mtB [e₀]) (dat x).T (Rd.lamB [e₀]) :=
        fun h => hns ((lbaseSt_one Rd H dat x e₀).mpr h)
      refine (le_of_eq (prob_ofFn_congr (D := D) Rd.wB_one
        (fun ds => lbaseSt Rd H dat x ([e₀] ++ [(msg, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hJ fun J => (H x).claim (Rd.gR msg) = Rd.mtB [e₀] + Rd.lamB [e₀] * (dat x).T
          ∧ ∀ q, Rd.lamB [e₀] * (dat x).d₀ (J q) + (dat x).m (J q) = (H x).enc (Rd.gR msg) (J q)).trans ?_)
      · have hb' : lbaseSt Rd H dat x [e₀, (msg, List.ofFn b)] := hb
        rw [lbaseSt_two, Rd.respB_two, Rd.posB_two] at hb'
        exact hb'
      · have hc := (H x).col_round (hinj x) (hd x) (h2 x) hdead (Rd.gR msg) Rd.t
        rw [he x] at hc
        exact le_trans (mul_le_mul' hc le_rfl) (le_max_right _ _)

end BaseCore

/-! ## 2. The code's derivations, and BASE on the code's chain -/

section BaseCode

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {μ M Sx : Type}

/-- **The code's reading of BASE's transcript**: `λ` one `challenge_fp2` (`chalTheta`), the positions
`challenge_indices(t, 2^h)` (`m2` squeezes, `idxCode`); digests `Dg`, default `dg0`; the message decoders are the
caller's. -/
def lbaseRdCode (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F)
    (gR : M → μ → F) : LBaseRd F (Fin (2 ^ h)) μ M Dg where
  t := t
  wL := 1
  wJ := m2
  d₀ := dg0
  gMt := gMt
  gR := gR
  chL := chalTheta p eF
  chJ := idxCode h hnQ

/-- **BASE with the code's derivations is round-by-round sound**, with error `lbaseErr … (bias²) 1`. -/
theorem lbase_rbrWide_code (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) {h : ℕ} (hh : h ≤ 64) (t m2 : ℕ)
    (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ)
    (dat : Sx → LBaseData F (Fin (2 ^ h))) {A d e : ℕ} (hA : 1 ≤ A) (hca : ∀ x, CAOn Unit (H x).code (H x).e A)
    (hinj : ∀ x, Function.Injective (H x).enc) (hd : ∀ x, MinDist (H x).code d) (h2 : ∀ x, 2 * (H x).e < d)
    (he : ∀ x, (H x).e = e) :
    RbrWide 2 (lbaseRdCode p eF h t m2 hnQ gMt gR).wB (lbaseSt (lbaseRdCode p eF h t m2 hnQ gMt gR) H dat)
      (lbaseErr F (Fin (2 ^ h)) A e t (fp2Bias p ^ 2) 1) := by
  have : Nonempty F := ⟨eF 0⟩
  exact lbase_rbrWide (lbaseRdCode p eF h t m2 hnQ gMt gR) H dat hA hca hinj hd h2 he _ _
    (chalTheta_prob_le p eF) (idxCode_prob_le hh hnQ)

/-- **BASE as a sub-protocol on the code's chain** (`toCSub`): its window at entry `a` (the targets absorb, round
0's message), two rounds of `lbaseRdCode`'s widths (labels `lab`, messages where `hasMsg`), its statement read off
the header by `xOf`, its messages decoded from the absorbed bytes by `dec`, its error `lbaseErr` at the code's biases. -/
noncomputable def lbaseCSub (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F)
    (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ) (dat : Sx → LBaseData F (Fin (2 ^ h))) (A e : ℕ)
    (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  toCSub a ⟨2, (lbaseRdCode p eF h t m2 hnQ gMt gR).wB, hasMsg, lab⟩
    (lbaseErr F (Fin (2 ^ h)) A e t (fp2Bias p ^ 2) 1) (lbaseSt (lbaseRdCode p eF h t m2 hnQ gMt gR) H dat) xOf dec rel

/-- **BASE is round-by-round sound on the code's chain** (`rbrWide_toCode` on `lbase_rbrWide_code`). -/
theorem lbaseCSub_rbr (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) {h : ℕ} (hh : h ≤ 64) (t m2 : ℕ)
    (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ)
    (dat : Sx → LBaseData F (Fin (2 ^ h))) {A d e : ℕ} (hA : 1 ≤ A) (hca : ∀ x, CAOn Unit (H x).code (H x).e A)
    (hinj : ∀ x, Function.Injective (H x).enc) (hd : ∀ x, MinDist (H x).code d) (h2 : ∀ x, 2 * (H x).e < d)
    (he : ∀ x, (H x).e = e) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8)
    (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) :
    RbrWide (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).R.n
      (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).R.w
      (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).St
      (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (lbase_rbrWide_code p eF hh t m2 hnQ gMt gR H dat hA hca hinj hd h2 he)

end BaseCode

/-! ## 3. The split with a header-read message -/

section SplitE

variable {D : Type}

/-- **The tail's state with a header-read message**: as `First3.tailSt`, but each of the tail's round messages `r` is
handed to the protocol as `ext hdr r` (`hdr` the tail's header: it holds the entries between the head and the tail,
e.g. BASE's masked-message absorb). -/
def tailStE (W : UInt64 → ℕ) (c : CSub D) (m : ℕ) (ext : List (TItem × D) → List UInt8 → List UInt8)
    (hdr : List (TItem × D)) (ρ : List (List UInt8 × List D)) : Prop :=
  tRem W (hdr.take c.a) = some 0 ∧ ∃ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds)
    ∧ ptr.length = m ∧ c.St (hdr.take c.a) (ptr ++ ρ.map (fun r => (ext hdr r.1, r.2)))

/-- **The tail with a header-read message**: window `a₃`, rounds `tailR`, `c`'s error, state `tailStE`, never
released. -/
def tailSubE (W : UInt64 → ℕ) (c : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (ext : List (TItem × D) → List UInt8 → List UInt8) : CSub D :=
  ⟨a₃, tailR c.R m hm lab, c.ε, tailStE W c m ext, fun _ => False⟩

/-- **The tail with a header-read message is round-by-round sound** when `c` is, with `c`'s error: for a fixed
header the extension is a fixed map on the round's message, and `c` is sound for every message. -/
theorem tailSubE_rbr [Fintype D] [Nonempty D] (W : UInt64 → ℕ) (c : CSub D) (h : RbrWide c.R.n c.R.w c.St c.ε)
    (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8) (ext : List (TItem × D) → List UInt8 → List UInt8) :
    RbrWide (tailSubE W c m a₃ hm lab ext).R.n (tailSubE W c m a₃ hm lab ext).R.w (tailSubE W c m a₃ hm lab ext).St
      (tailSubE W c m a₃ hm lab ext).ε := by
  refine ⟨fun hdr τ msg hl hns => ?_⟩
  have hl' : τ.length < c.R.n - m := hl
  set f : List UInt8 × List D → List UInt8 × List D := fun r => (ext hdr r.1, r.2) with hf
  by_cases hg : tRem W (hdr.take c.a) = some 0
      ∧ ∃ ptr pm ds, cRd (headSub c m).R W (hdr.drop c.a) = some (ptr, pm, ds) ∧ ptr.length = m
  · obtain ⟨ht, ptr, pm, ds, hc, hlen⟩ := hg
    have hdoom : ¬ c.St (hdr.take c.a) (ptr ++ τ.map f) := fun hs => hns ⟨ht, ptr, pm, ds, hc, hlen, hs⟩
    have hr := h.round (hdr.take c.a) (ptr ++ τ.map f) (ext hdr msg)
      (by rw [List.length_append, List.length_map]; omega) hdoom
    have key : ∀ (L : ℕ) (_ : (ptr ++ τ.map f).length = L),
        (PMF.uniformOfFintype (Fin (c.R.w L) → D)).toOuterMeasure
          {b | c.St (hdr.take c.a) ((ptr ++ τ.map f) ++ [(ext hdr msg, List.ofFn b)])} ≤ c.ε := by
      intro L hL'
      subst hL'
      exact hr
    refine le_trans (MeasureTheory.OuterMeasure.mono _ (fun b hb => ?_))
      (key (m + τ.length) (by rw [List.length_append, List.length_map, hlen]))
    obtain ⟨-, ptr', pm', ds', hc', -, hs⟩ := hb
    rw [hc] at hc'
    cases hc'
    show c.St (hdr.take c.a) ((ptr ++ τ.map f) ++ [(ext hdr msg, List.ofFn b)])
    simpa [List.append_assoc, List.map_append, hf] using hs
  · have he : {b : Fin ((tailSubE W c m a₃ hm lab ext).R.w τ.length) → D |
        (tailSubE W c m a₃ hm lab ext).St hdr (τ ++ [(msg, List.ofFn b)])} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, ptr, pm, ds, hc, hlen, -⟩
      exact hg ⟨ht, ptr, pm, ds, hc, hlen⟩
    rw [he, MeasureTheory.measure_empty]
    exact zero_le

/-- **The hand-off**: the tail's start claim at its window `a₃ ≥ c.a` makes the head alive on the whole chain. -/
theorem tailE_hand (W : UInt64 → ℕ) (c : CSub D) (m a₃ : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (ext : List (TItem × D) → List UInt8 → List UInt8) (ha : c.a ≤ a₃) (τ : List (TItem × D))
    (hlen : a₃ ≤ τ.length) (hst : (tailSubE W c m a₃ hm lab ext).St (τ.take a₃) []) :
    rdAlive W (headSub c m) τ := by
  obtain ⟨ht, ptr, pm, ds, hc, hl, hs⟩ := hst
  have hta : (τ.take a₃).take c.a = τ.take c.a := by rw [List.take_take, Nat.min_eq_left ha]
  rw [hta] at ht hs
  have hdrop : τ.drop c.a = (τ.take a₃).drop c.a ++ τ.drop a₃ := by
    conv_lhs => rw [← List.take_append_drop a₃ τ]
    exact List.drop_append_of_le_length (by rw [List.length_take]; omega)
  refine ⟨ht, ?_⟩
  show liftC (c.St (τ.take c.a)) (cRd (headSub c m).R W (τ.drop c.a))
  rw [hdrop]
  unfold cRd
  rw [List.foldl_append]
  unfold cRd at hc
  rw [hc, foldl_cRdStep_frozen (headSub c m).R W (by show m ≤ ptr.length; omega)]
  show c.St (τ.take c.a) ptr
  simpa using hs

/-- **A J-shaped chain is in the tail's event**: on `hd ++ es ++ ins ++ bat` (the header up to `c`'s window, the head's
`m` rounds, ANY interstitial entries, the tail's rounds), the tail at window `|hd ++ es ++ ins|` is alive when the
header and the window up to the tail are whole steps and `c`'s state of the head's reading followed by the tail's
rounds, each message extended by `ext` at the tail's header, is alive. -/
theorem splitE_alive (W : UInt64 → ℕ) (c : CSub D) (m : ℕ) (hm : ℕ → Bool) (lab : ℕ → List UInt8)
    (ext : List (TItem × D) → List UInt8 → List UInt8) (hd es ins bat : List (TItem × D)) (hhd : hd.length = c.a)
    (ht : tRem W hd = some 0) (ht₃ : tRem W (hd ++ es ++ ins) = some 0) {ptr : List (List UInt8 × List D)}
    {pm : Option (List UInt8)} {ds : List D} (hc : cRd (headSub c m).R W es = some (ptr, pm, ds))
    (hl : ptr.length = m) {ρ : List (List UInt8 × List D)} {pm' : Option (List UInt8)} {ds' : List D}
    (hb : cRd (tailR c.R m hm lab) W bat = some (ρ, pm', ds'))
    (hs : c.St hd (ptr ++ ρ.map (fun r => (ext (hd ++ es ++ ins) r.1, r.2)))) :
    rdAlive W (tailSubE W c m (hd ++ es ++ ins).length hm lab ext) (hd ++ es ++ ins ++ bat) := by
  have hX : hd ++ es ++ ins = hd ++ (es ++ ins) := List.append_assoc _ _ _
  refine ⟨?_, ?_⟩
  · show tRem W ((hd ++ es ++ ins ++ bat).take (hd ++ es ++ ins).length) = some 0
    rw [List.take_left' rfl]
    exact ht₃
  · show liftC (tailStE W c m ext ((hd ++ es ++ ins ++ bat).take (hd ++ es ++ ins).length))
      (cRd (tailR c.R m hm lab) W ((hd ++ es ++ ins ++ bat).drop (hd ++ es ++ ins).length))
    rw [List.take_left' rfl, List.drop_left' rfl, hb]
    show tailStE W c m ext (hd ++ es ++ ins) ρ
    refine ⟨?_, ptr, pm, ds, ?_, hl, ?_⟩
    · rw [hX, List.take_left' hhd]
      exact ht
    · rw [hX, List.drop_left' hhd]
      unfold cRd
      rw [List.foldl_append]
      unfold cRd at hc
      rw [hc, foldl_cRdStep_frozen (headSub c m).R W (by show m ≤ ptr.length; omega)]
    · rw [hX, List.take_left' hhd]
      rw [← hX]
      exact hs

end SplitE

/-! ## 4. Fixtures -/

section Fixture

/-- The fixture's field: the field of four elements. -/
abbrev LBF : Type := GaloisField 2 2

/-- Its elements, listed (classically). -/
noncomputable instance lbfFintype : Fintype LBF := Fintype.ofFinite _

/-- Its equality, decided (classically). -/
noncomputable instance lbfDecEq : DecidableEq LBF := Classical.decEq _

theorem lbf_card : Fintype.card LBF = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]
  norm_num

/-- The fixture's reading of digest pairs: any bijection `ZMod 2 × ZMod 2 ≃ LBF`. -/
noncomputable def lbEF : ZMod 2 × ZMod 2 ≃ LBF :=
  Fintype.equivOfCardEq (by rw [lbf_card]; rfl)

/-- The fixture's BASE: the one-point code `enc = id` on `Fin (2^0)`, radius `0`, the zero claim. -/
noncomputable def lbFixH (_ : Unit) : BaseRung LBF (Fin (2 ^ 0)) (Fin (2 ^ 0)) := ⟨LinearMap.id, 0, 0⟩

/-- The fixture's data: zero rows, target `T`. -/
noncomputable def lbFixDat (T : LBF) (_ : Unit) : LBaseData LBF (Fin (2 ^ 0)) := ⟨0, 0, T⟩

/-- The fixture's reader: the code's derivations at `p = 2`, `h = 0`, one position, one squeeze, zero messages. -/
noncomputable def lbFixRd : LBaseRd LBF (Fin (2 ^ 0)) (Fin (2 ^ 0)) Unit Dg :=
  lbaseRdCode 2 lbEF 0 1 1 (by norm_num) (fun _ => 0) (fun _ => 0)

/-- Every word is close to the whole space. -/
theorem lb_close_id {R : Type} (f : R → Fin (2 ^ 0) → LBF) :
    Close (LinearMap.range (LinearMap.id : (Fin (2 ^ 0) → LBF) →ₗ[LBF] (Fin (2 ^ 0) → LBF))) 0 f :=
  ⟨Finset.univ, by simp, fun a => ⟨f a, LinearMap.mem_range_self _ (f a), fun _ _ => rfl⟩⟩

/-- The fixture's distance: a nonzero word on one point has one nonzero symbol. -/
theorem lb_minDist :
    MinDist (LinearMap.range (LinearMap.id : (Fin (2 ^ 0) → LBF) →ₗ[LBF] (Fin (2 ^ 0) → LBF))) 1 := by
  intro u _ hu
  have hj : ∃ j, u j ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hu (funext hno)
  obtain ⟨j, hj⟩ := hj
  have : Nonempty {a : Fin (2 ^ 0) // u a ≠ 0} := ⟨⟨j, hj⟩⟩
  exact Nat.card_pos

/-- **Every premise of `lbase_rbrWide_code` holds at the fixture** (`A = 1`, `d = 1`, `e = 0`). -/
theorem lbase_fix_rbr (T : LBF) :
    RbrWide 2 lbFixRd.wB (lbaseSt lbFixRd lbFixH (lbFixDat T))
      (lbaseErr LBF (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 2) 1) :=
  lbase_rbrWide_code 2 lbEF (h := 0) (by norm_num) 1 1 (by norm_num) (fun _ => 0) (fun _ => 0) lbFixH
    (lbFixDat T) (A := 1) (d := 1) (e := 0) le_rfl (fun _ _ _ hn => absurd (lb_close_id _) hn)
    (fun _ => Function.injective_id) (fun _ => lb_minDist) (fun _ => by show 2 * 0 < 1; omega) (fun _ => rfl)

/-- **The honest run is alive after both rounds**, at every digest: zero rows, zero claim, target `0`, zero mask
target and responses. -/
theorem lbase_fix_honest (b₀ b₁ : List Dg) :
    lbaseSt lbFixRd lbFixH (lbFixDat 0) () [((), b₀), ((), b₁)] := by
  rw [lbaseSt_two]
  refine ⟨?_, fun q => ?_⟩
  · show (0 : (Fin (2 ^ 0) → LBF) →ₗ[LBF] LBF) _ = (0 : LBF) + _ * 0
    simp
  · show _ * (0 : Fin (2 ^ 0) → LBF) _ + (0 : Fin (2 ^ 0) → LBF) _ = (LinearMap.id : (Fin (2 ^ 0) → LBF) →ₗ[LBF] _) 0 _
    simp

/-- **The failure fixture**: with target `1` the start state is doomed (the zero claim is not `1`): the round-by-round
bound's bad event has a member. -/
theorem lbase_fix_doomed : ¬ lbaseSt lbFixRd lbFixH (lbFixDat 1) () [] := by
  rw [lbaseSt_nil]
  rintro ⟨-, h⟩
  simp [lbFixH, lbFixDat] at h

/-- **The evaluated error at the fixture is below `1`** (`≤ 3/8`). -/
theorem lbase_fix_err_lt : lbaseErr LBF (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 2) 1 < 1 := by
  unfold lbaseErr
  refine max_lt ?_ ?_
  · rw [lbf_card]
    have hb : fp2Bias 2 ^ 2 ≤ ((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) :=
      bias_pow_le_three_halves (by norm_num) (by norm_num)
    calc ((1 : ℕ) : ℝ≥0∞) / ((4 : ℕ) : ℝ≥0∞) * fp2Bias 2 ^ 2
        ≤ ((1 : ℕ) : ℝ≥0∞) / ((4 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) := mul_le_mul' le_rfl hb
      _ = ((1 * 3 : ℕ) : ℝ≥0∞) / ((4 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
      _ < 1 := by
          rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
          exact_mod_cast (show 1 * 3 < 4 * 2 by norm_num)
  · simp

end Fixture

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterBase

open ZK60.Sound ZK60.Exec ZK60.B6b ZK60.Lib.SegmentRun.JTower
open scoped ENNReal

/-- The component's non-vacuity (gate convention): at the fixture (the field of four elements, the one-point code `enc = id`,
radius `0`, the zero claim; the code's derivations at `p = 2`, `h = 0`) BASE's round-by-round soundness holds
(`lbase_rbrWide_code` with every premise discharged, `lbase_fix_rbr`) at an error below `1` (`lbase_fix_err_lt`); the
honest run (zero rows, zero claim, target `0`, zero messages) is alive after both rounds at every digest; and with
target `1` the start state is doomed (the bad event has a member, `lbase_fix_doomed`). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := RbrWide 2 lbFixRd.wB (lbaseSt lbFixRd lbFixH (lbFixDat 1))
      (lbaseErr LBF (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 2) 1)
    ∧ lbaseErr LBF (Fin (2 ^ 0)) 1 0 1 (fp2Bias 2 ^ 2) 1 < 1
  honestAccepts _ := (∀ b₀ b₁ : List Dg, lbaseSt lbFixRd lbFixH (lbFixDat 0) () [((), b₀), ((), b₁)])
    ∧ ¬ lbaseSt lbFixRd lbFixH (lbFixDat 1) () []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨lbase_fix_rbr 1, lbase_fix_err_lt⟩, lbase_fix_honest, lbase_fix_doomed⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterBase
