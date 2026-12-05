/-
J100, piece 6: **the bind at a K4 field and the tower's code-chain sub-protocols with two-squeeze derivations**: the
twins of `B6bFirstFS.bind_rbrWide_code`, `bindCSub`, `rungCSub` and `LaterBase.lbaseCSub` with every field challenge
read by `Chal4` (two squeezes per K4 element), so the `hR` premises of the code-chain composition
(`fs_code_chain_sound_sched`) hold at the errors `Budget100` evaluates.

* **`bind_rbrWide_code4`**: the bind (one round, one K4 challenge per claim, `wT·2` squeezes in the claims' order `eQ`,
  `chal4Rows`) is round-by-round sound with error `1/|F|·(1 + p/2^128)^(4·wT)` (`B6bFirstFS.bind_rbrWide` with
  `Chal4.chal4Rows_prob_le`);
* `bindCSub4`, **`bindCSub4_rbr`**; `rungCSub4` (rounds `k + 3` of `TowerK4.rungRdCode4`'s widths), **`rungCSub4_rbr`**;
  `lbaseCSub4` (two rounds of `TowerK4.lbaseRdCode4`'s widths), **`lbaseCSub4_rbr`** (`ExecOpeningFS.rbrWide_toCode` on
  `TowerK4.rung_rbrWide_code4` / `lbase_rbrWide_code4` / `bind_rbrWide_code4`);
* at `Fp4.K4` (`p = gP`, `e4 = Fp4.e4`): **`bindCSub4_eps`**, **`rungCSub4_eps`**, **`lbaseCSub4_eps`**: the
  sub-protocols' errors ARE `Budget100.bindErr4 wT`, `rungErr4 r` (at `B = 2^codeLog`, degree `2`, radius, checks)
  and `baseErr4 r` (at `A = 2^codeLog`).

No premise beyond those of the generic theorems (the rung's `Ok`, `k`, degree and radius facts; BASE's correlated
agreement, injectivity, distance and radius facts; `h ≤ 64`, `t ≤ 4·m2`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over the field of sixteen elements (`TowerK4.T4F`, `p = 2`): the bind with
one claim, the one-point code `enc = id`, radius `0`, zero coefficients: `bind_rbrWide_code4` applies, the start is
alive at the claim value `0` and DOOMED at the claim value `1` (the bad event has a member), the evaluated error
`1/16·b⁴ < 1`; `lbaseCSub4_rbr` with every premise discharged at `TowerK4`'s BASE fixture, its start doomed at every
header with target `1`, the error below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.TowerK4
import ZK60Formal.Lib.SegmentRun.J100.Budget100
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.CSub4

open ZK60.Sound ZK60.Exec ZK60.B6b ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.J100.Chal4
open ZK60.Lib.SegmentRun.J100.TowerK4
open Code Prob
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The bind and the code-chain sub-protocols -/

section Code

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The bind with two-squeeze challenges** (one K4 challenge per claim, in the claims' order `eQ`): round-by-round
sound with error `1/|F|·bias^(4·|claims|)`. -/
theorem bind_rbrWide_code4 {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ}
    (p : ℕ) [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ)
    (uw : (μ → F) → ℕ → F) (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ}
    (eQ : Q ≃ Fin wT) :
    RbrWide (M := M) 1 (fun _ => wT * 2) (bindSt enc e uw src upart dat (wT * 2) (chal4Rows p e4 eQ) dg0)
      ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias p ^ (4 * wT)) := by
  have : Nonempty F := ⟨e4 (fun _ => 0)⟩
  exact bind_rbrWide enc e uw src upart dat (wT * 2) (chal4Rows p e4 eQ) dg0 _ (chal4Rows_prob_le p e4 eQ)

/-- **The bind as a sub-protocol on the code's chain**, one round of `wT·2` squeezes. -/
noncomputable def bindCSub4 {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] {k : ℕ} (p : ℕ)
    (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ) (uw : (μ → F) → ℕ → F)
    (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  toCSub a ⟨1, fun _ => wT * 2, hasMsg, lab⟩ ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias p ^ (4 * wT))
    (bindSt enc e uw src upart dat (wT * 2) (chal4Rows p e4 eQ) dg0) xOf dec rel

/-- **The bind at K4 is round-by-round sound on the code's chain.** -/
theorem bindCSub4_rbr {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ} (p : ℕ)
    [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ) (uw : (μ → F) → ℕ → F)
    (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) :
    RbrWide (bindCSub4 p e4 enc e uw src upart dat eQ a hasMsg lab xOf dec rel).R.n
      (bindCSub4 p e4 enc e uw src upart dat eQ a hasMsg lab xOf dec rel).R.w
      (bindCSub4 p e4 enc e uw src upart dat eQ a hasMsg lab xOf dec rel).St
      (bindCSub4 p e4 enc e uw src upart dat eQ a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (bind_rbrWide_code4 (M := M) p e4 enc e uw src upart dat eQ)

/-- **A rung's rounds at K4 as a sub-protocol on the code's chain**: `k + 3` rounds of `rungRdCode4`'s widths. -/
noncomputable def rungCSub4 {μ ν R Msg M Sx : Type} [Fintype R] (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F)
    (h k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg) (gY : M → ν → F)
    (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R) (B dg e : ℕ) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  toCSub a ⟨k + 3, (rungRdCode4 p e4 h k t m2 hnQ gM gR gY).w, hasMsg, lab⟩
    (rungErr F (Fin (2 ^ h)) B dg e t (fp2Bias p ^ 4) (fp2Bias p ^ 4) 1 (fp2Bias p ^ (4 * (1 + 2 * t))))
    (rungSt (rungRdCode4 p e4 h k t m2 hnQ gM gR gY) G dat) xOf dec rel

/-- **A rung's rounds at K4 are round-by-round sound on the code's chain.** -/
theorem rungCSub4_rbr {μ ν R Msg M Sx : Type} [Fintype R] [Nonempty R] (p : ℕ) [NeZero p]
    (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) {h : ℕ} (hh : h ≤ 64) (k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F)
    (gR : M → Msg) (gY : M → ν → F) (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg)
    (dat : Sx → RungData F (Fin (2 ^ h)) R) {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = k)
    (hdeg : ∀ x, (G x).deg ≤ dg) (he : ∀ x, (G x).e = e) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8)
    (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) :
    RbrWide (rungCSub4 p e4 h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).R.n
      (rungCSub4 p e4 h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).R.w
      (rungCSub4 p e4 h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).St
      (rungCSub4 p e4 h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (rung_rbrWide_code4 p e4 hh k t m2 hnQ gM gR gY G dat hOk hk hdeg he)

variable {μ M Sx : Type}

/-- **BASE at K4 as a sub-protocol on the code's chain**: two rounds of `lbaseRdCode4`'s widths. -/
noncomputable def lbaseCSub4 (p : ℕ) (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4)
    (gMt : M → F) (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ) (dat : Sx → LBaseData F (Fin (2 ^ h)))
    (A e : ℕ) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx)
    (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) : CSub Dig :=
  toCSub a ⟨2, (lbaseRdCode4 p e4 h t m2 hnQ gMt gR).wB, hasMsg, lab⟩
    (lbaseErr F (Fin (2 ^ h)) A e t (fp2Bias p ^ 4) 1) (lbaseSt (lbaseRdCode4 p e4 h t m2 hnQ gMt gR) H dat) xOf dec
    rel

/-- **BASE at K4 is round-by-round sound on the code's chain.** -/
theorem lbaseCSub4_rbr (p : ℕ) [NeZero p] (e4 : (Fin 2 → ZMod p × ZMod p) ≃ F) {h : ℕ} (hh : h ≤ 64) (t m2 : ℕ)
    (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F) (H : Sx → BaseRung F (Fin (2 ^ h)) μ)
    (dat : Sx → LBaseData F (Fin (2 ^ h))) {A d e : ℕ} (hA : 1 ≤ A) (hca : ∀ x, CAOn Unit (H x).code (H x).e A)
    (hinj : ∀ x, Function.Injective (H x).enc) (hd : ∀ x, MinDist (H x).code d) (h2 : ∀ x, 2 * (H x).e < d)
    (he : ∀ x, (H x).e = e) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx)
    (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) :
    RbrWide (lbaseCSub4 p e4 h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).R.n
      (lbaseCSub4 p e4 h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).R.w
      (lbaseCSub4 p e4 h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).St
      (lbaseCSub4 p e4 h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (lbase_rbrWide_code4 p e4 hh t m2 hnQ gMt gR H dat hA hca hinj hd h2 he)

end Code

/-! ## 2. At `Fp4.K4`: the errors are `Budget100`'s -/

section AtK4

open ZK60.Lib.SegmentRun.J100.Fp4
open ZK60.Lib.SegmentRun.J100.Budget100 (bindErr4 rungErr4 baseErr4)

/-- **The bind's error at K4 is `Budget100.bindErr4`.** -/
theorem bindCSub4_eps {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] {k : ℕ}
    (enc : (μ → K4) →ₗ[K4] (ι → K4)) (e : ℕ) (uw : (μ → K4) → ℕ → K4) (src upart : (ν → K4) → μ → K4)
    (dat : Sx → BindData K4 ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) (a : ℕ) (hasMsg : ℕ → Bool)
    (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) :
    (bindCSub4 gP e4 enc e uw src upart dat eQ a hasMsg lab xOf dec rel).ε = bindErr4 wT := by
  unfold bindErr4
  rw [Nat.cast_one]
  rfl

/-- **A rung's error at K4 is `Budget100.rungErr4 r`** (at `B = 2^codeLog`, degree `2`, the rung's radius and
checks). -/
theorem rungCSub4_eps {μ ν R Msg M Sx : Type} [Fintype R] (r : Rung) (k m2 : ℕ) (hnQ : r.checks ≤ m2 * 4)
    (gM : M → K4) (gR : M → Msg) (gY : M → ν → K4) (G : Sx → LaterRung K4 (Fin (2 ^ r.codeLog)) μ ν R Msg)
    (dat : Sx → RungData K4 (Fin (2 ^ r.codeLog)) R) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8)
    (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (TItem × Dig) → Prop) :
    (rungCSub4 gP e4 r.codeLog k r.checks m2 hnQ gM gR gY G dat (2 ^ r.codeLog) 2 r.radius a hasMsg lab xOf dec
      rel).ε = rungErr4 r := rfl

/-- **BASE's error at K4 is `Budget100.baseErr4 r`** (at `A = 2^codeLog`). -/
theorem lbaseCSub4_eps {μ M Sx : Type} (r : Rung) (m2 : ℕ) (hnQ : r.checks ≤ m2 * 4) (gMt : M → K4)
    (gR : M → μ → K4) (H : Sx → BaseRung K4 (Fin (2 ^ r.codeLog)) μ) (dat : Sx → LBaseData K4 (Fin (2 ^ r.codeLog)))
    (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) :
    (lbaseCSub4 gP e4 r.codeLog r.checks m2 hnQ gMt gR H dat (2 ^ r.codeLog) r.radius a hasMsg lab xOf dec rel).ε
      = baseErr4 r := rfl

end AtK4

/-! ## 3. Fixtures -/

section Fixture

/-- The bind fixture's data: one claim (`Unit`), `k = 0`, zero coefficients, claim value `v`, zero table. -/
noncomputable def t4BDat (v : T4F) (_ : Unit) : BindData T4F (Fin (2 ^ 0)) (Fin (2 ^ 0)) Unit 0 :=
  ⟨fun _ _ _ => 0, fun _ => v, 0⟩

/-- The bind fixture's claim order. -/
def t4Q : Unit ≃ Fin 1 := Equiv.ofUnique Unit (Fin 1)

/-- The bind fixture's state (`enc = id`, radius `0`). -/
noncomputable def t4BSt (v : T4F) : Unit → List (Unit × List Dg) → Prop :=
  bindSt (ν := Unit) LinearMap.id 0 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (t4BDat v) (1 * 2) (chal4Rows 2 t4E4 t4Q)
    dg0

/-- **`bind_rbrWide_code4` applies at the fixture.** -/
theorem t4_bind_rbr (v : T4F) :
    RbrWide (M := Unit) 1 (fun _ => 1 * 2) (t4BSt v) ((1 : ℝ≥0∞) / Fintype.card T4F * fp2Bias 2 ^ (4 * 1)) :=
  bind_rbrWide_code4 (M := Unit) 2 t4E4 LinearMap.id 0 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (t4BDat v) t4Q

/-- **The honest start is alive** (claim value `0`). -/
theorem t4_bind_alive : t4BSt 0 () [] := by
  refine ⟨t4_close_id _, fun _ => ?_⟩
  simp [firstDot, t4BDat]

/-- **The failure fixture**: with claim value `1` the start is doomed (the bad event has a member). -/
theorem t4_bind_doomed : ¬ t4BSt 1 () [] := by
  rintro ⟨-, h⟩
  have h1 := h ()
  simp [firstDot, t4BDat] at h1

/-- **The bind's evaluated error at the fixture is below `1`** (`≤ 3/32`). -/
theorem t4_bind_err_lt : (1 : ℝ≥0∞) / Fintype.card T4F * fp2Bias 2 ^ (4 * 1) < 1 := by
  rw [t4_card]
  calc (1 : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * fp2Bias 2 ^ (4 * 1)
      ≤ ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) := by
        rw [Nat.cast_one]
        exact mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num) (by norm_num))
    _ = ((1 * 3 : ℕ) : ℝ≥0∞) / ((16 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
        exact_mod_cast (show 1 * 3 < 16 * 2 by norm_num)

/-- `TowerK4`'s BASE fixture as a code-chain sub-protocol (target `T`, every header read as `()`). -/
noncomputable def t4LCSub (T : T4F) : CSub Dig :=
  lbaseCSub4 (M := Unit) 2 t4E4 0 1 1 (by norm_num) (fun _ => 0) (fun _ => 0) t4H (t4Dat T) 1 0 0 (fun _ => false)
    (fun _ => []) (fun _ => ()) (fun _ => ()) (fun _ => False)

/-- **`lbaseCSub4_rbr` applies at the fixture**, every premise discharged. -/
theorem t4_lcsub_rbr (T : T4F) :
    RbrWide (t4LCSub T).R.n (t4LCSub T).R.w (t4LCSub T).St (t4LCSub T).ε :=
  lbaseCSub4_rbr (M := Unit) 2 t4E4 (h := 0) (by norm_num) 1 1 (by norm_num) (fun _ => 0) (fun _ => 0) t4H
    (t4Dat T) (A := 1) (d := 1) (e := 0) le_rfl (fun _ _ _ hn => absurd (t4_close_id _) hn)
    (fun _ => Function.injective_id) (fun _ => t4_minDist) (fun _ => by show 2 * 0 < 1; omega) (fun _ => rfl) 0
    (fun _ => false) (fun _ => []) (fun _ => ()) (fun _ => ()) (fun _ => False)

/-- **The failure fixture on the chain**: with target `1` the start is doomed at every header. -/
theorem t4_lcsub_doomed (hdr : List (TItem × Dig)) : ¬ (t4LCSub 1).St hdr [] := t4_doomed

/-- The component's non-vacuity (gate convention): at the field of sixteen elements (`p = 2`) the bind's
round-by-round soundness at K4 holds (`bind_rbrWide_code4`), its start is alive at claim value `0` and doomed at `1`,
its error is below `1`; BASE as a code-chain sub-protocol is round-by-round sound (`lbaseCSub4_rbr`, every premise
discharged), doomed at target `1` at every header, with error below `1`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := RbrWide (M := Unit) 1 (fun _ => 1 * 2) (t4BSt 1) ((1 : ℝ≥0∞) / Fintype.card T4F * fp2Bias 2 ^ (4 * 1))
    ∧ (1 : ℝ≥0∞) / Fintype.card T4F * fp2Bias 2 ^ (4 * 1) < 1
    ∧ RbrWide (t4LCSub 1).R.n (t4LCSub 1).R.w (t4LCSub 1).St (t4LCSub 1).ε
    ∧ (t4LCSub 1).ε < 1
  honestAccepts _ := t4BSt 0 () [] ∧ ¬ t4BSt 1 () [] ∧ ∀ hdr : List (TItem × Dig), ¬ (t4LCSub 1).St hdr []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨t4_bind_rbr 1, t4_bind_err_lt, t4_lcsub_rbr 1, t4_err_lt⟩, t4_bind_alive, t4_bind_doomed, t4_lcsub_doomed⟩

end Fixture

end ZK60.Lib.SegmentRun.J100.CSub4
