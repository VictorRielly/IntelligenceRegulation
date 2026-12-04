/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the sixth foundation adapter: **the regular (Ligero-style) opening
as a component, at δ/3 and δ/2.**

`FSOpening.lean` proves one opening of the polynomial commitment round-by-round sound on digests (`opening_rbrWide`,
the soundness rounds for the matrix the statement names): round 0, no message, the `w0` squeezes of `(λ, ρ)`
(`challenge_fp2_vec`, `lrCode`); round 1, the clear vectors, then the `m` squeezes of the column indices
(`challenge_indices`, `idxCode`); per round at most `max(A/|E|·(1 + p/2^128)^(2·w0), ((N − (e + 1))/N)^Q)`, `A` the
correlated-agreement count (`CAOn`). Here:

* **`openErr |E| A w0 N e Q p = max(A/|E|·(1 + p/2^128)^(2·w0), ((N − (e + 1))/N)^Q)`** (D103), and
  `opening_rbrWide_code`: `opening_rbrWide` with the code's derivations, at `openErr`.
* **`openingIOP`**: the two rounds as a component for any injective linear code with minimum distance `d`, `2e < d`
  and a correlated-agreement count `A ≥ e + 1`; the claim: `GroupsGood` (the matrix is `e`-close and every claim holds
  of its decoded message); the state `opSt`; the verifier: the checks of `verify_zk_tagged` on the named matrix
  (`GroupsAccept` at the derived `(λ, ρ)` and indices; the Merkle layer is the column commitment's).
* **`openingThirdIOP`** (δ/3, D15): a Reed–Solomon code of degree `≤ K` on `N = 2^h` points with `3e + K + 1 ≤ N`;
  `A = e + 1` (`caOn_third`): per-round error `openErr |E| (e + 1) w0 N e Q p`.
* **`openingHalfIOP`** (δ/2, D59, BCIKS20 Thm 3.1): `2e + K + 1 ≤ N`; `A = N` (`caOn_rsCode`): per-round error
  `openErr |E| N w0 N e Q p`.
* **Witness** (`GF(4)`, `N = 2`, `K = 0` (the constant code), `e = 0`, one zero row, one claim `⟨row, 1⟩ = 0`): the
  honest transcript is accepted by both instances (`Opening.nonVacuity`), and `opening_fs_sound_fixture` applies
  `IOPComponent.fs_sound` to the δ/2 instance through `finCodec` on the code's chain.
* **False-claim fixtures** (`GF(16)`, `p = 4`, the claimed value `1` of the zero row, four column queries): the claim
  is false (`gfOpenF_false`); at `(λ, ρ)` digests deriving `0` the zero vectors pass every check (`gfOpenF_cheat`: the
  batching weight kills the false claim); `opening_third_fs_sound_false` / `opening_half_fs_sound_false` apply
  `IOPComponent.fs_sound` to both instances with that cheating prover, and the evaluated bounds are below `1`
  (δ/3: `2·max(2/16, 1/16) = 4/16`; δ/2: `2·max(4/16, 1/16) = 8/16`). Over `GF(4)` the δ/2 term `2/4·(1 + p/2^128)^4`
  per round is already `> 1/2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.FSOpening
import ZK60Formal.SoundGroups
import ZK60Formal.FSComposeBlock
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset Prob Code ZK60.Sound

/-- **The opening's per-round error** at field size `cardE`, correlated-agreement count `A`, `w0` squeezes for
`(λ, ρ)`, `N` columns, proximity `e`, `Q` column queries and `challenge_fp2` modulus `p`:
`max(A/|E|·(1 + p/2^128)^(2·w0), ((N − (e + 1))/N)^Q)` (D103). -/
noncomputable def openErr (cardE A w0 N e Q p : ℕ) : ℝ≥0∞ :=
  max ((A : ℝ≥0∞) / cardE * (1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ (2 * w0))
    ((((N - (e + 1) : ℕ) : ℝ≥0∞) / N) ^ Q)

section Component

variable {E κ μ G Cl : Type} [Field E] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [Fintype Cl] [DecidableEq Cl] [DecidableEq G] {X : Type} {h : ℕ}

/-- **The opening with the code's derivations** (`lrCode`, `idxCode`), at `openErr`. -/
theorem opening_rbrWide_code (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E)) (henc : Function.Injective enc) {d e A : ℕ}
    (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d) (hA : e + 1 ≤ A)
    (hca : CAOn Unit (LinearMap.range enc) e A) (clOf : X → OClaims Cl G κ μ E) {w0 m nQ : ℕ} (hnQ : nQ ≤ m * 4)
    (eLR : Fin w0 ≃ Cl ⊕ κ) (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) :
    RbrWide 2 (opW w0 m) (fun x => opSt enc e clOf d₀ w0 m (lrCode p eF eLR) (idxCode h hnQ) (Ux x) x)
      (openErr (Fintype.card E) A w0 (2 ^ h) e nQ p) := by
  have : Nonempty E := ⟨eF 0⟩
  refine (opening_rbrWide enc henc hd h2 hA hca clOf d₀ w0 m (lrCode p eF eLR) (idxCode h hnQ) _ 1
    (lrCode_prob_le p eF eLR) (idxCode_prob_le hh hnQ) Ux).mono (le_of_eq ?_)
  rw [Fintype.card_fin, mul_one]
  rfl

/-- **The regular opening as a component**: `(λ, ρ)`, then the clear vectors and the indices; the claim
`GroupsGood`; the state `opSt`; the verifier: the checks on the named matrix at full length; per-round error
`openErr`. -/
noncomputable def openingIOP (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E)) (henc : Function.Injective enc) {d e A : ℕ}
    (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d) (hA : e + 1 ≤ A)
    (hca : CAOn Unit (LinearMap.range enc) e A) (clOf : X → OClaims Cl G κ μ E) {w0 m nQ : ℕ} (hw0 : 0 < w0)
    (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ) (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) :
    IOPComponent X (OMsg G μ E) Dg where
  rounds := 2
  width := opW w0 m
  width_pos := opW_pos hw0 hm
  hasMsg := opMsg
  lang x := GroupsGood enc e (Ux x) (clOf x).rw (clOf x).cw (clOf x).grp (clOf x).val
  state x := opSt enc e clOf d₀ w0 m (lrCode p eF eLR) (idxCode h hnQ) (Ux x) x
  err _ := openErr (Fintype.card E) A w0 (2 ^ h) e nQ p
  rbr := (opening_rbrWide_code p eF hh enc henc hd h2 hA hca clOf hnQ eLR Ux d₀).toT
  start _ hx := hx
  accepts x := opSt enc e clOf d₀ w0 m (lrCode p eF eLR) (idxCode h hnQ) (Ux x) x
  final _ _ _ ha := ha

/-- The opening's budget: two rounds at `openErr`. -/
theorem openingIOP_budget_total (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E)) (henc : Function.Injective enc) {d e A : ℕ}
    (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d) (hA : e + 1 ≤ A)
    (hca : CAOn Unit (LinearMap.range enc) e A) (clOf : X → OClaims Cl G κ μ E) {w0 m nQ : ℕ} (hw0 : 0 < w0)
    (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ) (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) :
    (openingIOP p eF hh enc henc hd h2 hA hca clOf hw0 hm hnQ eLR Ux d₀).budget.total ()
      = 2 * openErr (Fintype.card E) A w0 (2 ^ h) e nQ p := by
  rw [IOPComponent.budget_total]
  show ∑ _i ∈ range 2, openErr (Fintype.card E) A w0 (2 ^ h) e nQ p = _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

omit [Fintype E] [DecidableEq E] [Fintype μ] in
/-- The Reed–Solomon code's minimum distance on `2^h` points: `2^h − K`. -/
theorem minDist_rs_range (dom : Fin (2 ^ h) ↪ E) (K : ℕ) (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E))
    (hrange : LinearMap.range enc = rsCode dom K) : MinDist (LinearMap.range enc) (2 ^ h - K) := by
  have := minDist_rsCode dom K
  rw [Fintype.card_fin] at this
  rw [hrange]
  exact this

/-- **The opening at δ/3** (D15): a Reed–Solomon code with `3e + K + 1 ≤ 2^h`, `A = e + 1` (`caOn_third`). -/
noncomputable def openingThirdIOP (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (dom : Fin (2 ^ h) ↪ E) {e K : ℕ} (hn : 3 * e + K + 1 ≤ 2 ^ h) (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E))
    (henc : Function.Injective enc) (hrange : LinearMap.range enc = rsCode dom K) (clOf : X → OClaims Cl G κ μ E)
    {w0 m nQ : ℕ} (hw0 : 0 < w0) (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ)
    (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) : IOPComponent X (OMsg G μ E) Dg :=
  openingIOP (e := e) (A := e + 1) p eF hh enc henc (minDist_rs_range dom K enc hrange)
    (show 2 * e < 2 ^ h - K by omega) le_rfl
    (caOn_third (minDist_rs_range dom K enc hrange) (show 3 * e < 2 ^ h - K by omega)) clOf hw0 hm hnQ eLR Ux d₀

/-- The δ/3 opening's per-round error: `openErr |E| (e + 1) w0 2^h e Q p`. -/
theorem openingThirdIOP_err (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (dom : Fin (2 ^ h) ↪ E) {e K : ℕ} (hn : 3 * e + K + 1 ≤ 2 ^ h) (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E))
    (henc : Function.Injective enc) (hrange : LinearMap.range enc = rsCode dom K) (clOf : X → OClaims Cl G κ μ E)
    {w0 m nQ : ℕ} (hw0 : 0 < w0) (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ)
    (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) (i : ℕ) :
    (openingThirdIOP p eF hh dom hn enc henc hrange clOf hw0 hm hnQ eLR Ux d₀).err i
      = openErr (Fintype.card E) (e + 1) w0 (2 ^ h) e nQ p := rfl

omit [DecidableEq E] [Fintype μ] in
/-- The Reed–Solomon code's correlated-agreement count at δ/2: `2^h` (`caOn_rsCode`). -/
theorem caOn_rs_range (dom : Fin (2 ^ h) ↪ E) {e K : ℕ} (hn : 2 * e + K + 1 ≤ 2 ^ h)
    (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E)) (hrange : LinearMap.range enc = rsCode dom K) :
    CAOn Unit (LinearMap.range enc) e (2 ^ h) := by
  have := caOn_rsCode dom (e := e) (K := K) (by rw [Fintype.card_fin]; exact hn)
  rw [Fintype.card_fin] at this
  rw [hrange]
  exact this

/-- **The opening at δ/2** (D59, BCIKS20 Thm 3.1): a Reed–Solomon code with `2e + K + 1 ≤ 2^h`, `A = 2^h`
(`caOn_rsCode`). -/
noncomputable def openingHalfIOP (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (dom : Fin (2 ^ h) ↪ E) {e K : ℕ} (hn : 2 * e + K + 1 ≤ 2 ^ h) (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E))
    (henc : Function.Injective enc) (hrange : LinearMap.range enc = rsCode dom K) (clOf : X → OClaims Cl G κ μ E)
    {w0 m nQ : ℕ} (hw0 : 0 < w0) (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ)
    (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) : IOPComponent X (OMsg G μ E) Dg :=
  openingIOP (e := e) (A := 2 ^ h) p eF hh enc henc (minDist_rs_range dom K enc hrange)
    (show 2 * e < 2 ^ h - K by omega) (show e + 1 ≤ 2 ^ h by omega)
    (caOn_rs_range dom hn enc hrange) clOf hw0 hm hnQ eLR Ux d₀

/-- The δ/2 opening's per-round error: `openErr |E| 2^h w0 2^h e Q p`. -/
theorem openingHalfIOP_err (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ E) (hh : h ≤ 64)
    (dom : Fin (2 ^ h) ↪ E) {e K : ℕ} (hn : 2 * e + K + 1 ≤ 2 ^ h) (enc : (μ → E) →ₗ[E] (Fin (2 ^ h) → E))
    (henc : Function.Injective enc) (hrange : LinearMap.range enc = rsCode dom K) (clOf : X → OClaims Cl G κ μ E)
    {w0 m nQ : ℕ} (hw0 : 0 < w0) (hm : 0 < m) (hnQ : nQ ≤ m * 4) (eLR : Fin w0 ≃ Cl ⊕ κ)
    (Ux : X → κ → Fin (2 ^ h) → E) (d₀ : Dg) (i : ℕ) :
    (openingHalfIOP p eF hh dom hn enc henc hrange clOf hw0 hm hnQ eLR Ux d₀).err i
      = openErr (Fintype.card E) (2 ^ h) w0 (2 ^ h) e nQ p := rfl

end Component

/-! ## The witnesses: two columns, the constant code (Reed–Solomon of degree `0`), one row, one claim -/

section Witness

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Two evaluation points (any two distinct elements). -/
noncomputable def dom2 (h : 2 ^ 1 ≤ Fintype.card F) : Fin (2 ^ 1) ↪ F :=
  (Fin.castLEEmb h).trans (Fintype.equivFin F).symm.toEmbedding

/-- **The constant code**: one message symbol repeated on both columns. -/
noncomputable def constEnc : (Unit → F) →ₗ[F] (Fin (2 ^ 1) → F) := LinearMap.funLeft F F (fun _ => ())

omit [Fintype F] [DecidableEq F] in
theorem constEnc_injective : Function.Injective (constEnc F) :=
  LinearMap.funLeft_injective_of_surjective _ _ _ (fun _ => ⟨0, rfl⟩)

omit [Fintype F] [DecidableEq F] in
/-- The constant code is the Reed–Solomon code of degree `0` on any two points. -/
theorem constEnc_range (dom : Fin (2 ^ 1) ↪ F) : LinearMap.range (constEnc F) = rsCode dom 0 := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Polynomial.C (v ()), by simp, fun _ => by simp [constEnc, LinearMap.funLeft]⟩
  · rintro ⟨q, hq, hw⟩
    refine ⟨fun _ => q.coeff 0, funext fun j => ?_⟩
    have hq' : q.eval (dom j) = q.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hq]
      exact Polynomial.eval_C
    rw [hw j, hq']
    rfl

/-- The claims: one claim, row weight `1`, column weight `1`, value `v`. -/
def claims1 (v : F) : Unit → OClaims Unit Unit Unit Unit F :=
  fun _ => ⟨fun _ _ => 1, fun _ _ => 1, fun _ => (), fun _ => v⟩

/-- The matrix: one row, zero. -/
def zeroRow : Unit → Unit → Fin (2 ^ 1) → F := fun _ _ _ => 0

/-- The draw order of `(λ, ρ)` (any bijection). -/
noncomputable def lr2 : Fin 2 ≃ Unit ⊕ Unit := Fintype.equivOfCardEq (by simp)

/-- The all-zero round-1 message. -/
def zeroOMsg : OMsg Unit Unit F := (fun _ _ => 0, fun _ => 0)

omit [Fintype F] [DecidableEq F] in
/-- The zero row is a codeword: close at distance `0`. -/
theorem zeroRow_close : Close (LinearMap.range (constEnc F)) 0 (zeroRow F ()) :=
  ⟨univ, by simp, fun _ => ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- The zero row decodes to the zero message. -/
theorem zeroRow_decode : decodeRows (constEnc F) 0 (zeroRow F ()) = 0 := by
  obtain ⟨_, S, hS, hU⟩ := closeTable_spec (zeroRow_close F)
  have hSu : S = univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS))
  funext i
  have hT : closeTable (LinearMap.range (constEnc F)) 0 (zeroRow F ()) i = 0 := by
    funext j
    rw [← hU j (by rw [hSu]; exact mem_univ j) i]
    rfl
  show decodeWord (constEnc F) (closeTable (LinearMap.range (constEnc F)) 0 (zeroRow F ()) i) = 0
  rw [hT, show (0 : Fin (2 ^ 1) → F) = constEnc F 0 from (map_zero (constEnc F)).symm,
    decodeWord_enc (constEnc F) (constEnc_injective F)]

omit [Fintype F] [DecidableEq F] in
/-- The claim `⟨zero row, 1⟩ = v` holds exactly when `v = 0`. -/
theorem zeroRow_good_iff (v : F) :
    GroupsGood (constEnc F) 0 (zeroRow F ()) (claims1 F v ()).rw (claims1 F v ()).cw (claims1 F v ()).grp
      (claims1 F v ()).val ↔ v = 0 := by
  constructor
  · rintro ⟨-, h⟩
    have h1 := h ()
    rw [zeroRow_decode] at h1
    simpa [claimValue, claims1] using h1.symm
  · rintro rfl
    refine ⟨zeroRow_close F, fun _ => ?_⟩
    rw [zeroRow_decode]
    simp [claimValue, claims1]

omit [Fintype F] [DecidableEq F] in
/-- The checks at `(λ, ρ)` with `λ = 0` (any `ρ`, any indices) pass with the zero vectors, whatever the claimed
value. -/
theorem zeroRow_accepts_lam0 (v : F) (ρ : Unit → F) {Q : ℕ} (J : Fin Q → Fin (2 ^ 1)) :
    GroupsAccept (constEnc F) (zeroRow F ()) (claims1 F v ()).rw (claims1 F v ()).cw (claims1 F v ()).grp
      (claims1 F v ()).val (fun g _ _ => (zeroOMsg F).1 g) (fun _ _ => (zeroOMsg F).2) (fun _ => 0) ρ J := by
  refine ⟨fun g _ => ?_, fun g _ k => ?_, fun k => ?_⟩
  · simp [zeroOMsg, groupWant, claims1]
  · simp [zeroOMsg, comb, zeroRow, constEnc]
  · simp [zeroOMsg, comb, zeroRow, constEnc]

omit [Fintype F] [DecidableEq F] in
/-- With the true claim `v = 0`, the zero vectors pass at every `(λ, ρ)`. -/
theorem zeroRow_accepts (lam ρ : Unit → F) {Q : ℕ} (J : Fin Q → Fin (2 ^ 1)) :
    GroupsAccept (constEnc F) (zeroRow F ()) (claims1 F 0 ()).rw (claims1 F 0 ()).cw (claims1 F 0 ()).grp
      (claims1 F 0 ()).val (fun g _ _ => (zeroOMsg F).1 g) (fun _ _ => (zeroOMsg F).2) lam ρ J := by
  refine ⟨fun g _ => ?_, fun g _ k => ?_, fun k => ?_⟩
  · simp [zeroOMsg, groupWant, claims1]
  · simp [zeroOMsg, comb, zeroRow, constEnc]
  · simp [zeroOMsg, comb, zeroRow, constEnc]

end Witness

section HonestGF4

theorem two_le_card_GF4 : 2 ^ 1 ≤ Fintype.card GF4 := by rw [card_GF4]; norm_num

theorem card_omsg_le : Fintype.card (OMsg Unit Unit GF4) ≤ 256 := by
  simp only [OMsg, Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, card_GF4]
  norm_num

/-- **The witness opening at δ/3** over `GF(4)`: `(λ, ρ)` from two squeezes, one column query. -/
noncomputable def gfOpenThird : IOPComponent Unit (OMsg Unit Unit GF4) Dg :=
  openingThirdIOP 2 gf4Equiv (h := 1) (by norm_num) (dom2 GF4 two_le_card_GF4) (e := 0) (K := 0) (by norm_num)
    (constEnc GF4) (constEnc_injective GF4) (constEnc_range GF4 _) (claims1 GF4 0) (w0 := 2) (m := 1) (nQ := 1)
    (by norm_num) (by norm_num) (by norm_num) (lr2) (zeroRow GF4) (0, 0)

/-- **The witness opening at δ/2** over `GF(4)`, the same data. -/
noncomputable def gfOpenHalf : IOPComponent Unit (OMsg Unit Unit GF4) Dg :=
  openingHalfIOP 2 gf4Equiv (h := 1) (by norm_num) (dom2 GF4 two_le_card_GF4) (e := 0) (K := 0) (by norm_num)
    (constEnc GF4) (constEnc_injective GF4) (constEnc_range GF4 _) (claims1 GF4 0) (w0 := 2) (m := 1) (nQ := 1)
    (by norm_num) (by norm_num) (by norm_num) (lr2) (zeroRow GF4) (0, 0)

theorem gfOpen_good : gfOpenThird.lang () := (zeroRow_good_iff GF4 0).mpr rfl

theorem gfOpenThird_accepts (a b c : Dg) : gfOpenThird.accepts () [(zeroOMsg GF4, [a, b]), (zeroOMsg GF4, [c])] :=
  zeroRow_accepts GF4 _ _ _

theorem gfOpenHalf_accepts (a b c : Dg) : gfOpenHalf.accepts () [(zeroOMsg GF4, [a, b]), (zeroOMsg GF4, [c])] :=
  zeroRow_accepts GF4 _ _ _

/-- The zero-query prover of the fixture: the true statement `()` with two zero messages. -/
noncomputable def opProver : OC (ZK60.Exec.QB 64) Dg (Unit × List (OMsg Unit Unit GF4) × Unit) :=
  .ret ((), [zeroOMsg GF4, zeroOMsg GF4], ())

/-- **`IOPComponent.fs_sound` applied to the δ/2 opening** on the code's chain through `finCodec`. -/
theorem opening_fs_sound_fixture :
    prH (fun H => ¬ gfOpenHalf.lang (opProver.run H).1
        ∧ (finCodec Unit (OMsg Unit Unit GF4) (by simp) card_omsg_le).acceptsW gfOpenHalf.rounds gfOpenHalf.width
          gfOpenHalf.width_pos gfOpenHalf.hasMsg (zeroOMsg GF4) (fun x τ (_ : Unit) => gfOpenHalf.accepts x τ)
          bitChainDg H (opProver.run H).1 (opProver.run H).2.1 (opProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * openErr (Fintype.card GF4) (2 ^ 1) 2 (2 ^ 1) 0 1 2
        + ∑ i ∈ range gfOpenHalf.rounds, gfOpenHalf.err i
        + collBound (0 + ℓW gfOpenHalf.rounds gfOpenHalf.width + 1) Dg
        + collBound (0 + ℓW gfOpenHalf.rounds gfOpenHalf.width + 1 + 1) Dg :=
  gfOpenHalf.fs_sound _ (by decide) bitChainDg (zeroOMsg GF4) _ (fun _ _ => le_rfl) 0 opProver trivial

end HonestGF4

/-! ## False-claim fixtures over `GF(16)` -/

section FalseClaim

theorem two_le_card_GF16 : 2 ^ 1 ≤ Fintype.card GF16 := by rw [card_GF16]; norm_num

theorem card_omsg16_le : Fintype.card (OMsg Unit Unit GF16) ≤ 256 := by
  simp only [OMsg, Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, card_GF16]
  norm_num

/-- **The false-claim opening at δ/3** over `GF(16)`: the claimed value `1`, four column queries. -/
noncomputable def gfOpenThirdF : IOPComponent Unit (OMsg Unit Unit GF16) Dg :=
  openingThirdIOP 4 gf16Equiv (h := 1) (by norm_num) (dom2 GF16 two_le_card_GF16) (e := 0) (K := 0) (by norm_num)
    (constEnc GF16) (constEnc_injective GF16) (constEnc_range GF16 _) (claims1 GF16 1) (w0 := 2) (m := 1) (nQ := 4)
    (by norm_num) (by norm_num) (by norm_num) (lr2) (zeroRow GF16) (0, 0)

/-- **The false-claim opening at δ/2** over `GF(16)`, the same data. -/
noncomputable def gfOpenHalfF : IOPComponent Unit (OMsg Unit Unit GF16) Dg :=
  openingHalfIOP 4 gf16Equiv (h := 1) (by norm_num) (dom2 GF16 two_le_card_GF16) (e := 0) (K := 0) (by norm_num)
    (constEnc GF16) (constEnc_injective GF16) (constEnc_range GF16 _) (claims1 GF16 1) (w0 := 2) (m := 1) (nQ := 4)
    (by norm_num) (by norm_num) (by norm_num) (lr2) (zeroRow GF16) (0, 0)

/-- The claim is false: the zero row's claim is `0`, not `1`. -/
theorem gfOpenF_false : ¬ gfOpenThirdF.lang () := fun h => one_ne_zero ((zeroRow_good_iff GF16 1).mp h)

theorem gfOpenHalfF_false : ¬ gfOpenHalfF.lang () := fun h => one_ne_zero ((zeroRow_good_iff GF16 1).mp h)

/-- Both `(λ, ρ)` squeezes deriving `0` give `λ = 0`, whatever the draw order. -/
theorem lrCode_zero (d : Dg) (hd : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    (lrCode 4 gf16Equiv lr2 (vecOf (0, 0) 2 [d, d])).1 = fun _ => 0 := by
  funext c
  show fp2Field 4 (2 ^ 128) gf16Equiv (vecOf (0, 0) 2 [d, d] (lr2.symm (.inl c))) = 0
  have h : ∀ i : Fin 2, vecOf (0, 0) 2 [d, d] i = d := by
    intro i
    fin_cases i <;> rfl
  rw [h]
  exact hd

/-- **The cheat is accepted** when both `(λ, ρ)` digests derive `0` (any index digest): the batching weight `λ = 0`
kills the false claim, and the zero vectors pass. -/
theorem gfOpenThirdF_cheat (d c : Dg) (hd : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    gfOpenThirdF.accepts () [(zeroOMsg GF16, [d, d]), (zeroOMsg GF16, [c])] := by
  show GroupsAccept (constEnc GF16) (zeroRow GF16 ()) (claims1 GF16 1 ()).rw (claims1 GF16 1 ()).cw
    (claims1 GF16 1 ()).grp (claims1 GF16 1 ()).val (fun g _ _ => (zeroOMsg GF16).1 g) (fun _ _ => (zeroOMsg GF16).2)
    (lrCode 4 gf16Equiv lr2 (vecOf (0, 0) 2 [d, d])).1 (lrCode 4 gf16Equiv lr2 (vecOf (0, 0) 2 [d, d])).2
    (idxCode 1 (by norm_num : 4 ≤ 1 * 4) (vecOf (0, 0) 1 [c]))
  rw [lrCode_zero d hd]
  exact zeroRow_accepts_lam0 GF16 1 _ _

theorem gfOpenHalfF_cheat (d c : Dg) (hd : fp2Field 4 (2 ^ 128) gf16Equiv d = 0) :
    gfOpenHalfF.accepts () [(zeroOMsg GF16, [d, d]), (zeroOMsg GF16, [c])] :=
  gfOpenThirdF_cheat d c hd

/-- The cheating prover: the false statement `()` with two zero messages. -/
noncomputable def opCheatProver16 : OC (ZK60.Exec.QB 64) Dg (Unit × List (OMsg Unit Unit GF16) × Unit) :=
  .ret ((), [zeroOMsg GF16, zeroOMsg GF16], ())

/-- **`IOPComponent.fs_sound` applied to the false claim, δ/3.** -/
theorem opening_third_fs_sound_false :
    prH (fun H => ¬ gfOpenThirdF.lang (opCheatProver16.run H).1
        ∧ (finCodec Unit (OMsg Unit Unit GF16) (by simp) card_omsg16_le).acceptsW gfOpenThirdF.rounds
          gfOpenThirdF.width gfOpenThirdF.width_pos gfOpenThirdF.hasMsg (zeroOMsg GF16)
          (fun x τ (_ : Unit) => gfOpenThirdF.accepts x τ) bitChainDg H (opCheatProver16.run H).1
          (opCheatProver16.run H).2.1 (opCheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * openErr (Fintype.card GF16) (0 + 1) 2 (2 ^ 1) 0 4 4
        + ∑ i ∈ range gfOpenThirdF.rounds, gfOpenThirdF.err i
        + collBound (0 + ℓW gfOpenThirdF.rounds gfOpenThirdF.width + 1) Dg
        + collBound (0 + ℓW gfOpenThirdF.rounds gfOpenThirdF.width + 1 + 1) Dg :=
  gfOpenThirdF.fs_sound _ (by decide) bitChainDg (zeroOMsg GF16) _ (fun _ _ => le_rfl) 0 opCheatProver16 trivial

/-- **`IOPComponent.fs_sound` applied to the false claim, δ/2.** -/
theorem opening_half_fs_sound_false :
    prH (fun H => ¬ gfOpenHalfF.lang (opCheatProver16.run H).1
        ∧ (finCodec Unit (OMsg Unit Unit GF16) (by simp) card_omsg16_le).acceptsW gfOpenHalfF.rounds
          gfOpenHalfF.width gfOpenHalfF.width_pos gfOpenHalfF.hasMsg (zeroOMsg GF16)
          (fun x τ (_ : Unit) => gfOpenHalfF.accepts x τ) bitChainDg H (opCheatProver16.run H).1
          (opCheatProver16.run H).2.1 (opCheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * openErr (Fintype.card GF16) (2 ^ 1) 2 (2 ^ 1) 0 4 4
        + ∑ i ∈ range gfOpenHalfF.rounds, gfOpenHalfF.err i
        + collBound (0 + ℓW gfOpenHalfF.rounds gfOpenHalfF.width + 1) Dg
        + collBound (0 + ℓW gfOpenHalfF.rounds gfOpenHalfF.width + 1 + 1) Dg :=
  gfOpenHalfF.fs_sound _ (by decide) bitChainDg (zeroOMsg GF16) _ (fun _ _ => le_rfl) 0 opCheatProver16 trivial

/-- The column-test term at two columns, `e = 0`, four queries: `(1/2)^4 = 1/16`. -/
theorem colTerm16_le : (((2 ^ 1 - (0 + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 1 : ℕ) : ℝ≥0∞)) ^ 4 ≤ ((1 : ℕ) : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
  rw [natCast_div_pow]
  exact le_of_eq (by norm_num)

/-- `openErr` over `GF(16)` at two columns, `e = 0`, four queries, `A` agreement count with `2A ≤ s`: at most
`s/16`. -/
theorem openErr16_le (A s : ℕ) (hA : 2 * A ≤ s) (hs : 1 ≤ s) :
    openErr (Fintype.card GF16) A 2 (2 ^ 1) 0 4 4 ≤ (s : ℝ≥0∞) / ((16 : ℕ) : ℝ≥0∞) := by
  unfold openErr
  refine max_le ?_ (colTerm16_le.trans (natCast_div_le_div (by norm_num) (by norm_num) (by omega)))
  rw [card_GF16]
  exact (frac_bias_le A 16 (by norm_num) (by norm_num)).trans
    (natCast_div_le_div (by norm_num) (by norm_num) (by omega))

/-- **The δ/3 bound is below `1`**: two rounds at `max(2/16, 1/16)`. -/
theorem opening_third_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * openErr (Fintype.card GF16) (0 + 1) 2 (2 ^ 1) 0 4 4
        + ∑ i ∈ range gfOpenThirdF.rounds, gfOpenThirdF.err i
        + collBound (0 + ℓW gfOpenThirdF.rounds gfOpenThirdF.width + 1) Dg
        + collBound (0 + ℓW gfOpenThirdF.rounds gfOpenThirdF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (2 + 2) (by
    show ∑ _i ∈ range 2, openErr (Fintype.card GF16) (0 + 1) 2 (2 ^ 1) 0 4 4 ≤ _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_add, ← ENNReal.div_add_div_same]
    exact add_le_add (openErr16_le (0 + 1) 2 (by norm_num) (by norm_num))
      (openErr16_le (0 + 1) 2 (by norm_num) (by norm_num))) (by norm_num) (by decide)

/-- **The δ/2 bound is below `1`**: two rounds at `max(4/16, 1/16)`. -/
theorem opening_half_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * openErr (Fintype.card GF16) (2 ^ 1) 2 (2 ^ 1) 0 4 4
        + ∑ i ∈ range gfOpenHalfF.rounds, gfOpenHalfF.err i
        + collBound (0 + ℓW gfOpenHalfF.rounds gfOpenHalfF.width + 1) Dg
        + collBound (0 + ℓW gfOpenHalfF.rounds gfOpenHalfF.width + 1 + 1) Dg < 1 :=
  fs_bound_lt_one (4 + 4) (by
    show ∑ _i ∈ range 2, openErr (Fintype.card GF16) (2 ^ 1) 2 (2 ^ 1) 0 4 4 ≤ _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_add, ← ENNReal.div_add_div_same]
    exact add_le_add (openErr16_le (2 ^ 1) 4 (by norm_num) (by norm_num))
      (openErr16_le (2 ^ 1) 4 (by norm_num) (by norm_num))) (by norm_num) (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Opening

/-- **Premises and honest acceptance of the two opening instances**: the fixture is the three challenge digests; the
premises are the true claims (`GroupsGood`: the zero row is a codeword and its claim `0` holds of the decoded
message); honest acceptance: both verifiers accept the honest transcript (zero vectors) at those digests. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dg × Dg × Dg
  premises _ := gfOpenThird.lang () ∧ gfOpenHalf.lang ()
  honestAccepts dd := gfOpenThird.accepts () [(zeroOMsg GF4, [dd.1, dd.2.1]), (zeroOMsg GF4, [dd.2.2])]
    ∧ gfOpenHalf.accepts () [(zeroOMsg GF4, [dd.1, dd.2.1]), (zeroOMsg GF4, [dd.2.2])]

/-- The digests all `(0, 0)`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨((0, 0), (0, 0), (0, 0)), ⟨gfOpen_good, gfOpen_good⟩, gfOpenThird_accepts _ _ _, gfOpenHalf_accepts _ _ _⟩

end Opening

end ZK60.Lib
