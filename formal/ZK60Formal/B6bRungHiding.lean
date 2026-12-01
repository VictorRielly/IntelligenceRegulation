/-
D63 for profile J (`w16b6j-dev-v1`), lane J3 (the B6b tower's zero knowledge), MILESTONE 1: the pad-hiding lemma for
ONE rung of the tower, generic in the rung's width, pads and checks, instantiated at the /2 block tower's W2, W3 and
BASE (`B6bTowerGeom.lean`) and at J's own W2, W3 and BASE (`JGeom.lean`). The first rung is NOT modelled (D89 may
change it).

Read 2026-12-01 at head 6f67592c5 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `wide/row_fold/native.rs:237-277` (`Shape::new`: `checks ≤ pads ≤ width`, `width + pads + 2 ≤ 2^code_log`, width a
  power of two), `:278-285` (`physical_rows`), `:428-457` (`prepare_coeffs`: "coset-scaled coefficients of
  `D(z) + (z^n − 1)P(z)` before forward NTT"), `:459-520` (`Oracle::commit_with`: `coset_powers(GENERATOR, size)`,
  the forward NTT of every physical row, salted leaves), `:175-195` (`Coins`: `base` is rejection-sampled uniform,
  `extension` is two independent `base` draws), `:751-779` (`commit_switch_with`: a W2/W3/W4 physical row is one lane
  of an `Fp2` row of `switch::OracleWitness`, its pads that row's own pads; the trailing U row of W2/W3 takes the
  fresh `mask` words, its pads `mask[prefix..]`);
* `wide/row_fold/switch.rs:150-205` (`pack`: every fresh RS pad of every next-rung row is a separate `uniform()` draw,
  `coins.extension()` at `native/tower.rs:125-131`), `:208-222` (`OracleWitness::row`: each row its own pad range);
* `wide/row_fold/native/tower.rs:69-72` (`Transition::positions`: `challenge_indices(source.checks,
  source.domain())`), `:136-146` (the source oracle of a transition opened at exactly those positions, every physical
  row), `:156-232` (`replay`), `:258-262`/`:353-405` (`BaseProof`, `prove_base`: `dm`, `dp` fresh, `mask_target =
  dot(weights, dm)`, `message_response = dm + λ·message`, `pad_response = dp + λ·pads`, data and mask columns at
  `base_positions`), `:407-449` (`verify_base`), `:677-697` (each oracle W2, W3, W4 is opened exactly once);
* `wide/row_fold.rs:893-922` (`generator_at`: `message(z) + (z^n − 1)·pads(z)` at `z = 7·ω^index`);
* `zkp-core/src/transcript.rs:154-168` (`challenge_indices`: `n` draws in `[0, bound)`, WITH replacement);
* `zkp-core/src/pcs.rs:676-685` (`coset_powers`: asserts `h^N ≠ 1`); `zkp-core/src/field.rs:10-16` (Goldilocks,
  `GENERATOR = 7`).
The toy joint-view rank test of commit e6a9e61a1 (`results/zk60_claude_size_20261129/b6b_joint_view_toy.py`) checked
the same layout numerically: hiding at `t2 = q2` (checks = pads), a leak at `t2 = q2 + 1` (configurations `N-t2`,
`N-q1`), and a leak at BASE without its independent mask (`N-noBASEmask`).

What is proved:
* `codeCoeffs`, `sum_codeCoeffs_mul_pow`, `codeword_eq`: the code's layout. `prepare_coeffs` puts `D_i − P_i` at
  `i < pads`, `D_i` up to `width`, `P_l` at `width + l`; after the coset scaling and a natural-order forward NTT the
  word at index `j` is `rungEval D P (h·ω^j)`, the coefficient-form value `D(z) + (z^n − 1)P(z)` that `generator_at`
  also computes. (The model adds the three pieces; the Rust assigns the last one, which is the same because
  `pads ≤ width`, a `Shape::new` refusal.)
* `exists_pad_absorb`: the core. At `q ≤ Q` samples (repeats allowed) of distinct points outside the `n`-th roots of
  unity, ANY message difference `E` is matched at every sampled point by `(z^n − 1)·g(z)` for some pad vector `g`.
* `rungColumns_shift`, `rungColumns_law_eq`, `rungColumns_joint_law_eq`: **one rung's opened columns** (every
  physical row, each with its own independent uniform pads) are a coin shift of the columns for any other messages, so
  their law is the same for every message family, also jointly with any part of the view computed from other coins.
  This is a W2 or W3 rung's opening at its outgoing transition (data rows and the trailing U row alike), and W4's
  data columns.
* `baseView_shift`, `baseView_law_eq`, `baseView_joint_law_eq`: **BASE's whole opening** (`mask_target`,
  `message_response`, `pad_response`, the data columns, the mask columns): its law over W4's pads and the independent
  mask `(dm, dp)` depends on W4's message ONLY through the claimed value `Σ w_i·D_i` (`batch.target`), for any `λ`
  (zero included, the /2 draw policy). The coin shift: `dm` absorbs `λ·(D − D')` (the weights see no change because
  the claimed values agree), W4's pads absorb `D − D'` at the opened points, and `dp` absorbs `λ` times that pad
  shift; the mask columns then do not move.
* `coset_*` forms on the protocol's domain `h·⟨ω_N⟩`, and the instances `blockW2_columns_law_eq`,
  `blockW3_columns_law_eq`, `blockBase_view_law_eq`, `jointW2_columns_law_eq`, `jointW3_columns_law_eq`,
  `jointBase_view_law_eq`, with the side conditions `checks ≤ pads`, `width ∣ 2^code_log`,
  `width + pads ≤ 2^code_log`, `pads ≤ width` checked by `decide` (`Rung.hidingOk`, `blockTowerV2_hidingOk`,
  `jointTower_hidingOk`).

Modelling choices and limits (what milestone 1 does NOT cover, the rest of J3):
* The field is generic. At the code, a physical row is one base-field lane of an `Fp2` row; the statements here are
  over any field `F`, so they hold over `Fp2` with points `7·ω^j ∈ Fp` (a uniform `Fp2` pad is two uniform lanes,
  `Hiding.fp2_uniform`), and equally lane by lane over `Fp`.
* The challenges (sampled positions `s`, `λ`) are fixed parameters: interactive, no Fiat–Shamir.
* The salted Merkle layer (roots, paths, salts) is separate (`HidingMerkle.lean`).
* ONE rung at a time: the rung's pads are assumed independent of the rest of the view. In the tower they are NOT
  used only here: a W2/W3 rung's pads (folded) and its U row are carried into the next rung's data (`switch.rs`
  `pack`, `tower.rs:125-131`). The composition across rungs (the carried pads, the masked fold rounds that U hides,
  the code-switch generator claims and the BAT targets, then the opening's view as a function of its claimed values
  only) is J3's next milestones.
* The NTT is modelled as the natural-order DFT `Σ_i c_i ω^{ij}`; that the Rust's forward NTT is this map is what
  `generator_at` (which the verifier compares with the opened BASE word at the same index) presupposes.

KILL line (plan §4): no view coordinate of one rung was found that the rung's pads or BASE's mask cannot absorb.
-/
import ZK60Formal.HidingM
import ZK60Formal.HidingSumcheckJoint
import ZK60Formal.JGeom

namespace ZK60.B6b

open scoped ENNReal
open ZK60.Hiding

section Code

variable {F : Type} [Field F]

/-! ## The coefficient-form code of a rung -/

/-- The coefficient-form value of one physical row at a point `z`: `D(z) + (z^n − 1)·P(z)`, with the message `D`
(`n = width` coefficients) and the row's own RS pads `P` (`Q = pads` coefficients). This is `generator_at`
(`wide/row_fold.rs:893-922`). -/
def rungEval {n Q : ℕ} (D : Fin n → F) (P : Fin Q → F) (z : F) : F :=
  ∑ i : Fin n, D i * z ^ (i : ℕ) + (z ^ n - 1) * ∑ l : Fin Q, P l * z ^ (l : ℕ)

/-- The coefficient vector `prepare_coeffs` builds (`native.rs:428-457`), before the coset scaling: the message in
the first `n` positions, minus the pads in the first `Q`, plus the pads at `n, …, n + Q − 1`, zero beyond. -/
def codeCoeffs {n Q N : ℕ} (D : Fin n → F) (P : Fin Q → F) (i : Fin N) : F :=
  ((if h : (i : ℕ) < n then D ⟨i, h⟩ else 0) - (if h : (i : ℕ) < Q then P ⟨i, h⟩ else 0))
    + (if h : n ≤ (i : ℕ) ∧ (i : ℕ) < n + Q then P ⟨(i : ℕ) - n, by omega⟩ else 0)

/-- The coset-scaled forward NTT of a coefficient vector at index `j`: `Σ_i (c_i·h^i)·ω^{i·j}`
(`coset_powers`, then `forward_rows`). -/
def codeword {N : ℕ} (h ω : F) (c : Fin N → F) (j : ℕ) : F :=
  ∑ i : Fin N, (c i * h ^ (i : ℕ)) * ω ^ ((i : ℕ) * j)

/-- A vector over the first `n` positions, extended by zeros, against the powers of `z`. -/
theorem sum_prefix_mul_pow {n N : ℕ} (hn : n ≤ N) (D : Fin n → F) (z : F) :
    ∑ i : Fin N, (if h : (i : ℕ) < n then D ⟨i, h⟩ else 0) * z ^ (i : ℕ) = ∑ i : Fin n, D i * z ^ (i : ℕ) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
  · intro i hi
    have hin : ¬ ((i : ℕ) < n) := by
      intro h
      exact hi ⟨⟨i, h⟩, Fin.ext (by simp)⟩
    simp [hin]
  · intro i
    simp [i.isLt]

/-- A vector placed at positions `n, …, n + Q − 1`, against the powers of `z`: `z^n` times its own polynomial. -/
theorem sum_shifted_mul_pow {n Q N : ℕ} (hnQ : n + Q ≤ N) (P : Fin Q → F) (z : F) :
    ∑ i : Fin N, (if h : n ≤ (i : ℕ) ∧ (i : ℕ) < n + Q then P ⟨(i : ℕ) - n, by omega⟩ else 0) * z ^ (i : ℕ)
      = z ^ n * ∑ l : Fin Q, P l * z ^ (l : ℕ) := by
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun l : Fin Q => (⟨n + l, by omega⟩ : Fin N)) ?_ _ _ ?_ ?_
  · intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  · intro i hi
    have hin : ¬ (n ≤ (i : ℕ) ∧ (i : ℕ) < n + Q) := by
      rintro ⟨h1, h2⟩
      exact hi ⟨⟨(i : ℕ) - n, by omega⟩, Fin.ext (by simp; omega)⟩
    simp [hin]
  · intro l
    have hl : n ≤ n + (l : ℕ) ∧ n + (l : ℕ) < n + Q := ⟨by omega, by omega⟩
    simp only [hl, and_self, dite_true]
    have he : (⟨n + (l : ℕ) - n, by omega⟩ : Fin Q) = l := Fin.ext (by simp)
    rw [he, pow_add]
    ring

/-- **The layout is the coefficient form.** For `n + Q ≤ N` (the `Shape::new` refusal), the polynomial with
`prepare_coeffs`' coefficients takes the value `D(z) + (z^n − 1)P(z)` at every `z`. -/
theorem sum_codeCoeffs_mul_pow {n Q N : ℕ} (hnQ : n + Q ≤ N) (D : Fin n → F) (P : Fin Q → F) (z : F) :
    ∑ i : Fin N, codeCoeffs D P i * z ^ (i : ℕ) = rungEval D P z := by
  have hn : n ≤ N := by omega
  have hQ : Q ≤ N := by omega
  simp only [codeCoeffs, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_prefix_mul_pow hn D z, sum_prefix_mul_pow hQ P z, sum_shifted_mul_pow hnQ P z, rungEval]
  ring

/-- **The encoded word at index `j` is the coefficient-form value at the coset point `h·ω^j`**, the point
`generator_at` uses for the same index. -/
theorem codeword_eq {n Q N : ℕ} (hnQ : n + Q ≤ N) (h ω : F) (D : Fin n → F) (P : Fin Q → F) (j : ℕ) :
    codeword h ω (codeCoeffs (N := N) D P) j = rungEval D P (h * ω ^ j) := by
  rw [← sum_codeCoeffs_mul_pow hnQ D P (h * ω ^ j), codeword]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_pow, ← pow_mul, mul_comm j (i : ℕ)]
  ring

/-! ## The core: pads absorb any message difference at the opened points -/

variable {n Q N q : ℕ}

/-- The coefficient-form value is additive in (message, pads). -/
theorem rungEval_add (D D' : Fin n → F) (P P' : Fin Q → F) (z : F) :
    rungEval (D + D') (P + P') z = rungEval D P z + rungEval D' P' z := by
  simp only [rungEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- And homogeneous. -/
theorem rungEval_smul (c : F) (D : Fin n → F) (P : Fin Q → F) (z : F) :
    rungEval (c • D) (c • P) z = c * rungEval D P z := by
  simp only [rungEval, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- **The pad-absorption lemma.** Let the evaluation domain have distinct points `X j` outside the `n`-th roots of
unity (`X j ^ n ≠ 1`), and let the verifier sample `q ≤ Q` indices `s`, repeats allowed. Then for every message
difference `E` there is a pad vector `g` of `Q` coefficients with `E(x) = (x^n − 1)·g(x)` at every sampled point. -/
theorem exists_pad_absorb (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X) (hz : ∀ j, X j ^ n - 1 ≠ 0)
    (s : Fin q → Fin N) (E : Fin n → F) :
    ∃ g : Fin Q → F, ∀ t, ∑ i : Fin n, E i * X (s t) ^ (i : ℕ)
      = (X (s t) ^ n - 1) * ∑ l : Fin Q, g l * X (s t) ^ (l : ℕ) := by
  have hcard : (Finset.univ.image s).card ≤ Q := card_image_le_of_le s hq
  have hinj : Function.Injective (X ∘ distinctPoints s) := hX.comp (distinctPoints_injective s)
  have hz' : ∀ j, ((fun j => X j ^ n - 1) ∘ distinctPoints s) j ≠ 0 := fun j => hz _
  obtain ⟨g, hg⟩ := padBlock_surjective (Q := Q) hcard (X ∘ distinctPoints s)
    ((fun j => X j ^ n - 1) ∘ distinctPoints s) hinj hz'
    (fun j => ∑ i : Fin n, E i * (X ∘ distinctPoints s) j ^ (i : ℕ))
  refine ⟨g, fun t => ?_⟩
  have h1 := congrFun hg (distinctIndex s t)
  rw [padBlock_mulVec] at h1
  simp only [Function.comp_apply, distinctPoints_index] at h1
  exact h1.symm

/-- A pad shift that matches a message difference at a point moves the value there exactly: if
`(D − D')(x) = (x^n − 1)·g(x)` then `rungEval D P x = rungEval D' (P + g) x` for every pad vector `P`, and the
difference row `rungEval (D − D') (−g)` vanishes at `x`. -/
theorem rungEval_diff_eq_zero (D D' : Fin n → F) (g : Fin Q → F) (x : F)
    (h0 : ∑ i : Fin n, (D - D') i * x ^ (i : ℕ) = (x ^ n - 1) * ∑ l : Fin Q, g l * x ^ (l : ℕ)) :
    rungEval (D - D') (-g) x = 0 := by
  simp only [rungEval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [h0]
  ring

theorem rungEval_shift_of (D D' : Fin n → F) (g : Fin Q → F) (x : F)
    (h0 : ∑ i : Fin n, (D - D') i * x ^ (i : ℕ) = (x ^ n - 1) * ∑ l : Fin Q, g l * x ^ (l : ℕ)) (P : Fin Q → F) :
    rungEval D P x = rungEval D' (P + g) x := by
  have e1 : D' + (D - D') = D := by abel
  have e2 : P + g + -g = P := by abel
  calc rungEval D P x = rungEval (D' + (D - D')) (P + g + -g) x := by rw [e1, e2]
    _ = rungEval D' (P + g) x + rungEval (D - D') (-g) x := rungEval_add _ _ _ _ _
    _ = rungEval D' (P + g) x := by rw [rungEval_diff_eq_zero D D' g x h0, add_zero]

/-! ## One rung's opened columns -/

variable {r : ℕ}

/-- The opened columns of one rung: physical row `i` (message `D i`, its own pads `P i`) at the sampled indices `s`
of the evaluation domain `X`. At a W2/W3 rung these are the columns opened at its outgoing transition
(`tower.rs:136-146`, every physical row: the data lanes and the trailing U row); at BASE, W4's data columns. -/
def rungColumns (X : Fin N → F) (D : Fin r → Fin n → F) (s : Fin q → Fin N) (P : Fin r → Fin Q → F) :
    Fin r → Fin q → F :=
  fun i t => rungEval (D i) (P i) (X (s t))

/-- **The coin shift for one rung's columns.** For any two message families `D`, `D'` there is one pad shift `Δ`
with `columns(D, P) = columns(D', P + Δ)` for every pad family `P`. -/
theorem rungColumns_shift (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X) (hz : ∀ j, X j ^ n - 1 ≠ 0)
    (s : Fin q → Fin N) (D D' : Fin r → Fin n → F) :
    ∃ Δ : Fin r → Fin Q → F, ∀ P, rungColumns X D s P = rungColumns X D' s (P + Δ) := by
  choose Δ hΔ using fun i => exists_pad_absorb hq X hX hz s (D i - D' i)
  refine ⟨Δ, fun P => ?_⟩
  funext i t
  exact rungEval_shift_of (D i) (D' i) (Δ i) (X (s t)) (hΔ i t) (P i)

/-- **One rung's opened columns hide its messages.** Over independent uniform pads (one pad vector per physical row,
`Q ≥ q` coefficients each), the law of all the opened column entries is the same for any two message families. -/
theorem rungColumns_law_eq [Fintype F] (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X)
    (hz : ∀ j, X j ^ n - 1 ≠ 0) (s : Fin q → Fin N) (D D' : Fin r → Fin n → F) :
    (PMF.uniformOfFintype (Fin r → Fin Q → F)).map (rungColumns X D s)
      = (PMF.uniformOfFintype (Fin r → Fin Q → F)).map (rungColumns X D' s) := by
  obtain ⟨Δ, hΔ⟩ := rungColumns_shift hq X hX hz s D D'
  have hfun : rungColumns X D s = (rungColumns X D' s) ∘ (fun P => P + Δ) := funext hΔ
  rw [hfun, ← PMF.map_comp, map_uniform_add_right]

/-- **The joint form, for composition.** Let `ω` be other coins of the proof, independent of this rung's pads, `Y ω`
the rest of the view, `D ω` the rung's messages, and `D'` any messages a simulator computes from the rest of the view.
Then `(Y ω, columns(D ω))` and `(Y ω, columns(D' (Y ω)))` have the same joint law. -/
theorem rungColumns_joint_law_eq [Fintype F] (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X)
    (hz : ∀ j, X j ^ n - 1 ≠ 0) (s : Fin q → Fin N) {Ω β : Type} [Fintype Ω] [Nonempty Ω] (Y : Ω → β)
    (D : Ω → Fin r → Fin n → F) (D' : β → Fin r → Fin n → F) :
    (PMF.uniformOfFintype (Ω × (Fin r → Fin Q → F))).map (fun p => (Y p.1, rungColumns X (D p.1) s p.2))
      = (PMF.uniformOfFintype (Ω × (Fin r → Fin Q → F))).map
          (fun p => (Y p.1, rungColumns X (D' (Y p.1)) s p.2)) := by
  choose Δ hΔ using fun ω => rungColumns_shift hq X hX hz s (D ω) (D' (Y ω))
  have hfun : (fun p : Ω × (Fin r → Fin Q → F) => (Y p.1, rungColumns X (D p.1) s p.2))
      = (fun p : Ω × (Fin r → Fin Q → F) => (Y p.1, rungColumns X (D' (Y p.1)) s p.2))
        ∘ (fun p => (p.1, p.2 + Δ p.1)) := by
    funext p
    simp only [Function.comp_apply, hΔ]
  rw [hfun, ← PMF.map_comp, map_uniform_shift_snd]

/-! ## BASE: W4's row against its independent mask -/

/-- BASE's coins: the independent mask's message `dm` and pads `dp` (`prove_base`, `tower.rs:367-368`), and W4's
own RS pads `P` (drawn by `switch::pack`). -/
abbrev BaseCoins (F : Type) (n Q : ℕ) := (Fin n → F) × (Fin Q → F) × (Fin Q → F)

/-- BASE's opening (`BaseProof`, `tower.rs:258-268`) without its Merkle layer: `mask_target = Σ w_i·dm_i`,
`message_response = dm + λ·D`, `pad_response = dp + λ·P`, W4's data column and the mask's column at every sampled
index (`base_positions`: `checks` draws with replacement on W4's domain). `w` are the verifier's weights
(`batch.weights`) and `D` W4's one data row. -/
def baseView (X : Fin N → F) (s : Fin q → Fin N) (w : Fin n → F) (lam : F) (D : Fin n → F)
    (c : BaseCoins F n Q) : F × (Fin n → F) × (Fin Q → F) × (Fin q → F) × (Fin q → F) :=
  (∑ i, w i * c.1 i, c.1 + lam • D, c.2.1 + lam • c.2.2,
    fun t => rungEval D c.2.2 (X (s t)), fun t => rungEval c.1 c.2.1 (X (s t)))

/-- **The coin shift at BASE.** If two W4 messages have the same claimed value `Σ w_i·D_i` (`batch.target`), there is
one coin shift `Δ` with `baseView(D, c) = baseView(D', c + Δ)` for all coins, for every `λ` (zero included). -/
theorem baseView_shift (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X) (hz : ∀ j, X j ^ n - 1 ≠ 0)
    (s : Fin q → Fin N) (w : Fin n → F) (lam : F) (D D' : Fin n → F)
    (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    ∃ Δ : BaseCoins F n Q, ∀ c, baseView X s w lam D c = baseView X s w lam D' (c + Δ) := by
  obtain ⟨g, hg⟩ := exists_pad_absorb hq X hX hz s (D - D')
  refine ⟨(lam • (D - D'), -(lam • g), g), fun c => ?_⟩
  obtain ⟨dm, dp, P⟩ := c
  simp only [baseView, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the mask target: the weights see no change, because the claimed values agree
    have e : ∀ i, w i * (dm + lam • (D - D')) i = w i * dm i + lam * (w i * D i) - lam * (w i * D' i) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hD]
    ring
  · -- the message response: `dm` absorbs `λ·(D − D')`
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · -- the pad response: `dp` absorbs `λ` times W4's pad shift
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · -- W4's data columns: its pads absorb `D − D'` at the opened points
    funext t
    exact rungEval_shift_of D D' g (X (s t)) (hg t) P
  · -- the mask columns do not move: the shift is `λ` times a row that vanishes at the opened points
    funext t
    rw [show -(lam • g) = lam • -g from (smul_neg lam g).symm, rungEval_add, rungEval_smul,
      rungEval_diff_eq_zero D D' g (X (s t)) (hg t), mul_zero, add_zero]

/-- **BASE's opening depends on W4's message only through the claimed value.** Over independent uniform `dm`, `dp`
and W4 pads, the law of BASE's whole opening (without its Merkle layer) is the same for any two W4 messages with the
same `Σ w_i·D_i`, for every `λ`. -/
theorem baseView_law_eq [Fintype F] (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X)
    (hz : ∀ j, X j ^ n - 1 ≠ 0) (s : Fin q → Fin N) (w : Fin n → F) (lam : F) (D D' : Fin n → F)
    (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    (PMF.uniformOfFintype (BaseCoins F n Q)).map (baseView X s w lam D)
      = (PMF.uniformOfFintype (BaseCoins F n Q)).map (baseView X s w lam D') := by
  obtain ⟨Δ, hΔ⟩ := baseView_shift hq X hX hz s w lam D D' hD
  have hfun : baseView X s w lam D = (baseView X s w lam D') ∘ (fun c => c + Δ) := funext hΔ
  rw [hfun, ← PMF.map_comp, map_uniform_add_right]

/-- **The joint form at BASE.** With other coins `ω` independent of BASE's coins, the rest of the view `Y ω`, W4's
message `D ω` and any message `D'` a simulator computes from the rest of the view with the same claimed value,
`(Y ω, BASE's view at D ω)` and `(Y ω, BASE's view at D' (Y ω))` have the same joint law. -/
theorem baseView_joint_law_eq [Fintype F] (hq : q ≤ Q) (X : Fin N → F) (hX : Function.Injective X)
    (hz : ∀ j, X j ^ n - 1 ≠ 0) (s : Fin q → Fin N) (w : Fin n → F) (lam : F) {Ω β : Type} [Fintype Ω]
    [Nonempty Ω] (Y : Ω → β) (D : Ω → Fin n → F) (D' : β → Fin n → F)
    (hD : ∀ ω, ∑ i, w i * D ω i = ∑ i, w i * D' (Y ω) i) :
    (PMF.uniformOfFintype (Ω × BaseCoins F n Q)).map (fun p => (Y p.1, baseView X s w lam (D p.1) p.2))
      = (PMF.uniformOfFintype (Ω × BaseCoins F n Q)).map
          (fun p => (Y p.1, baseView X s w lam (D' (Y p.1)) p.2)) := by
  choose Δ hΔ using fun ω => baseView_shift hq X hX hz s w lam (D ω) (D' (Y ω)) (hD ω)
  have hfun : (fun p : Ω × BaseCoins F n Q => (Y p.1, baseView X s w lam (D p.1) p.2))
      = (fun p : Ω × BaseCoins F n Q => (Y p.1, baseView X s w lam (D' (Y p.1)) p.2))
        ∘ (fun p => (p.1, p.2 + Δ p.1)) := by
    funext p
    simp only [Function.comp_apply, hΔ]
  rw [hfun, ← PMF.map_comp, map_uniform_shift_snd]

/-! ## On the protocol's domain `h·⟨ω_N⟩` -/

/-- The coset points: distinct, and outside the `n`-th roots of unity when `n ∣ N`, `h ≠ 0`, `h^N ≠ 1` (the
assertion of `coset_powers`, `h = 7`) and `ω` has order exactly `N` (`two_adic_root(code_log)`). -/
theorem coset_hyps (hn : n ∣ N) (h ω : F) (hh0 : h ≠ 0) (hh : h ^ N ≠ 1) (hω : IsPrimitiveRoot ω N) :
    Function.Injective (fun j : Fin N => h * ω ^ (j : ℕ)) ∧ ∀ j : Fin N, (h * ω ^ (j : ℕ)) ^ n - 1 ≠ 0 :=
  ⟨coset_points_injective h ω hh0 hω, fun j => coset_zn_ne_zero hn h ω hω.pow_eq_one hh j⟩

/-- `rungColumns_law_eq` on the coset. -/
theorem coset_rungColumns_law_eq [Fintype F] (hq : q ≤ Q) (hn : n ∣ N) (h ω : F) (hh0 : h ≠ 0) (hh : h ^ N ≠ 1)
    (hω : IsPrimitiveRoot ω N) (s : Fin q → Fin N) (D D' : Fin r → Fin n → F) :
    (PMF.uniformOfFintype (Fin r → Fin Q → F)).map (rungColumns (fun j : Fin N => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin Q → F)).map (rungColumns (fun j : Fin N => h * ω ^ (j : ℕ)) D' s) :=
  rungColumns_law_eq hq _ (coset_hyps hn h ω hh0 hh hω).1 (coset_hyps hn h ω hh0 hh hω).2 s D D'

/-- `baseView_law_eq` on the coset. -/
theorem coset_baseView_law_eq [Fintype F] (hq : q ≤ Q) (hn : n ∣ N) (h ω : F) (hh0 : h ≠ 0) (hh : h ^ N ≠ 1)
    (hω : IsPrimitiveRoot ω N) (s : Fin q → Fin N) (w : Fin n → F) (lam : F) (D D' : Fin n → F)
    (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    (PMF.uniformOfFintype (BaseCoins F n Q)).map (baseView (fun j : Fin N => h * ω ^ (j : ℕ)) s w lam D)
      = (PMF.uniformOfFintype (BaseCoins F n Q)).map (baseView (fun j : Fin N => h * ω ^ (j : ℕ)) s w lam D') :=
  baseView_law_eq hq _ (coset_hyps hn h ω hh0 hh hω).1 (coset_hyps hn h ω hh0 hh hω).2 s w lam D D' hD

end Code

/-! ## A rung's side conditions, generic in `TowerGeom`, and the installed instances -/

/-- The side conditions of the one-rung lemmas, as the `Shape::new` checks state them (`native.rs:237-277`):
`checks ≤ pads` (at most `pads` distinct opened points), `pads ≤ width` (the layout), `width + pads ≤ 2^code_log`
(the coefficient vector fits the domain), and `width ∣ 2^code_log` (the coset avoids the `width`-th roots of unity;
the Rust has both as powers of two). -/
def Rung.hidingOk (g : Rung) : Bool :=
  g.checks ≤ g.pads && g.pads ≤ g.width && g.width + g.pads ≤ 2 ^ g.codeLog && 2 ^ g.codeLog % g.width == 0

/-- Every rung after the first (the code-switched rungs and BASE) meets the side conditions. The first rung is left
out on purpose (D89). -/
def TowerGeom.hidingOk (g : TowerGeom) : Bool := (g.mids ++ [g.base]).all Rung.hidingOk

theorem Rung.hidingOk_iff (g : Rung) :
    g.hidingOk = true ↔
      g.checks ≤ g.pads ∧ g.pads ≤ g.width ∧ g.width + g.pads ≤ 2 ^ g.codeLog ∧ g.width ∣ 2 ^ g.codeLog := by
  simp [Rung.hidingOk, Nat.dvd_iff_mod_eq_zero, and_assoc]

/-- The /2 block tower's W2, W3 and BASE meet the side conditions. -/
theorem blockTowerV2_hidingOk : blockTowerV2.hidingOk = true := by decide

/-- J's W2, W3 and BASE meet the side conditions. -/
theorem jointTower_hidingOk : ZK60.J.tower.hidingOk = true := by decide

section Instances

variable {F : Type} [Field F] [Fintype F] {q r : ℕ}

/-- **The one-rung column lemma at a rung meeting the side conditions**, on its own domain `h·⟨ω_{2^code_log}⟩`,
with `checks` samples (repeats allowed) and `pads` pads per physical row. -/
theorem Rung.columns_law_eq (g : Rung) (hg : g.hidingOk = true) (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ g.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ g.codeLog)) (s : Fin g.checks → Fin (2 ^ g.codeLog))
    (D D' : Fin r → Fin g.width → F) :
    (PMF.uniformOfFintype (Fin r → Fin g.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ g.codeLog) => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin g.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ g.codeLog) => h * ω ^ (j : ℕ)) D' s) := by
  obtain ⟨hq, -, -, hn⟩ := (Rung.hidingOk_iff g).mp hg
  exact coset_rungColumns_law_eq hq hn h ω hh0 hh hω s D D'

/-- **BASE's opening lemma at a rung meeting the side conditions.** -/
theorem Rung.baseView_law_eq (g : Rung) (hg : g.hidingOk = true) (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ g.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ g.codeLog)) (s : Fin g.checks → Fin (2 ^ g.codeLog)) (w : Fin g.width → F) (lam : F)
    (D D' : Fin g.width → F) (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    (PMF.uniformOfFintype (BaseCoins F g.width g.pads)).map
        (baseView (fun j : Fin (2 ^ g.codeLog) => h * ω ^ (j : ℕ)) s w lam D)
      = (PMF.uniformOfFintype (BaseCoins F g.width g.pads)).map
        (baseView (fun j : Fin (2 ^ g.codeLog) => h * ω ^ (j : ℕ)) s w lam D') := by
  obtain ⟨hq, -, -, hn⟩ := (Rung.hidingOk_iff g).mp hg
  exact coset_baseView_law_eq hq hn h ω hh0 hh hω s w lam D D' hD

/-- /2 block tower, W2 (`2^15` wide, 138 pads, 138 checks, code `2^18`): its opened columns hide every row. -/
theorem blockW2_columns_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ w2V2.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ w2V2.codeLog)) (s : Fin w2V2.checks → Fin (2 ^ w2V2.codeLog))
    (D D' : Fin r → Fin w2V2.width → F) :
    (PMF.uniformOfFintype (Fin r → Fin w2V2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ w2V2.codeLog) => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin w2V2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ w2V2.codeLog) => h * ω ^ (j : ℕ)) D' s) :=
  w2V2.columns_law_eq (by decide) h ω hh0 hh hω s D D'

/-- /2 block tower, W3 (1024 wide, 120 pads, 120 checks, code `2^15`). -/
theorem blockW3_columns_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ w3V2.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ w3V2.codeLog)) (s : Fin w3V2.checks → Fin (2 ^ w3V2.codeLog))
    (D D' : Fin r → Fin w3V2.width → F) :
    (PMF.uniformOfFintype (Fin r → Fin w3V2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ w3V2.codeLog) => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin w3V2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ w3V2.codeLog) => h * ω ^ (j : ℕ)) D' s) :=
  w3V2.columns_law_eq (by decide) h ω hh0 hh hω s D D'

/-- /2 block tower, BASE (2048 wide, 120 pads, 120 checks, code `2^16`): its whole opening depends on W4's row only
through the claimed value. -/
theorem blockBase_view_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ baseV2.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ baseV2.codeLog)) (s : Fin baseV2.checks → Fin (2 ^ baseV2.codeLog))
    (w : Fin baseV2.width → F) (lam : F) (D D' : Fin baseV2.width → F) (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    (PMF.uniformOfFintype (BaseCoins F baseV2.width baseV2.pads)).map
        (baseView (fun j : Fin (2 ^ baseV2.codeLog) => h * ω ^ (j : ℕ)) s w lam D)
      = (PMF.uniformOfFintype (BaseCoins F baseV2.width baseV2.pads)).map
        (baseView (fun j : Fin (2 ^ baseV2.codeLog) => h * ω ^ (j : ℕ)) s w lam D') :=
  baseV2.baseView_law_eq (by decide) h ω hh0 hh hω s w lam D D' hD

/-- J's W2 (`2^14` wide, 120 pads, 120 checks, code `2^18`). -/
theorem jointW2_columns_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ ZK60.J.w2.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ ZK60.J.w2.codeLog)) (s : Fin ZK60.J.w2.checks → Fin (2 ^ ZK60.J.w2.codeLog))
    (D D' : Fin r → Fin ZK60.J.w2.width → F) :
    (PMF.uniformOfFintype (Fin r → Fin ZK60.J.w2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ ZK60.J.w2.codeLog) => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin ZK60.J.w2.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ ZK60.J.w2.codeLog) => h * ω ^ (j : ℕ)) D' s) :=
  ZK60.J.w2.columns_law_eq (by decide) h ω hh0 hh hω s D D'

/-- J's W3 (1024 wide, 120 pads, 120 checks, code `2^14`). -/
theorem jointW3_columns_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ ZK60.J.w3.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ ZK60.J.w3.codeLog)) (s : Fin ZK60.J.w3.checks → Fin (2 ^ ZK60.J.w3.codeLog))
    (D D' : Fin r → Fin ZK60.J.w3.width → F) :
    (PMF.uniformOfFintype (Fin r → Fin ZK60.J.w3.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ ZK60.J.w3.codeLog) => h * ω ^ (j : ℕ)) D s)
      = (PMF.uniformOfFintype (Fin r → Fin ZK60.J.w3.pads → F)).map
        (rungColumns (fun j : Fin (2 ^ ZK60.J.w3.codeLog) => h * ω ^ (j : ℕ)) D' s) :=
  ZK60.J.w3.columns_law_eq (by decide) h ω hh0 hh hω s D D'

/-- J's BASE (2048 wide, 120 pads, 120 checks, code `2^15`). -/
theorem jointBase_view_law_eq (h ω : F) (hh0 : h ≠ 0) (hh : h ^ 2 ^ ZK60.J.base.codeLog ≠ 1)
    (hω : IsPrimitiveRoot ω (2 ^ ZK60.J.base.codeLog)) (s : Fin ZK60.J.base.checks → Fin (2 ^ ZK60.J.base.codeLog))
    (w : Fin ZK60.J.base.width → F) (lam : F) (D D' : Fin ZK60.J.base.width → F)
    (hD : ∑ i, w i * D i = ∑ i, w i * D' i) :
    (PMF.uniformOfFintype (BaseCoins F ZK60.J.base.width ZK60.J.base.pads)).map
        (baseView (fun j : Fin (2 ^ ZK60.J.base.codeLog) => h * ω ^ (j : ℕ)) s w lam D)
      = (PMF.uniformOfFintype (BaseCoins F ZK60.J.base.width ZK60.J.base.pads)).map
        (baseView (fun j : Fin (2 ^ ZK60.J.base.codeLog) => h * ω ^ (j : ℕ)) s w lam D') :=
  ZK60.J.base.baseView_law_eq (by decide) h ω hh0 hh hω s w lam D D' hD

end Instances

end ZK60.B6b
