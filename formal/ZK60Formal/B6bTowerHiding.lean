/-
D63 for profile J (`w16b6j-dev-v1`), lane J3 (the B6b tower's zero knowledge), MILESTONE 2: the rungs composed. The
tower's whole view from rung W2 down to BASE is, over the prover's coins, a function of W2's claimed value only. The
first rung is NOT modelled (D89 may change it); W2's data matrix is taken as given.

Read 2026-12-01 at head fa1d02947 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `wide/row_fold/native/tower.rs:48-68` (`Transition::start`: absorb the shapes, the root, `batch.target` and the U sum,
  draw `ε`; the fold's initial target is `mask_sum + ε·target`), `:70-73` (`positions`, drawn after the next root),
  `:75-155` (`Transition::prove`: the U row is `before.mask[..m]`, `m = 2k + 1`; each of the `k` rounds sends
  `[c, q]` of `ε·product_round + mask.round(ρ)` and refuses unless `2c + l + q = target`; `data` and `pads` shrink at
  each `ρ_i`; `switch.pack` carries `(folded data, folded pads, before.mask)` = `(n, Q, m + Q)` words into the next
  rung's data cells; the next rung is committed with fresh coins; the source oracle is opened, every physical row, at
  `positions`), `:157-241` (`replay`: `generators` = `(Σ_j eq(ρ, j)·row_j(at), U(at))` at each position, then
  `bat::draws`, `bat::generator_weights`, `scale = scalar·ε` on the folded coefficient, `add_mask_target` on U's words;
  the next claim is `draws.target`), `:259-269` (`product_round`), `:353-405` (`prove_base`), `:669-697`/`joint.rs:
  203-223` (`prove_inner_with` and J's `prove_attached_with_w2_encoder`: W2 → `second` → W3 → `third` → W4 → BASE, the
  same `Transition` and `prove_base` for the block and for J);
* `wide/row_fold.rs:466-529` (`Mask`: `U(x) = c + Σ (a_i x_i + b_i x_i²)`, words `[c, a_0, b_0, a_1, b_1, …]`;
  `total = 2^k·c + 2^k·½·Σ (a_i + b_i)`; `round(i) = [2^{k−i−1}·prefix_i + 2^{k−i−1}·½·tail_{i+1},
  2^{k−i−1}·a_i, 2^{k−i−1}·b_i]`), `:625-646` (`advance`: the verifier derives the linear term `target − 2c − q` and the
  next target `c + x·(l + x·q)`; `shrink`);
* `wide/row_fold/native/bat.rs:61-83` (`draws`: `target' = scalar·pending + Σ_t (a_t·folded_source_t + u_t·U(at_t))`),
  `:103-148` (`generator_weights_with`: `Σ_t a_t z_t^j` on the folded data (two NTTs, `bat_kernel.rs:33-71`),
  `a_t·(z_t^n − 1)·z_t^l` on the folded pads, `u_t·z_t^j` on U's words, `u_t·(z_t^n − 1)·z_t^l` on U's pads, zero on the
  fill), `:150-156` (`add_mask_target`: `scalar·(1, ρ_i, ρ_i²)` on U's words);
* `wide/row_fold/switch.rs:156-205` (`pack`: data cells `[folded data, carried pads, auxiliary, uniform fill]`, then
  `rows·own_pad_words` fresh uniform pads); `wide/row_fold/native.rs:175-191` (`Coins`: rejection-sampled uniform base
  words, `extension` two of them), `:278-292` (`physical_rows`, `row_variables`, `fold_mask_words = 1 + 2k`),
  `:792-835` (`commit_switch_with`: the U row's message is the `m` fresh mask words zero-filled to the width, its pads the
  next `Q` fresh words; W4 has no U row).

The model (honest verifier: the challenges `ε`, `ρ`, the positions, the BAT draws, BASE's `λ` and positions are FIXED
parameters; Fiat–Shamir, the salted Merkle layer and the roots are out of scope, as in milestone 1):
* `laterView`: what one later transition sends about its SOURCE rung: the U sum, the `k` round words `[c_i, q_i]`
  (`ε·G_i(D) + U.round(i)`, `G` the prover's unmasked rounds), every data row's and U's value at each opened position.
  Its coins (`LaterCoins`): the source rows' RS pads, U's `m` words, U's pads.
* `carryCells`: the next rung's data cells (`pack`): the rows folded with weights `L`, the pads folded with the same
  weights, U's words, U's pads, the fill. The next rung's data is these cells under ANY layout bijection `e` (the
  Rust's is row-major in `pack`'s order); `batWeight` is the next claim's weight on each cell (`generator_weights` plus
  `scale·coefficient` plus `add_mask_target`).
* `FoldChain`: the unmasked rounds `G D` are an honest sumcheck of the claimed value `Σ w·D` whose last round ends at
  the folded value `Σ cf·(Σ L_j D_j)`. The generic theorems take it as a hypothesis on `G` and hold for every `G` that
  meets it; `tabRounds_foldChain` proves it for the Rust's own rounds (`product_round` and `shrink` on the padded
  `2^k`-row arrays, `tower.rs:96-124`, `:259-269`, `row_fold.rs:639-646`), modelled as tables over the row index bits,
  top bit first (`shrink` folds the array's first half with its second), with the padded rows zero; then
  `L_j = rowEqWeight(ρ, bits j)` and `cf` is the coefficient table folded (`towerView_law_eq_tab`).
* Coins: every coin above, the next rungs' fill, pads and U, and BASE's `(dm, dp)` and W4's pads, are independent
  uniform field elements: they are separate draws from one `Coins` stream (`pack` `switch.rs:188-200`,
  `commit_switch_with` `native.rs:804-806`, `prove_base` `tower.rs:367-368`), each consumed once, and the stream is
  modelled as ideal (the uniform product law).

What is proved:
* `uRound_chain`: the U mask's rounds are a consistent sumcheck of `U.total` ending at `U(ρ)`, for every `k ≥ 1`.
* `exists_uMask_of_chain`: every chain with claimed sum 0 is the round sequence of some U with total 0, and that U's
  value at `ρ` is the chain's end (the triangular recovery of `Mask`'s comment, as an existence statement).
* `laterView_shift`: **one later transition, coin shift.** For two source matrices with the same claimed value there
  is ONE shift of the source rung's coins (pads absorb the rows at the opened points; U absorbs `ε·(G D − G D')`; U's
  pads absorb U's change at the opened points) that makes the transition's view equal AND leaves the next claim
  `Σ batWeight·cells` unchanged, for every fill.
* `tabRounds_chain`, `tabRounds_foldChain`: the rounds `product_round` computes after each `shrink` are an honest chain
  (claimed sum `Σ C·V`, last value the folded tables' product), so `FoldChain` holds for the Rust's rounds.
* The composition (D102 step 4 moved it to `B6bTowerChain.lean`, same names and statements): `law_compose`,
  `lowerView`/`lowerView_law_eq` (W3 → BASE), `towerView`/`towerView_law_eq` (W2 → W3 → BASE), `towerView_law_eq_tab`,
  `Rung.towerOk`, `TowerHides`, `towerHides_of_rungs`, the /2 block and J instances, layouts and row bits. There the
  tower's hiding is proved once for a LIST of rungs (`ChainAt.lawHides`, first rung included), and the three-rung
  theorems are its corollaries.

KILL line (plan §4): none met. Every value the tower reveals about the carried data is absorbed by a fresh coin: U's
`2k + 1` words are spent exactly on the U sum and the `2k` round words, U's opened values on U's own pads, each row's
opened values on its own pads; U's words, U's pads and the folded pads are revealed again only inside the next rung's
data, which the next rung's own pads and the next claim cover, and the next claim is unchanged by the shift.
-/
import ZK60Formal.B6bRungHiding
import ZK60Formal.HidingRefusal

namespace ZK60.B6b

open scoped ENNReal
open ZK60.Hiding

/-! ## Sumcheck chains of quadratic rounds -/

section Chain

variable {F : Type} [Field F]

/-- A round `(constant, linear, quadratic)` at `0` plus at `1`. -/
def foldRoundSum (p : F × F × F) : F := 2 * p.1 + p.2.1 + p.2.2

/-- A round at `x`, as `advance` computes it: `constant + x·(linear + x·quadratic)`. -/
def foldRoundAt (p : F × F × F) (x : F) : F := p.1 + x * (p.2.1 + x * p.2.2)

/-- `k` rounds at the points `ρ` form an honest sumcheck of the claimed sum `S` ending at the value `T`. -/
structure FoldChain (k : ℕ) (ρ : ℕ → F) (g : ℕ → F × F × F) (S T : F) : Prop where
  start : foldRoundSum (g 0) = S
  step : ∀ i, i + 1 < k → foldRoundSum (g (i + 1)) = foldRoundAt (g i) (ρ i)
  last : foldRoundAt (g (k - 1)) (ρ (k - 1)) = T

theorem foldRoundSum_sub (p p' : F × F × F) : foldRoundSum (p - p') = foldRoundSum p - foldRoundSum p' := by
  simp only [foldRoundSum, Prod.fst_sub, Prod.snd_sub]
  ring

theorem foldRoundAt_sub (p p' : F × F × F) (x : F) : foldRoundAt (p - p') x = foldRoundAt p x - foldRoundAt p' x := by
  simp only [foldRoundAt, Prod.fst_sub, Prod.snd_sub]
  ring

theorem foldRoundSum_smul (c : F) (p : F × F × F) : foldRoundSum (c • p) = c * foldRoundSum p := by
  simp only [foldRoundSum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem foldRoundAt_smul (c : F) (p : F × F × F) (x : F) : foldRoundAt (c • p) x = c * foldRoundAt p x := by
  simp only [foldRoundAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Chains are closed under scaled differences. -/
theorem FoldChain.smul_sub {k : ℕ} {ρ : ℕ → F} {g h : ℕ → F × F × F} {S T S' T' : F} (c : F)
    (hg : FoldChain k ρ g S T) (hh : FoldChain k ρ h S' T') :
    FoldChain k ρ (fun i => c • (g i - h i)) (c * (S - S')) (c * (T - T')) where
  start := by rw [foldRoundSum_smul, foldRoundSum_sub, hg.start, hh.start]
  step i hi := by rw [foldRoundSum_smul, foldRoundSum_sub, foldRoundAt_smul, foldRoundAt_sub, hg.step i hi, hh.step i hi]
  last := by rw [foldRoundAt_smul, foldRoundAt_sub, hg.last, hh.last]

/-- A round is fixed by its sum and its linear and quadratic coefficients (`2 ≠ 0`). -/
theorem round_eq_of (h2 : (2 : F) ≠ 0) {p p' : F × F × F} (hs : foldRoundSum p = foldRoundSum p') (hlq : p.2 = p'.2) :
    p = p' := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := p'
  simp only [Prod.mk.injEq] at hlq
  obtain ⟨rfl, rfl⟩ := hlq
  simp only [foldRoundSum] at hs
  have : 2 * a = 2 * a' := by linear_combination hs
  rw [mul_right_inj' h2] at this
  rw [this]

/-- **Two chains with the same claimed sum and the same linear and quadratic coefficients are the same chain**, and end
at the same value. -/
theorem FoldChain.eq_of_lq (h2 : (2 : F) ≠ 0) {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → F} {g h : ℕ → F × F × F} {S T T' : F}
    (hg : FoldChain k ρ g S T) (hh : FoldChain k ρ h S T') (hlq : ∀ i, i < k → (g i).2 = (h i).2) :
    (∀ i, i < k → g i = h i) ∧ T = T' := by
  have key : ∀ i, i < k → g i = h i := by
    intro i
    induction i with
    | zero => intro hi; exact round_eq_of h2 (by rw [hg.start, hh.start]) (hlq 0 hi)
    | succ i ih =>
      intro hi
      exact round_eq_of h2 (by rw [hg.step i hi, hh.step i hi, ih (by omega)]) (hlq _ hi)
  exact ⟨key, by rw [← hg.last, ← hh.last, key (k - 1) (by omega)]⟩

end Chain

/-! ## The U mask (`Mask`, `row_fold.rs:466-529`) -/

section Mask

variable {F : Type} [Field F]

/-- Word `j` of a row, zero beyond its length. -/
def uWord {m : ℕ} (U : Fin m → F) (j : ℕ) : F := if h : j < m then U ⟨j, h⟩ else 0

theorem uWord_add {m : ℕ} (U V : Fin m → F) (j : ℕ) : uWord (U + V) j = uWord U j + uWord V j := by
  unfold uWord
  split_ifs <;> simp

variable (k : ℕ) (ρ : ℕ → F)

/-- `Mask::prefix`: `c + Σ_{j<i} ρ_j·(a_j + b_j·ρ_j)`, with `c = U_0`, `a_j = U_{2j+1}`, `b_j = U_{2j+2}`. -/
def uPrefix (U : Fin (2 * k + 1) → F) (i : ℕ) : F :=
  uWord U 0 + ∑ j ∈ Finset.range i, ρ j * (uWord U (2 * j + 1) + uWord U (2 * j + 2) * ρ j)

/-- `Mask::boolean_tail`: `Σ_{f ≤ j < k} (a_j + b_j)`. -/
def uTail (U : Fin (2 * k + 1) → F) (f : ℕ) : F :=
  ∑ j ∈ Finset.Ico f k, (uWord U (2 * j + 1) + uWord U (2 * j + 2))

/-- `Mask::total`: `2^k·c + 2^k·½·tail_0`, the U sum the prover sends. -/
def uTotal (U : Fin (2 * k + 1) → F) : F := 2 ^ k * uWord U 0 + 2 ^ k * 2⁻¹ * uTail k U 0

/-- `Mask::round(i)`: `(2^{k−i−1}·prefix_i + 2^{k−i−1}·½·tail_{i+1}, 2^{k−i−1}·a_i, 2^{k−i−1}·b_i)`. -/
def uRound (U : Fin (2 * k + 1) → F) (i : ℕ) : F × F × F :=
  (2 ^ (k - i - 1) * uPrefix k ρ U i + 2 ^ (k - i - 1) * 2⁻¹ * uTail k U (i + 1),
    2 ^ (k - i - 1) * uWord U (2 * i + 1), 2 ^ (k - i - 1) * uWord U (2 * i + 2))

/-- `U(ρ) = c + Σ_j (a_j ρ_j + b_j ρ_j²)`, the value `add_mask_target` weights. -/
def uEval (U : Fin (2 * k + 1) → F) : F := uPrefix k ρ U k

theorem uPrefix_add (U V : Fin (2 * k + 1) → F) (i : ℕ) :
    uPrefix k ρ (U + V) i = uPrefix k ρ U i + uPrefix k ρ V i := by
  simp only [uPrefix, uWord_add, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem uTail_add (U V : Fin (2 * k + 1) → F) (f : ℕ) : uTail k (U + V) f = uTail k U f + uTail k V f := by
  simp only [uTail, uWord_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem uTotal_add (U V : Fin (2 * k + 1) → F) : uTotal k (U + V) = uTotal k U + uTotal k V := by
  simp only [uTotal, uTail_add, uWord_add]
  ring

theorem uRound_add (U V : Fin (2 * k + 1) → F) (i : ℕ) :
    uRound k ρ (U + V) i = uRound k ρ U i + uRound k ρ V i := by
  simp only [uRound, uPrefix_add, uTail_add, uWord_add, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

theorem uEval_add (U V : Fin (2 * k + 1) → F) : uEval k ρ (U + V) = uEval k ρ U + uEval k ρ V :=
  uPrefix_add k ρ U V k

theorem uPrefix_succ (U : Fin (2 * k + 1) → F) (i : ℕ) :
    uPrefix k ρ U (i + 1) = uPrefix k ρ U i + ρ i * (uWord U (2 * i + 1) + uWord U (2 * i + 2) * ρ i) := by
  simp only [uPrefix, Finset.sum_range_succ]
  ring

theorem uTail_of_lt (U : Fin (2 * k + 1) → F) {f : ℕ} (hf : f < k) :
    uTail k U f = (uWord U (2 * f + 1) + uWord U (2 * f + 2)) + uTail k U (f + 1) := by
  simp only [uTail]
  exact Finset.sum_eq_sum_Ico_succ_bot hf _

theorem uTail_self (U : Fin (2 * k + 1) → F) : uTail k U k = 0 := by
  simp [uTail]

/-- **The U mask's rounds are an honest sumcheck** of its total, ending at `U(ρ)`. -/
theorem uRound_chain (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k) (U : Fin (2 * k + 1) → F) :
    FoldChain k ρ (uRound k ρ U) (uTotal k U) (uEval k ρ U) where
  start := by
    have hp : (2 : F) ^ k = 2 * 2 ^ (k - 0 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hhalf : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    simp only [foldRoundSum, uRound, uTotal]
    rw [uTail_of_lt k U (show 0 < k by omega), hp]
    simp only [uPrefix, Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Nat.mul_zero]
    linear_combination (-(2 ^ (k - 0 - 1) * (uWord U 1 + uWord U 2))) * hhalf
  step i hi := by
    have hp : (2 : F) ^ (k - i - 1) = 2 * 2 ^ (k - (i + 1) - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hhalf : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    simp only [foldRoundSum, foldRoundAt, uRound]
    rw [uPrefix_succ, uTail_of_lt k U hi, hp]
    linear_combination (-(2 ^ (k - (i + 1) - 1) * (uWord U (2 * (i + 1) + 1) + uWord U (2 * (i + 1) + 2)))) * hhalf
  last := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h0 : j + 1 - (j + 1 - 1) - 1 = 0 := by omega
    have h1 : j + 1 - 1 + 1 = j + 1 := by omega
    simp only [foldRoundAt, uRound, uEval, h0, pow_zero, one_mul, h1, uTail_self]
    rw [show j + 1 - 1 = j by omega, uPrefix_succ]
    ring

/-- **Every chain of claimed sum 0 is the round sequence of some U** with total 0, whose value at `ρ` is the last
value of the chain. -/
theorem exists_uMask_of_chain (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k) (h : ℕ → F × F × F) (T : F)
    (hh : FoldChain k ρ h 0 T) :
    ∃ V : Fin (2 * k + 1) → F, (∀ i, i < k → uRound k ρ V i = h i) ∧ uTotal k V = 0 ∧ uEval k ρ V = T := by
  set a : ℕ → F := fun i => (h i).2.1 / 2 ^ (k - i - 1) with ha
  set b : ℕ → F := fun i => (h i).2.2 / 2 ^ (k - i - 1) with hb
  set c : F := -(2⁻¹ * ∑ j ∈ Finset.Ico 0 k, (a j + b j)) with hc
  let word : ℕ → F := fun j => if j = 0 then c else if j % 2 = 1 then a ((j - 1) / 2) else b ((j - 2) / 2)
  let V : Fin (2 * k + 1) → F := fun j => word j
  have w0 : uWord V 0 = c := by simp [uWord, V, word]
  have wa : ∀ i, i < k → uWord V (2 * i + 1) = a i := by
    intro i hi
    have e1 : 2 * i + 1 < 2 * k + 1 := by omega
    have e2 : (2 * i + 1) % 2 = 1 := by omega
    simp [uWord, e1, V, word, e2]
  have wb : ∀ i, i < k → uWord V (2 * i + 2) = b i := by
    intro i hi
    have e1 : 2 * i + 2 < 2 * k + 1 := by omega
    have e2 : (2 * i + 2) % 2 = 0 := by omega
    simp [uWord, e1, V, word, e2]
  have htail : uTail k V 0 = ∑ j ∈ Finset.Ico 0 k, (a j + b j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < k := (Finset.mem_Ico.mp hj).2
    rw [wa j hj', wb j hj']
  have htot : uTotal k V = 0 := by
    have hhalf : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    simp only [uTotal, w0, htail, hc]
    ring
  have hlq : ∀ i, i < k → (uRound k ρ V i).2 = (h i).2 := by
    intro i hi
    have hs : (2 : F) ^ (k - i - 1) ≠ 0 := pow_ne_zero _ h2
    simp only [uRound, wa i hi, wb i hi, ha, hb]
    rw [mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
  have hV := uRound_chain k ρ h2 hk V
  rw [htot] at hV
  obtain ⟨heq, hT⟩ := FoldChain.eq_of_lq h2 hk hV hh hlq
  exact ⟨V, heq, htot, hT⟩

/-- `add_mask_target`'s weight on U's word `j`: `1`, then `ρ_i` at `2i + 1` and `ρ_i²` at `2i + 2`. -/
def uMaskWeight (j : ℕ) : F := if j = 0 then 1 else if j % 2 = 1 then ρ ((j - 1) / 2) else ρ ((j - 2) / 2) ^ 2

theorem sum_range_uMaskWeight (u : ℕ → F) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), uMaskWeight ρ j * u j
      = u 0 + ∑ j ∈ Finset.range k, ρ j * (u (2 * j + 1) + u (2 * j + 2) * ρ j) := by
  induction k with
  | zero => simp [uMaskWeight]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have e1 : uMaskWeight ρ (2 * k + 1) = ρ k := by
      simp [uMaskWeight, show (2 * k + 1) % 2 = 1 by omega]
    have e2 : uMaskWeight ρ (2 * k + 1 + 1) = ρ k ^ 2 := by
      simp [uMaskWeight, show (2 * k + 1 + 1) % 2 = 0 by omega]
    rw [e1, e2, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    ring

/-- `add_mask_target` computes `U(ρ)`. -/
theorem sum_uMaskWeight (U : Fin (2 * k + 1) → F) :
    ∑ j : Fin (2 * k + 1), uMaskWeight ρ j * U j = uEval k ρ U := by
  have e : ∀ j : Fin (2 * k + 1), uMaskWeight ρ j * U j = uMaskWeight ρ j * uWord U j := by
    intro j
    simp [uWord, j.isLt]
  rw [Finset.sum_congr rfl fun j _ => e j,
    Fin.sum_univ_eq_sum_range (fun j => uMaskWeight ρ j * uWord U j) (2 * k + 1), sum_range_uMaskWeight]
  rfl

end Mask

/-! ## One later transition: the source rung's view and the carried cells -/

section Later

variable {F : Type} [Field F]

/-- The public data of one later transition (`Transition`, `tower.rs:25-242`) at fixed challenges. The source rung has
`r` data rows of width `n`, `q` opened positions on its domain `X` of size `N`, and `k` fold rounds. -/
structure LaterPub (F : Type) (r n q N : ℕ) where
  /-- the source domain (`7·ω^j`) -/
  X : Fin N → F
  /-- the opened positions (`Transition::positions`, drawn after the next root; repeats allowed) -/
  s : Fin q → Fin N
  /-- the fold's batching draw `ε` (`Transition::start`) -/
  eps : F
  /-- the fold point (`advance`) -/
  rho : ℕ → F
  /-- the row-fold weights: the folded data and pads are `Σ_j L_j·row_j` (`shrink` `k` times) -/
  L : Fin r → F
  /-- the folded coefficient (the claim's weights after `k` shrinks) -/
  cf : Fin n → F
  /-- the incoming claim's weights (`batch.weights`) -/
  w : Fin r → Fin n → F
  /-- the BAT scalar draw (`draws.scalar`) -/
  sig : F
  /-- the BAT draws on each position's folded source value (`a`) -/
  al : Fin q → F
  /-- the BAT draws on each position's U value (`u`) -/
  be : Fin q → F

/-- The source rung's coins: each data row's RS pads, U's `2k + 1` words, U's RS pads. -/
abbrev LaterCoins (F : Type) (r Q k : ℕ) := (Fin r → Fin Q → F) × (Fin (2 * k + 1) → F) × (Fin Q → F)

/-- The claimed value `Σ_{j,c} w_{j,c}·D_{j,c}`. -/
def rowClaim {r n : ℕ} (w D : Fin r → Fin n → F) : F := ∑ j, ∑ c, w j c * D j c

/-- The rows folded with weights `L`. -/
def rowFold {r n : ℕ} (L : Fin r → F) (D : Fin r → Fin n → F) : Fin n → F := fun c => ∑ j, L j * D j c

/-- U's row in the source oracle: its words, zero to the width (`commit_switch_with`). -/
def uRow (n : ℕ) {k : ℕ} (U : Fin (2 * k + 1) → F) : Fin n → F := fun j => uWord U j

/-- What one later transition sends about its source rung (`FoldProof` and `LaterRung::columns`, without roots, salts
and paths): the U sum, the `k` round words `[c_i, q_i]` of `ε·G_i(D) + U.round(i)`, and at every opened position every
data row's value and U's value. -/
def laterView {r n q N Q k : ℕ} (P : LaterPub F r n q N) (G : (Fin r → Fin n → F) → ℕ → F × F × F)
    (D : Fin r → Fin n → F) (c : LaterCoins F r Q k) :
    F × (Fin k → F × F) × (Fin r → Fin q → F) × (Fin q → F) :=
  (uTotal k c.2.1,
    fun i => (P.eps * (G D i).1 + (uRound k P.rho c.2.1 i).1, P.eps * (G D i).2.2 + (uRound k P.rho c.2.1 i).2.2),
    rungColumns P.X D P.s c.1,
    fun t => rungEval (uRow n c.2.1) c.2.2 (P.X (P.s t)))

/-- The next rung's data cells in `pack`'s order: folded data, folded pads, U's words, U's pads, the fill. -/
abbrev Cells (n Q k fl : ℕ) := Fin n ⊕ Fin Q ⊕ Fin (2 * k + 1) ⊕ Fin Q ⊕ Fin fl

/-- The carried cells (`switch::pack` of `FoldedSource { message, pads }` and `before.mask`, then the fill). -/
def carryCells {r n q N Q k fl : ℕ} (P : LaterPub F r n q N) (D : Fin r → Fin n → F) (c : LaterCoins F r Q k)
    (f : Fin fl → F) : Cells n Q k fl → F :=
  Sum.elim (rowFold P.L D) (Sum.elim (rowFold P.L c.1) (Sum.elim c.2.1 (Sum.elim c.2.2 f)))

/-- The next claim's weight on each cell (`replay`, `tower.rs:221-232`): `generator_weights` (`bat.rs:103-148`), plus
`scalar·ε` times the folded coefficient on the data, plus `add_mask_target` on U's words; zero on the fill. -/
def batWeight {r n q N Q k fl : ℕ} (P : LaterPub F r n q N) : Cells n Q k fl → F :=
  Sum.elim (fun j => ∑ t, P.al t * P.X (P.s t) ^ (j : ℕ) + P.sig * P.eps * P.cf j)
    (Sum.elim (fun l => ∑ t, P.al t * (P.X (P.s t) ^ n - 1) * P.X (P.s t) ^ (l : ℕ))
      (Sum.elim (fun j => ∑ t, P.be t * P.X (P.s t) ^ (j : ℕ) + P.sig * uMaskWeight P.rho j)
        (Sum.elim (fun l => ∑ t, P.be t * (P.X (P.s t) ^ n - 1) * P.X (P.s t) ^ (l : ℕ)) (fun _ => 0))))

theorem rungEval_rowFold {r n Q : ℕ} (L : Fin r → F) (D : Fin r → Fin n → F) (P : Fin r → Fin Q → F) (z : F) :
    rungEval (rowFold L D) (rowFold L P) z = ∑ j, L j * rungEval (D j) (P j) z := by
  simp only [rungEval, rowFold, Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **The next claim on the carried cells**, in closed form: `σ·(ε·Σ cf·(folded data) + U(ρ))` plus, at each opened
position, `a_t` times the folded rows' coefficient-form value and `u_t` times U's. -/
theorem batClaim_eq {r n q N Q k fl : ℕ} (hmn : 2 * k + 1 ≤ n) (P : LaterPub F r n q N) (D : Fin r → Fin n → F)
    (c : LaterCoins F r Q k) (f : Fin fl → F) :
    ∑ x, batWeight P x * carryCells P D c f x
      = P.sig * (P.eps * ∑ j, P.cf j * rowFold P.L D j + uEval k P.rho c.2.1)
        + ∑ t, (P.al t * rungEval (rowFold P.L D) (rowFold P.L c.1) (P.X (P.s t))
          + P.be t * rungEval (uRow n c.2.1) c.2.2 (P.X (P.s t))) := by
  have hu : ∀ z : F, ∑ i : Fin n, uRow n c.2.1 i * z ^ (i : ℕ) = ∑ j : Fin (2 * k + 1), c.2.1 j * z ^ (j : ℕ) :=
    fun z => sum_prefix_mul_pow hmn c.2.1 z
  simp only [Fintype.sum_sum_type, batWeight, carryCells, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [← sum_uMaskWeight k P.rho c.2.1]
  simp only [rungEval, hu, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.sum_comm (s := Finset.univ (α := Fin Q)),
    Finset.sum_comm (s := Finset.univ (α := Fin (2 * k + 1))), Finset.sum_comm (s := Finset.univ (α := Fin Q))]
  have h1 : ∑ y, ∑ x : Fin n, P.al y * P.X (P.s y) ^ (x : ℕ) * rowFold P.L D x
      = ∑ y, ∑ i : Fin n, P.al y * (rowFold P.L D i * P.X (P.s y) ^ (i : ℕ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ x : Fin n, P.sig * P.eps * P.cf x * rowFold P.L D x
      = ∑ i : Fin n, P.sig * (P.eps * (P.cf i * rowFold P.L D i)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ y, ∑ x : Fin Q, P.al y * (P.X (P.s y) ^ n - 1) * P.X (P.s y) ^ (x : ℕ) * rowFold P.L c.1 x
      = ∑ y, ∑ i : Fin Q, P.al y * ((P.X (P.s y) ^ n - 1) * (rowFold P.L c.1 i * P.X (P.s y) ^ (i : ℕ))) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ y, ∑ x : Fin (2 * k + 1), P.be y * P.X (P.s y) ^ (x : ℕ) * c.2.1 x
      = ∑ y, ∑ i : Fin (2 * k + 1), P.be y * (c.2.1 i * P.X (P.s y) ^ (i : ℕ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h5 : ∑ x : Fin (2 * k + 1), P.sig * uMaskWeight P.rho (x : ℕ) * c.2.1 x
      = ∑ i : Fin (2 * k + 1), P.sig * (uMaskWeight P.rho (i : ℕ) * c.2.1 i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h6 : ∑ y, ∑ x : Fin Q, P.be y * (P.X (P.s y) ^ n - 1) * P.X (P.s y) ^ (x : ℕ) * c.2.2 x
      = ∑ y, ∑ i : Fin Q, P.be y * ((P.X (P.s y) ^ n - 1) * (c.2.2 i * P.X (P.s y) ^ (i : ℕ))) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linear_combination h1 + h2 + h3 + h4 + h5 + h6

/-- **One later transition, coin shift.** For two source matrices with the same claimed value there is one shift of the
source rung's coins that makes the transition's whole view equal and leaves the next claim unchanged, for every fill:
the rows' pads absorb the rows at the opened points (`rungColumns_shift`), U absorbs `ε·(G D − G D')`
(`exists_uMask_of_chain`, the difference of two honest chains with the same claimed sum), and U's pads absorb U's change
at the opened points (`exists_pad_absorb`). In the next claim, the folded rows and U see no change at the opened points,
and `U(ρ)` moves by exactly `ε` times the folded value's change. -/
theorem laterView_shift {r n q N Q k fl : ℕ} (P : LaterPub F r n q N) (G : (Fin r → Fin n → F) → ℕ → F × F × F)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0) (hmn : 2 * k + 1 ≤ n)
    (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j))
    (D D' : Fin r → Fin n → F) (hD : rowClaim P.w D = rowClaim P.w D') :
    ∃ Δ : LaterCoins F r Q k, ∀ c, laterView P G D c = laterView P G D' (c + Δ) ∧
      ∀ f : Fin fl → F, ∑ x, batWeight P x * carryCells P D c f x
        = ∑ x, batWeight P x * carryCells P D' (c + Δ) f x := by
  obtain ⟨ΔP, hΔP⟩ := rungColumns_shift hq P.X hX hz P.s D D'
  have hch := (hG D).smul_sub P.eps (hG D')
  rw [hD, sub_self, mul_zero] at hch
  obtain ⟨V, hVr, hVt, hVe⟩ := exists_uMask_of_chain k P.rho h2 hk _ _ hch
  obtain ⟨g, hg⟩ := exists_pad_absorb hq P.X hX hz P.s (-(uRow n V))
  have hU : ∀ (U : Fin (2 * k + 1) → F) (UP : Fin Q → F) t,
      rungEval (uRow n U) UP (P.X (P.s t)) = rungEval (uRow n (U + V)) (UP + g) (P.X (P.s t)) := by
    intro U UP t
    refine rungEval_shift_of (uRow n U) (uRow n (U + V)) g _ ?_ UP
    have e : uRow n U - uRow n (U + V) = -(uRow n V) := by
      funext j
      simp [uRow, uWord_add]
    rw [e]
    exact hg t
  have hF : ∀ (Pd : Fin r → Fin Q → F) t,
      rungEval (rowFold P.L D) (rowFold P.L Pd) (P.X (P.s t))
        = rungEval (rowFold P.L D') (rowFold P.L (Pd + ΔP)) (P.X (P.s t)) := by
    intro Pd t
    rw [rungEval_rowFold, rungEval_rowFold]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun (hΔP Pd) j) t
    simp only [rungColumns] at this
    rw [this]
  refine ⟨(ΔP, V, g), fun c => ⟨?_, fun f => ?_⟩⟩
  · obtain ⟨Pd, U, UP⟩ := c
    simp only [laterView, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only
      rw [uTotal_add, hVt, add_zero]
    · funext i
      simp only
      rw [uRound_add, hVr i i.isLt]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    · exact hΔP Pd
    · funext t
      exact hU U UP t
  · obtain ⟨Pd, U, UP⟩ := c
    rw [batClaim_eq hmn, batClaim_eq hmn]
    simp only [Prod.mk_add_mk]
    rw [uEval_add, hVe]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [hF Pd t, hU U UP t]

/-- The next claim read through a layout bijection of the cells: one row (W4). -/
theorem sum_batWeight_layout {r n q N Q k fl m : ℕ} (P : LaterPub F r n q N) (e : Fin m ≃ Cells n Q k fl)
    (v : Cells n Q k fl → F) : ∑ i, batWeight P (e i) * v (e i) = ∑ x, batWeight P x * v x :=
  e.sum_comp (fun x => batWeight P x * v x)

/-- The next claim read through a layout bijection of the cells: rows × width (W3). -/
theorem rowClaim_layout {r n q N Q k fl r' n' : ℕ} (P : LaterPub F r n q N) (e : Fin r' × Fin n' ≃ Cells n Q k fl)
    (v : Cells n Q k fl → F) :
    rowClaim (fun i j => batWeight P (e (i, j))) (fun i j => v (e (i, j))) = ∑ x, batWeight P x * v x := by
  unfold rowClaim
  rw [← Fintype.sum_prod_type' (f := fun i j => batWeight P (e (i, j)) * v (e (i, j)))]
  exact e.sum_comp (fun x => batWeight P x * v x)

end Later

/-! ## The unmasked rounds as the Rust computes them (`product_round`, `shrink`): they are an honest chain -/

section BitTab

variable {F : Type} [Field F] {n : ℕ}

/-- A table of `2^d` rows of width `n`, rows indexed by their `d` index bits, MOST significant first: `shrink` folds
the first half of the array (`row < 2^{d−1}`) with the second, so its first round binds the top bit of the row index. -/
abbrev BitTab (F : Type) (d n : ℕ) := (Fin d → Bool) → Fin n → F

/-- `shrink` (`row_fold.rs:639-646`): `l + x·(r − l)`, `l` the row with top bit 0 and `r` the row with top bit 1. -/
def shrinkT {d : ℕ} (x : F) (T : BitTab F (d + 1) n) : BitTab F d n :=
  fun b c => T (Fin.cons false b) c + x * (T (Fin.cons true b) c - T (Fin.cons false b) c)

/-- `product_round` (`tower.rs:259-269`): `(Σ c·v, Σ (dc·v + c·dv), Σ dc·dv)` over the first half. -/
def prodRound {d : ℕ} (C V : BitTab F (d + 1) n) : F × F × F :=
  (∑ b, ∑ c, C (Fin.cons false b) c * V (Fin.cons false b) c,
    ∑ b, ∑ c, ((C (Fin.cons true b) c - C (Fin.cons false b) c) * V (Fin.cons false b) c
      + C (Fin.cons false b) c * (V (Fin.cons true b) c - V (Fin.cons false b) c)),
    ∑ b, ∑ c, (C (Fin.cons true b) c - C (Fin.cons false b) c) * (V (Fin.cons true b) c - V (Fin.cons false b) c))

/-- `Σ_{rows, columns} C·V`. -/
def tabSum {d : ℕ} (C V : BitTab F d n) : F := ∑ b, ∑ c, C b c * V b c

/-- The prover's unmasked rounds (`Transition::prove`, `tower.rs:109-124`): round `i` is `product_round` of the
coefficient and data tables after `i` shrinks at `ρ_0, …, ρ_{i−1}`. -/
def tabRounds : (d : ℕ) → BitTab F d n → BitTab F d n → (ℕ → F) → ℕ → F × F × F
  | 0, _, _, _ => fun _ => 0
  | d + 1, C, V, ρ => fun i =>
    if i = 0 then prodRound C V else tabRounds d (shrinkT (ρ 0) C) (shrinkT (ρ 0) V) (fun j => ρ (j + 1)) (i - 1)

/-- A table after all its shrinks: one row. -/
def tabFold : (d : ℕ) → BitTab F d n → (ℕ → F) → Fin n → F
  | 0, T, _ => T default
  | d + 1, T, ρ => tabFold d (shrinkT (ρ 0) T) (fun j => ρ (j + 1))

/-- A sum over `d + 1` index bits splits on the top bit. -/
theorem sum_bits_succ {d : ℕ} (f : (Fin (d + 1) → Bool) → F) :
    ∑ b, f b = ∑ b : Fin d → Bool, (f (Fin.cons false b) + f (Fin.cons true b)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib, add_comm]
  rfl

theorem foldRoundSum_prodRound {d : ℕ} (C V : BitTab F (d + 1) n) : foldRoundSum (prodRound C V) = tabSum C V := by
  rw [tabSum, sum_bits_succ]
  simp only [foldRoundSum, prodRound, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

theorem foldRoundAt_prodRound {d : ℕ} (C V : BitTab F (d + 1) n) (x : F) :
    foldRoundAt (prodRound C V) x = tabSum (shrinkT x C) (shrinkT x V) := by
  simp only [foldRoundAt, prodRound, tabSum, shrinkT, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- **The unmasked rounds are an honest chain**: claimed sum `Σ C·V`, last value `Σ_c fold(C)_c·fold(V)_c`. -/
theorem tabRounds_chain : ∀ (d : ℕ) (C V : BitTab F (d + 1) n) (ρ : ℕ → F),
    FoldChain (d + 1) ρ (tabRounds (d + 1) C V ρ) (tabSum C V) (∑ c, tabFold (d + 1) C ρ c * tabFold (d + 1) V ρ c)
  | 0, C, V, ρ =>
    { start := by simp only [tabRounds, ite_true]; exact foldRoundSum_prodRound C V
      step := fun i hi => absurd hi (by omega)
      last := by
        simp only [tabRounds, Nat.sub_self, ite_true, tabFold]
        rw [foldRoundAt_prodRound, tabSum, Fintype.sum_subsingleton _ default] }
  | d + 1, C, V, ρ => by
    have ih := tabRounds_chain d (shrinkT (ρ 0) C) (shrinkT (ρ 0) V) (fun j => ρ (j + 1))
    exact
      { start := by simp only [tabRounds, ite_true]; exact foldRoundSum_prodRound C V
        step := fun i hi => by
          rcases i with _ | i
          · simp only [tabRounds, ite_true, show (0 + 1 = 0) = False from by simp, ite_false]
            simp only [tabRounds] at ih
            rw [foldRoundAt_prodRound, ← ih.start]
            simp
          · have := ih.step i (by omega)
            simp only [tabRounds] at this ⊢
            simpa using this
        last := by
          have := ih.last
          simp only [tabRounds] at this ⊢
          simpa [tabFold] using this }

/-- The rows of a source placed in a table by their index bits `ι`, zero elsewhere (the Rust's padded rows). -/
def embedRows {r d : ℕ} (ι : Fin r → Fin d → Bool) (D : Fin r → Fin n → F) : BitTab F d n :=
  fun b c => ∑ j, if ι j = b then D j c else 0

/-- The weight of a row in the folded value: `Π_i (ρ_i if bit i else 1 − ρ_i)`, top bit first. -/
def rowEqWeight : (d : ℕ) → (ℕ → F) → (Fin d → Bool) → F
  | 0, _, _ => 1
  | d + 1, ρ, b => (if b 0 then ρ 0 else 1 - ρ 0) * rowEqWeight d (fun j => ρ (j + 1)) (Fin.tail b)

theorem tabFold_eq : ∀ (d : ℕ) (T : BitTab F d n) (ρ : ℕ → F) (c : Fin n), tabFold d T ρ c = ∑ b, rowEqWeight d ρ b * T b c
  | 0, T, ρ, c => by
    simp only [tabFold, rowEqWeight, one_mul]
    rw [Fintype.sum_subsingleton _ default]
  | d + 1, T, ρ, c => by
    rw [tabFold, tabFold_eq d, sum_bits_succ]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [shrinkT, rowEqWeight, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true]
    ring

theorem embedRows_apply {r d : ℕ} {ι : Fin r → Fin d → Bool} (hι : Function.Injective ι) (D : Fin r → Fin n → F)
    (j : Fin r) (c : Fin n) : embedRows ι D (ι j) c = D j c := by
  simp only [embedRows, hι.eq_iff]
  simp

theorem sum_embedRows_mul {r d : ℕ} (ι : Fin r → Fin d → Bool) (D : Fin r → Fin n → F) (Z : (Fin d → Bool) → F)
    (c : Fin n) : ∑ b, Z b * embedRows ι D b c = ∑ j, Z (ι j) * D j c := by
  simp only [embedRows, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- **The Rust's unmasked rounds meet `FoldChain`** for a source whose rows sit at injective index bits `ι` (padded rows
zero), coefficient table the padded claim weights: claimed sum `Σ w·D`, folded value `Σ cf·rowFold L D` with
`L_j = rowEqWeight(ρ, ι j)` and `cf` the coefficient table folded. So `towerView_law_eq`'s chain hypotheses hold for
`G D := tabRounds k (embedRows ι w) (embedRows ι D) ρ`. -/
theorem tabRounds_foldChain {r k : ℕ} (hk : 1 ≤ k) {ι : Fin r → Fin k → Bool} (hι : Function.Injective ι)
    (w : Fin r → Fin n → F) (ρ : ℕ → F) (D : Fin r → Fin n → F) :
    FoldChain k ρ (tabRounds k (embedRows ι w) (embedRows ι D) ρ) (rowClaim w D)
      (∑ c, tabFold k (embedRows ι w) ρ c * rowFold (fun j => rowEqWeight k ρ (ι j)) D c) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have h := tabRounds_chain d (embedRows ι w) (embedRows ι D) ρ
  have hS : tabSum (embedRows ι w) (embedRows ι D) = rowClaim w D := by
    unfold tabSum rowClaim
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin r))]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (sum_embedRows_mul ι D (fun b => embedRows ι w b c) c).trans (by simp only [embedRows_apply hι])
  have hT : ∀ c, tabFold (d + 1) (embedRows ι D) ρ c = rowFold (fun j => rowEqWeight (d + 1) ρ (ι j)) D c := by
    intro c
    rw [tabFold_eq, sum_embedRows_mul]
    rfl
  rw [hS] at h
  simpa only [hT] using h

end BitTab

end ZK60.B6b
