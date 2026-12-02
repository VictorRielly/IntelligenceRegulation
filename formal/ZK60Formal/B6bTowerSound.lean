/-
D63 for profile J (`w16b6j-dev-v1`), lane J2 (the B6b tower's soundness), MILESTONE 1: the LATER RUNGS (W2 → W3,
W3 → BASE, and BASE), round by round, generic in the code, the fold (any arity) and the sumcheck format, with the
installed /2 block tower and J's tower as instances of the error terms. The first rung is NOT modelled (D89 may change
it).

Read 2026-12-01 at head e3a3b6b96 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `wide/row_fold/native/tower.rs:31-46` (`Transition::new`), `:48-68` (`start`: absorb the shapes, the source root
  (data rows AND the trailing U row, one tree), `batch.target`, the U sum, THEN draw `ε`; the fold's target is
  `mask_sum + ε·target`), `:70-73` (`positions`: the next root is absorbed, THEN `checks` indices on the SOURCE domain),
  `:157-241` (`replay`: `advance` per round; `row_weights = eq(ρ, i)`; at each position the authenticated column gives
  `folded_source = Σ_i eq(ρ, i)·row_i(at)` and `U(at)`; `bat::draws`; `generator_weights`; `scale = scalar·ε` on the
  folded coefficient; `add_mask_target`; the next claim is `(weights, draws.target)` on the next rung),
  `:303-328` (`base_start`: roots of BASE's data row and of its independent mask row, `batch.target` and `mask_target`,
  THEN `λ`), `:330-345` (`base_positions`: the responses are absorbed, THEN the indices), `:410-452` (`verify_base`:
  `⟨weights, message_response⟩ = mask_target + λ·target`, and at each index `λ·data(at) + mask(at) =
  generator_at(responses)(at)`);
* `wide/row_fold.rs:625-637` (`advance`: the round message is `[c, q]`, the linear term is `target − 2c − q`, the next
  target `c + x·(l + x·q)`), `:639-646` (`shrink`: top half folded onto the bottom, `l + x·(r − l)`), `:895-923`
  (`generator_at`: `m(z) + (zⁿ − 1)·p(z)`);
* `wide/wide_claim.rs:259-264` (`eq`: `point[0]` weighs the TOP bit of the row index, `1 − x` for 0, `x` for 1);
* `wide/row_fold/native/bat.rs:40-46` (`draw_field`: zero accepted when `allow_zero`), `:61-83` (`draws`: one scalar
  for the pending claim, then two independent draws `(a, u)` per position; `target' = scalar·pending + Σ_t (a_t·
  folded_source_t + u_t·U(at_t))`), `:103-148` (`generator_weights_with`: the generator of the SOURCE code at each
  position on the next message's folded-source cells and U cells), `:150-156` (`add_mask_target`);
* `wide/row_fold/switch.rs:156-205` (`pack`: the next message is `[folded data, carried pads, U's words, U's pads,
  fill]`);
* the accounting: `hashline/src/private_block/block_compact.rs:182-231` (`classifier_tower_error`, `tower_error_of`)
  and `hashline/src/private_block/token_io/classify_joint.rs:36-55` (`joint_error`): per tower,
  `2·(miss_src + miss_W2 + miss_W3) + miss_BASE + (Σ rounds·2^code_log + 2^code_log(BASE) + 4096)/p²`.

**The model.** A rung's code is the range of an injective linear encoder `enc : (μ → E) →ₗ (ι → E)` of minimum
distance `d`, `2e < d` (the RS instance is `Rung.rs_hyps`); the extension field `E` is `F_p²` and a W2/W3/W4 row is an
`F_p²` row (`Fp2::new(row[0], row[1])`). The committed matrix is FIXED before the rung's challenges (Merkle binding is
the existing random-oracle step); the decoded rows (`decodeRows`, `SoundGroups.lean`) are the EXTRACTED data. Every
lemma is a round of a round-by-round soundness argument, in the form of `FSOpening.lean`'s `opening_round0/1`: from a
DOOMED state, whatever the prover sends, the round's uniform challenge leads to a live state with probability at most
the round's error. The Fiat–Shamir lift (`RbrWide`) is not done here.

**What is proved.**
* `FoldGap`, `FoldGap.prob_le`: a fold round of ANY arity is a map `fold : rows → challenge → rows'`; its proximity
  bound is a count `B` of challenges that make a far table close. `shrinkT_foldGap` (the Rust's `shrink`, one line per
  round) and `binFold_gap` (the same on fixed row indices) get `B = N` from BCIKS20 Thm 4.1 (`mca_rsCode`). A denser
  fold (D89) supplies its own `FoldGap`; nothing below assumes arity 2.
* `quadRound`, `quadRound_natDegree`, `quadRound_sum`, `quadRound_eval`: `advance`'s round polynomial.
  `sumRound_escape`: one sumcheck round, any degree and any sum rule, `deg/|E|`.
* `binFold`, `binFold_eq`, `binFold_last`, `binFold_gap`, `rowEqWeight_eq_prod`: the binary schedule; after all `k`
  rounds every row is `Σ_b eq(ρ, b)·V_b`, the verifier's `folded_source` (`eq` top bit first, as `shrink` folds).
* `LaterRung`, `LaterRung.Ok`: one later rung, generic in the fold schedule `fs` (gap `B` per round), the true running
  sums `Phi` of the sumcheck of `ε·claim + U` (degree `deg` per round), and the switch's read-outs `src`, `upart` of
  the next message. The rung's four rounds, each from a DOOMED state:
  - `eps_round`: a false claim (`¬ Good`: the table far, or its claim false of the decoded rows) survives `ε` with
    probability `≤ 1/|E|`;
  - `fold_round`: each fold round, `≤ max(B, deg)/|E|` (a far table's fold becomes close, OR a false running target
    becomes true; the committed table decides which, so the two do not add);
  - `col_round`: the positions, `≤ (1 − (e + 1)/N)^t`: if the table was far, the folded word is far from EVERY
    codeword, in particular from the encoding of the next message's source part; if close and the pending claim is
    false of the decoded data, the next message's source part or U part differs from the decoded fold or the decoded U,
    so its encoding differs from the committed word in `≥ d − e ≥ e + 1` columns (ONE miss covers both relations);
  - `bat_round`, `nextVal_sub_nextTgt`: the batched next claim is the scalar-weighted pending claim plus the
    `(a, u)`-weighted generator claims (`bat.rs:61-83`); if any is false of the next message, it survives the
    independent draws with probability `≤ 1/|E|` (`batch_prob`). The next rung's statement is exactly this claim on
    the next committed matrix: **the code-switch claim binds the next rung.**
* `restRows`, `dataSum`, `uPre`, `uRun`, `uSumB`, `dataSum_step`, `uRun_step` (and `_zero`, `_last`): the TRUE running
  sums of the binary rung from its tables (the claim weights and the decoded rows folded by `binFold`; U's
  `c + Σ (a_j x_j + b_j x_j²)`), each round a quadratic with `P(0) + P(1)` the previous sum.
  `binLaterRung`, **`binLaterRung_ok`**: the binary later rung (`shrink`, `advance`, `eq`, `add_mask_target`) meets EVERY
  hypothesis of `LaterRung.Ok` with `B = N`, given only that its encoder is injective, of distance `d > 2e`, with
  BCIKS20's bound (`Rung.rs_hyps` for the RS code).
* `BaseRung`: BASE. `lambda_round`: `≤ A/|E|` (the λ line, CA for the row pair; a false claim with close rows `≤ 1`);
  `col_round`: `≤ (1 − (e + 1)/N)^t`.
* Error terms: `Rung.rs_hyps` (the RS code of a `Rung`, `K = width + pads`, degree `≤ K − 1`, radius
  `e = ⌊(N − K)/2⌋`: distance `N − K + 1 > 2e` and BCIKS20 with `N` bad values); `Rung.laterErr`, `Rung.baseErr`,
  `TowerGeom.provedLater` (the proved sums: `(k·N + 2)/p² + miss` per later rung, `N_B/p² + miss_B` at BASE) against
  `TowerGeom.allowanceLater` (the accounting's W2/W3/BASE terms; `allowance_split`): `provedLater_le` (generic, when
  `2/p² ≤ miss` at each middle rung), `blockTowerV2_provedLater_le`, `jointTower_provedLater_le`, and against the whole
  allowance `blockTowerV2_provedLater_le_allowance`, `jointTower_provedLater_le_allowance` (the installed numbers, by
  kernel arithmetic on naturals). DERIVED (exact rationals, `log2`): /2 block tower proved `2^-107.16` against the
  accounted `2^-107.14` (whole allowance `2^-104.01`); J proved `2^-106.28` against `2^-105.84` (allowance `2^-104.75`).

**KILL line (plan §4): not met.** Every step closes: the pending claim and the generator claims are linear in the
next message and are batched with independent draws drawn after the next root and the positions; the U row is in the
source tree, bound before `ε`; BASE's mask row is bound before `λ`. The accounting charges TWO column terms per folded
rung where the argument needs ONE (conservative), and the `2/p²` per later rung (`ε` and the batching) and the
sumcheck's `deg/p²` (absorbed in the exclusive fold-line term) sit inside the carried `4096/p²`.

Not covered here: the first rung (its masked fold over A and H, the source-claim batching, the base-field rows under
extension challenges); the concrete encoder `generator_at` (`enc` is a hypothesis: injective, of distance `d`, with
BCIKS20's bound; `Rung.rs_hyps` gives these for `rsCode`); that the next rung's claim (`nextVal`, linear in the next
message) is the weight table `generator_weights` computes (the Rust's NTT form, J5); the composition of the rounds
into one interactive bound and the Fiat–Shamir lift (`RbrWide`); Merkle extraction.
-/
import ZK60Formal.B6bTowerHiding
import ZK60Formal.SoundGroups
import ZK60Formal.SoundOpening

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-! ## Counting to probability -/

/-- A uniform draw lands in an event of at most `k` values with probability at most `k/|α|`. -/
theorem towerProb_le_of_cnt {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) {k : ℕ} (h : cnt P ≤ k) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | P a} ≤ (k : ℝ≥0∞) / Fintype.card α :=
  prob_le_of_card _ k h

/-- A degree-one equation `M + x·T = x·c + s` with `T ≠ c` has at most one root: probability `≤ 1/|E|`. -/
theorem towerProb_affine_le {E : Type} [Field E] [Fintype E] {T c M s : E} (h : T ≠ c) :
    (PMF.uniformOfFintype E).toOuterMeasure {x | M + x * T = x * c + s} ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  have hset : {x : E | M + x * T = x * c + s} = {x | (C (T - c) * X + C (M - s)).eval x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, eval_add, eval_mul, eval_C, eval_X]
    constructor <;> intro hx <;> linear_combination hx
  have hne : C (T - c) * X + C (M - s) ≠ 0 := by
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp at this
    exact h (sub_eq_zero.mp this)
  rw [hset]
  refine schwartzZippel hne ?_
  compute_degree

/-! ## A fold round, any arity -/

section Fold

variable {E ι : Type} [Field E] [Fintype ι]

/-- **One fold round, any arity.** `fold V x` folds the rows `R` of a table to the rows `R'` at the challenge `x`. The
round keeps distance with at most `B` bad challenges: if `V` is `e`-far from the interleaved code, at most `B` values of
`x` make `fold V x` `e`-close. The binary eq fold is a line and has `B = N` (`shrinkT_foldGap`, BCIKS20 Thm 4.1); a
denser fold (D89) supplies its own `B` (for instance a curve bound). -/
def FoldGap {R R' C : Type} [Finite C] (D : Submodule E (ι → E)) (e : ℕ)
    (fold : (R → ι → E) → C → R' → ι → E) (B : ℕ) : Prop :=
  ∀ V, ¬ Close D e V → cnt (fun x : C => Close D e (fold V x)) ≤ B

/-- A fold round with gap `B`: a far table becomes close with probability at most `B/|C|`. -/
theorem FoldGap.prob_le {R R' C : Type} [Fintype C] [Nonempty C] {D : Submodule E (ι → E)} {e B : ℕ}
    {fold : (R → ι → E) → C → R' → ι → E} (h : FoldGap D e fold B) {V : R → ι → E} (hV : ¬ Close D e V) :
    (PMF.uniformOfFintype C).toOuterMeasure {x | Close D e (fold V x)} ≤ (B : ℝ≥0∞) / Fintype.card C :=
  towerProb_le_of_cnt _ (h V hV)

/-- **The Rust's `shrink` is a line** (`row_fold.rs:639-646`): with correlated agreement for the interleaved code at
`A` bad values, one round keeps distance with `A` bad challenges. -/
theorem shrinkT_foldGap {n d e A : ℕ} [Finite E] {D : Submodule E (Fin n → E)}
    (hca : CAOn (Fin d → Bool) D e A) :
    FoldGap D e (fun (V : BitTab E (d + 1) n) (x : E) => shrinkT x V) A := by
  intro V hfar
  have hpair : ¬ Close D e (Sum.elim (fun b => V (Fin.cons false b))
      (fun b => V (Fin.cons true b) - V (Fin.cons false b))) := by
    rintro ⟨S, hS, hf⟩
    refine hfar ⟨S, hS, fun b => ?_⟩
    obtain ⟨β, t, rfl⟩ : ∃ β t, b = Fin.cons β t := ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    cases β
    · exact hf (Sum.inl t)
    · have h := (agreeOn D S).add_mem (hf (Sum.inl t)) (hf (Sum.inr t))
      simpa using h
  refine le_trans (cnt_mono fun x hx => ?_) (hca _ _ hpair)
  have heq : (fun b => V (Fin.cons false b) + x • (V (Fin.cons true b) - V (Fin.cons false b)))
      = shrinkT x V := by
    funext b c
    simp [shrinkT, smul_eq_mul]
  rw [heq]
  exact hx

/-- A table whose rows are all one word `w` is close exactly when `w` is. -/
theorem close_const_iff {R : Type} [Nonempty R] {D : Submodule E (ι → E)} {e : ℕ} {V : R → ι → E} {w : ι → E}
    (hV : ∀ b, V b = w) : Close D e V ↔ Close D e (fun _ : Unit => w) := by
  constructor
  · rintro ⟨S, hS, hf⟩
    exact ⟨S, hS, fun _ => (hV (Classical.arbitrary R)) ▸ hf _⟩
  · rintro ⟨S, hS, hf⟩
    exact ⟨S, hS, fun b => (hV b).symm ▸ hf ()⟩

end Fold

/-! ## The sumcheck round -/

section Sumcheck

variable {E : Type} [Field E]

/-- `advance`'s round polynomial (`row_fold.rs:625-637`): from the message `[c, q]` and the running target `T`,
`c + l·X + q·X²` with `l = T − 2c − q`. -/
noncomputable def quadRound (m : E × E) (T : E) : E[X] :=
  C m.1 + C (T - 2 * m.1 - m.2) * X + C m.2 * X ^ 2

/-- The binary cube's sum rule: `P(0) + P(1)`. -/
def quadSum (P : E[X]) : E := P.eval 0 + P.eval 1

theorem quadRound_natDegree (m : E × E) (T : E) : (quadRound m T).natDegree ≤ 2 := by
  unfold quadRound
  compute_degree

theorem quadRound_sum (m : E × E) (T : E) : quadSum (quadRound m T) = T := by
  simp only [quadSum, quadRound, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- The next target is `advance`'s (`foldRoundAt`, `B6bTowerHiding.lean`). -/
theorem quadRound_eval (m : E × E) (T x : E) :
    (quadRound m T).eval x = foldRoundAt (m.1, T - 2 * m.1 - m.2, m.2) x := by
  simp only [quadRound, foldRoundAt, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- **One sumcheck round, any degree and any sum rule.** If the running target `T` is not the sum (`sumH`) of the true
round polynomial `P` (degree `≤ deg`), then whatever message the prover sends, its round polynomial `rp m T` (whose sum
is `T`) agrees with `P` at a uniform point with probability at most `deg/|E|`. -/
theorem sumRound_escape [Fintype E] {Msg : Type} (sumH : E[X] → E) (rp : Msg → E → E[X]) {deg : ℕ}
    (hdeg : ∀ m T, (rp m T).natDegree ≤ deg) (hsum : ∀ m T, sumH (rp m T) = T)
    {P : E[X]} (hP : P.natDegree ≤ deg) {T : E} (hT : T ≠ sumH P) (m : Msg) :
    (PMF.uniformOfFintype E).toOuterMeasure {x | (rp m T).eval x = P.eval x} ≤ (deg : ℝ≥0∞) / Fintype.card E := by
  have hne : rp m T ≠ P := fun h => hT (by rw [← hsum m T, h])
  exact schwartzZippel_ne hne (hdeg m T) hP

end Sumcheck


/-! ## The binary fold on fixed row indices -/

section BinFold

variable {E ι : Type} [Field E]

/-- The weight of a bit at a challenge: `r` for 1, `1 − r` for 0 (`eq`, `wide_claim.rs:259-264`). -/
def bitW (r : E) (β : Bool) : E := if β then r else 1 - r

/-- **The binary schedule on fixed row indices.** After `i` rounds the table keeps its `k` index bits; round `i` folds
bit `i` (bit 0 the top bit, as `shrink` folds the top half first) at `ρ i`: `l + ρ_i·(r − l)`. Rows that differ only
in folded bits are equal. -/
def binFold {k : ℕ} : ℕ → (ℕ → E) → ((Fin k → Bool) → ι → E) → (Fin k → Bool) → ι → E
  | 0, _, V => V
  | i + 1, ρ, V => fun b =>
    if h : i < k then
      binFold i ρ V (Function.update b ⟨i, h⟩ false)
        + ρ i • (binFold i ρ V (Function.update b ⟨i, h⟩ true) - binFold i ρ V (Function.update b ⟨i, h⟩ false))
    else binFold i ρ V b

/-- The weight of row `b'` in row `b` after `i` rounds: `Π_{j<i} w(ρ_j, b'_j)` times "`b'` agrees with `b` beyond". -/
def binWt {k : ℕ} (i : ℕ) (ρ : ℕ → E) (b b' : Fin k → Bool) : E :=
  ∏ j : Fin k, if (j : ℕ) < i then bitW (ρ j) (b' j) else if b' j = b j then 1 else 0

/-- `binFold i` reads only `ρ_0, …, ρ_{i−1}`. -/
theorem binFold_congr {k : ℕ} : ∀ (i : ℕ) (ρ ρ' : ℕ → E), (∀ j, j < i → ρ j = ρ' j) →
    ∀ V : (Fin k → Bool) → ι → E, binFold i ρ V = binFold i ρ' V
  | 0, _, _, _, _ => rfl
  | i + 1, ρ, ρ', h, V => by
    funext b
    have ih := binFold_congr i ρ ρ' (fun j hj => h j (by omega)) V
    simp only [binFold, ih, h i (by omega)]

/-- One round of the weights: `w_{i+1}(b) = (1 − ρ_i)·w_i(b[i := 0]) + ρ_i·w_i(b[i := 1])`. -/
theorem binWt_succ {k : ℕ} (i : ℕ) (hi : i < k) (ρ : ℕ → E) (b b' : Fin k → Bool) :
    binWt (i + 1) ρ b b' = (1 - ρ i) * binWt i ρ (Function.update b ⟨i, hi⟩ false) b'
      + ρ i * binWt i ρ (Function.update b ⟨i, hi⟩ true) b' := by
  classical
  set j0 : Fin k := ⟨i, hi⟩ with hj0
  have hsplit : ∀ (i' : ℕ) (b0 : Fin k → Bool), binWt i' ρ b0 b'
      = (if i < i' then bitW (ρ i) (b' j0) else if b' j0 = b0 j0 then 1 else 0)
        * ∏ j ∈ ({j0}ᶜ : Finset (Fin k)),
          (if (j : ℕ) < i' then bitW (ρ j) (b' j) else if b' j = b0 j then 1 else 0) := by
    intro i' b0
    unfold binWt
    rw [Fintype.prod_eq_mul_prod_compl j0]
  have hrest : ∀ β : Bool, ∏ j ∈ ({j0}ᶜ : Finset (Fin k)),
      (if (j : ℕ) < i then bitW (ρ j) (b' j) else if b' j = Function.update b j0 β j then 1 else 0)
      = ∏ j ∈ ({j0}ᶜ : Finset (Fin k)),
      (if (j : ℕ) < i + 1 then bitW (ρ j) (b' j) else if b' j = b j then 1 else 0) := by
    intro β
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ j0 := by simpa using hj
    have hval : (j : ℕ) ≠ i := fun h => hne (Fin.ext h)
    have hlt : ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) := by omega
    simp only [Function.update_of_ne hne, hlt]
  rw [hsplit, hsplit, hsplit, hrest false, hrest true]
  simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Function.update_self]
  cases h : b' j0 <;> simp [bitW]

/-- **The closed form**: row `b` after `i ≤ k` rounds is `Σ_{b'} binWt i ρ b b' • V b'`. -/
theorem binFold_eq {k : ℕ} : ∀ (i : ℕ), i ≤ k → ∀ (ρ : ℕ → E) (V : (Fin k → Bool) → ι → E) (b : Fin k → Bool),
    binFold i ρ V b = ∑ b', binWt i ρ b b' • V b'
  | 0, _, ρ, V, b => by
    classical
    have hw : ∀ b', binWt (k := k) 0 ρ b b' = if b' = b then 1 else 0 := by
      intro b'
      unfold binWt
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [Fintype.prod_boole]
      simp only [← funext_iff]
    simp [binFold, hw]
  | i + 1, hi, ρ, V, b => by
    have hik : i < k := by omega
    have ih : ∀ (ρ : ℕ → E) (V : (Fin k → Bool) → ι → E) (b : Fin k → Bool),
        binFold i ρ V b = ∑ b', binWt i ρ b b' • V b' := binFold_eq i (by omega)
    simp only [binFold, hik, ↓reduceDIte, ih]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [binWt_succ i hik]
    simp only [add_smul, mul_smul, sub_smul, one_smul, smul_sub]
    abel

/-- **After all `k` rounds every row is the eq-weighted sum** `Σ_{b'} Π_j w(ρ_j, b'_j) • V b'`. -/
theorem binFold_last {k : ℕ} (ρ : ℕ → E) (V : (Fin k → Bool) → ι → E) (b : Fin k → Bool) :
    binFold k ρ V b = ∑ b', (∏ j : Fin k, bitW (ρ j) (b' j)) • V b' := by
  rw [binFold_eq k le_rfl]
  refine Finset.sum_congr rfl fun b' _ => ?_
  unfold binWt
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]

/-- The eq weight of `B6bTowerHiding.lean` (`rowEqWeight`, top bit first) is the product of the bit weights. -/
theorem rowEqWeight_eq_prod : ∀ (k : ℕ) (ρ : ℕ → E) (b : Fin k → Bool),
    rowEqWeight k ρ b = ∏ j : Fin k, bitW (ρ j) (b j)
  | 0, _, _ => by simp [rowEqWeight]
  | k + 1, ρ, b => by
    rw [rowEqWeight, rowEqWeight_eq_prod k, Fin.prod_univ_succ]
    rfl

/-- **Each binary round keeps distance** with the interleaved code's correlated agreement: if the table after `i`
rounds is far, at most `A` values of `ρ_i` make the next one close. -/
theorem binFold_gap [Fintype ι] [Finite E] {k e A : ℕ} {D : Submodule E (ι → E)}
    (hca : CAOn (Fin k → Bool) D e A) (i : ℕ) (hi : i < k) (ρ : ℕ → E) (V : (Fin k → Bool) → ι → E)
    (hfar : ¬ Close D e (binFold i ρ V)) :
    cnt (fun x : E => Close D e (binFold (i + 1) (Function.update ρ i x) V)) ≤ A := by
  set j0 : Fin k := ⟨i, hi⟩ with hj0
  set W := binFold i ρ V with hW
  have hpair : ¬ Close D e (Sum.elim (fun b => W (Function.update b j0 false))
      (fun b => W (Function.update b j0 true) - W (Function.update b j0 false))) := by
    rintro ⟨S, hS, hf⟩
    refine hfar ⟨S, hS, fun b => ?_⟩
    cases h : b j0
    · have hb : Function.update b j0 false = b := by rw [← h]; exact Function.update_eq_self j0 b
      have := hf (Sum.inl b)
      simpa [hb] using this
    · have hb : Function.update b j0 true = b := by rw [← h]; exact Function.update_eq_self j0 b
      have := (agreeOn D S).add_mem (hf (Sum.inl b)) (hf (Sum.inr b))
      simpa [hb] using this
  refine le_trans (cnt_mono fun x hx => ?_) (hca _ _ hpair)
  have hc : binFold i (Function.update ρ i x) V = W :=
    binFold_congr i _ _ (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _) V
  have heq : binFold (i + 1) (Function.update ρ i x) V
      = fun b => W (Function.update b j0 false) + x • (W (Function.update b j0 true) - W (Function.update b j0 false)) := by
    funext b
    simp only [binFold, hi, ↓reduceDIte, hc, Function.update_self, hj0]
  rw [heq] at hx
  exact hx

end BinFold

/-! ## A later rung (W2 → W3, W3 → BASE) -/

section Later

/-- **One later rung, as its verifier replays it** (`Transition::replay`, `tower.rs:157-241`), generic in:
* the code: the injective encoder `enc` of one source row (message and pads `μ`) onto the source domain `ι`, radius `e`;
* the fold: `fs i ρ V` is the source table after `i` of the `k` fold rounds (any arity; one challenge per round) and
  `L ρ` the final row weights (`eq(ρ, ·)`); `folded ρ V = Σ_b L ρ b • V b` is the verifier's `folded_source`;
* the sumcheck of `ε·claim + U` over the rows: `Phi ε X Uh i ρ` is the TRUE running sum after `i` rounds for the
  decoded rows `X` and decoded U `Uh`; `rp m T` is the round polynomial of the prover's message `m` at the running target
  `T` (`quadRound` in the Rust), `sumH` the sum rule (`quadSum`), `deg` its degree;
* the claim `claim` on the decoded rows (the batched claim the previous rung handed down), U's total `uSum`, the
  folded coefficient functional `fin ρ` and U's value `uEv ρ` (`add_mask_target`);
* the switch: `src y` (folded data and carried pads) and `upart y` (U's words and pads) read off the next message `y`
  (`switch.rs:156-205`). -/
structure LaterRung (E ι μ ν R Msg : Type) [Field E] where
  enc : (μ → E) →ₗ[E] (ι → E)
  e : ℕ
  k : ℕ
  fs : ℕ → (ℕ → E) → (R → ι → E) → R → ι → E
  L : (ℕ → E) → R → E
  claim : (R → μ → E) → E
  uSum : (μ → E) → E
  fin : (ℕ → E) → (μ → E) → E
  uEv : (ℕ → E) → (μ → E) → E
  Phi : E → (R → μ → E) → (μ → E) → ℕ → (ℕ → E) → E
  sumH : E[X] → E
  rp : Msg → E → E[X]
  deg : ℕ
  src : (ν → E) → μ → E
  upart : (ν → E) → μ → E

namespace LaterRung

variable {E ι μ ν R Msg : Type} [Field E] [Fintype ι] [Fintype R] (G : LaterRung E ι μ ν R Msg)

/-- The source code. -/
abbrev code : Submodule E (ι → E) := LinearMap.range G.enc

/-- The decoded (extracted) source rows. -/
noncomputable def dec (V : R → ι → E) : R → μ → E := decodeRows G.enc G.e V

/-- The decoded U row. -/
noncomputable def decU (u : ι → E) : μ → E := decodeRows G.enc G.e (fun _ : Unit => u) ()

/-- The verifier's folded source word, `Σ_b L(ρ, b)·V_b`. -/
def folded (ρ : ℕ → E) (V : R → ι → E) : ι → E := ∑ b, G.L ρ b • V b

/-- **The rung's statement is true**: the source table is close and its claim holds of the decoded rows. -/
def Good (V : R → ι → E) (T : E) : Prop := Close G.code G.e V ∧ G.claim (G.dec V) = T

/-- **Alive after `ε` (`i = 0`, running target `mask_sum + ε·T`) and after fold round `i`**: the table and U are close
and the running target is the true running sum, or the table is far and its fold so far is close. -/
def AliveFold (V : R → ι → E) (u : ι → E) (ε : E) (i : ℕ) (ρ : ℕ → E) (tgt : E) : Prop :=
  (Close G.code G.e V ∧ Close G.code G.e (fun _ : Unit => u) ∧ tgt = G.Phi ε (G.dec V) (G.decU u) i ρ)
    ∨ (¬ Close G.code G.e V ∧ Close G.code G.e (G.fs i ρ V))

/-- The pending claim's functional on the next message (`scale·coeff` on the folded data, `add_mask_target` on U). -/
def pend (ε : E) (ρ : ℕ → E) (y : ν → E) : E := ε * G.fin ρ (G.src y) + G.uEv ρ (G.upart y)

/-- **Alive after the positions**: at every position the next message's source part and U part encode to the folded
source and the U row, and the pending claim holds of the next message. -/
def AliveCol (V : R → ι → E) (u : ι → E) (ε : E) (ρ : ℕ → E) (tgt : E) (y : ν → E) {t : ℕ} (J : Fin t → ι) : Prop :=
  (∀ q, G.enc (G.src y) (J q) = G.folded ρ V (J q) ∧ G.enc (G.upart y) (J q) = u (J q)) ∧ G.pend ε ρ y = tgt

/-- The batched relations, each as its value on `y` minus its target: the pending claim, and at each position the
folded-source and U generator claims. -/
def comps (V : R → ι → E) (u : ι → E) (ε : E) (ρ : ℕ → E) (tgt : E) (y : ν → E) {t : ℕ} (J : Fin t → ι) :
    Option (Fin t × Bool) → E
  | none => G.pend ε ρ y - tgt
  | some (q, false) => G.enc (G.src y) (J q) - G.folded ρ V (J q)
  | some (q, true) => G.enc (G.upart y) (J q) - u (J q)

/-- **The next rung's claim on its message `y`** (`bat.rs:61-83`, `:103-156`): the scalar draw on the pending claim, the
`(a, u)` draws of each position on its two generator claims. -/
def nextVal (ε : E) (ρ : ℕ → E) (y : ν → E) {t : ℕ} (J : Fin t → ι)
    (β : Option (Fin t × Bool) → E) : E :=
  β none * G.pend ε ρ y
    + ∑ q, (β (some (q, false)) * G.enc (G.src y) (J q) + β (some (q, true)) * G.enc (G.upart y) (J q))

/-- **The next rung's target** (`draws.target`). -/
def nextTgt (V : R → ι → E) (u : ι → E) (ρ : ℕ → E) (tgt : E) {t : ℕ} (J : Fin t → ι)
    (β : Option (Fin t × Bool) → E) : E :=
  β none * tgt + ∑ q, (β (some (q, false)) * G.folded ρ V (J q) + β (some (q, true)) * u (J q))

/-- **The hypotheses of a later rung** with fold gap `B` and code distance `d`. -/
structure Ok [Finite E] (d B : ℕ) : Prop where
  inj : Function.Injective G.enc
  dist : MinDist G.code d
  radius : 2 * G.e < d
  fs0 : ∀ ρ V, G.fs 0 ρ V = V
  gap : ∀ i, i < G.k → ∀ ρ V, ¬ Close G.code G.e (G.fs i ρ V) →
    cnt (fun x : E => Close G.code G.e (G.fs (i + 1) (Function.update ρ i x) V)) ≤ B
  last : ∀ ρ V b, G.fs G.k ρ V b = G.folded ρ V
  phi0 : ∀ ε X Uh ρ, G.Phi ε X Uh 0 ρ = ε * G.claim X + G.uSum Uh
  phiStep : ∀ ε X Uh i, i < G.k → ∀ ρ, ∃ P : E[X], P.natDegree ≤ G.deg ∧
    (∀ x, G.Phi ε X Uh (i + 1) (Function.update ρ i x) = P.eval x) ∧ G.Phi ε X Uh i ρ = G.sumH P
  phiLast : ∀ ε X Uh ρ, G.Phi ε X Uh G.k ρ = ε * G.fin ρ (∑ b, G.L ρ b • X b) + G.uEv ρ Uh
  rpDeg : ∀ m T, (G.rp m T).natDegree ≤ G.deg
  rpSum : ∀ m T, G.sumH (G.rp m T) = T

/-- **Round `ε`.** A false statement survives `ε` with probability at most `1/|E|`, whatever U sum the prover sent. -/
theorem eps_round [Fintype E] {d B : ℕ} (hG : G.Ok d B) {V : R → ι → E} {T : E} (hng : ¬ G.Good V T)
    (u : ι → E) (M : E) (ρ : ℕ → E) :
    (PMF.uniformOfFintype E).toOuterMeasure {ε | G.AliveFold V u ε 0 ρ (M + ε * T)}
      ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  by_cases hV : Close G.code G.e V
  · by_cases hu : Close G.code G.e (fun _ : Unit => u)
    · have hc : T ≠ G.claim (G.dec V) := fun h => hng ⟨hV, h.symm⟩
      refine le_trans (MeasureTheory.measure_mono fun ε hε => ?_)
        (towerProb_affine_le (M := M) (s := G.uSum (G.decU u)) hc)
      simp only [Set.mem_ofPred_eq, AliveFold] at hε ⊢
      rcases hε with ⟨-, -, h⟩ | ⟨h, -⟩
      · rw [h, hG.phi0]
      · exact absurd hV h
    · refine prob_le_of_forall_not (fun ε hε => ?_) _
      simp only [AliveFold] at hε
      rcases hε with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact hu h
      · exact h hV
  · refine prob_le_of_forall_not (fun ε hε => ?_) _
    simp only [AliveFold, hG.fs0] at hε
    rcases hε with ⟨h, -⟩ | ⟨-, h⟩
    · exact hV h
    · exact hV h

/-- **A fold round.** From a dead state, whatever round message the prover sends, the round's challenge revives it
with probability at most `max(B, deg)/|E|`: a far table's fold becomes close (`B`), or a false running target becomes
true (`deg`); the committed table decides which, so the two do not add. -/
theorem fold_round [Fintype E] {d B : ℕ} (hG : G.Ok d B) {V : R → ι → E} {u : ι → E} {ε : E} {i : ℕ}
    (hi : i < G.k) {ρ : ℕ → E} {tgt : E} (hdead : ¬ G.AliveFold V u ε i ρ tgt) (m : Msg) :
    (PMF.uniformOfFintype E).toOuterMeasure
        {x | G.AliveFold V u ε (i + 1) (Function.update ρ i x) ((G.rp m tgt).eval x)}
      ≤ ((max B G.deg : ℕ) : ℝ≥0∞) / Fintype.card E := by
  by_cases hV : Close G.code G.e V
  · by_cases hu : Close G.code G.e (fun _ : Unit => u)
    · obtain ⟨P, hPd, hPx, hPs⟩ := hG.phiStep ε (G.dec V) (G.decU u) i hi ρ
      have hT : tgt ≠ G.sumH P := fun h => hdead (Or.inl ⟨hV, hu, h.trans hPs.symm⟩)
      refine le_trans (MeasureTheory.measure_mono fun x hx => ?_)
        (le_trans (sumRound_escape G.sumH G.rp hG.rpDeg hG.rpSum hPd hT m)
          (ENNReal.div_le_div_right (by exact_mod_cast le_max_right _ _) _))
      simp only [Set.mem_ofPred_eq, AliveFold] at hx ⊢
      rcases hx with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h.trans (hPx x)
      · exact absurd hV h
    · refine prob_le_of_forall_not (fun x hx => ?_) _
      simp only [AliveFold] at hx
      rcases hx with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact hu h
      · exact h hV
  · have hfar : ¬ Close G.code G.e (G.fs i ρ V) := fun h => hdead (Or.inr ⟨hV, h⟩)
    refine le_trans (MeasureTheory.measure_mono fun x hx => ?_)
      (le_trans (towerProb_le_of_cnt _ (hG.gap i hi ρ V hfar))
        (ENNReal.div_le_div_right (by exact_mod_cast le_max_left _ _) _))
    simp only [Set.mem_ofPred_eq, AliveFold] at hx
    rcases hx with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hV
    · exact h

/-- **The positions.** From a dead state after the last fold round, whatever next message the prover committed (its
decoding `y`), `t` uniform positions on the source domain pass every generator check and leave the pending claim true
with probability at most `((N − (e + 1))/N)^t`: ONE column term. -/
theorem col_round [Nonempty R] [DecidableEq ι] [Nonempty ι] [DecidableEq E] {d B : ℕ} [Finite E] (hG : G.Ok d B)
    {V : R → ι → E} {u : ι → E} {ε : E} {ρ : ℕ → E} {tgt : E} (hdead : ¬ G.AliveFold V u ε G.k ρ tgt)
    (y : ν → E) (t : ℕ) :
    (PMF.uniformOfFintype (Fin t → ι)).toOuterMeasure {J | G.AliveCol V u ε ρ tgt y J}
      ≤ (((Fintype.card ι - (G.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t := by
  classical
  have key : ∀ (w c : ι → E), G.e + 1 ≤ (univ.filter fun j => c j ≠ w j).card →
      (∀ J : Fin t → ι, G.AliveCol V u ε ρ tgt y J → ∀ q, c (J q) = w (J q)) →
      (PMF.uniformOfFintype (Fin t → ι)).toOuterMeasure {J | G.AliveCol V u ε ρ tgt y J}
        ≤ (((Fintype.card ι - (G.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t :=
    fun w c hc hJ => le_trans (MeasureTheory.measure_mono fun J hJ' => hJ J hJ') (column_test_sound c w hc t)
  have hr := hG.radius
  by_cases hV : Close G.code G.e V
  · by_cases hu : Close G.code G.e (fun _ : Unit => u)
    · have hT : tgt ≠ G.Phi ε (G.dec V) (G.decU u) G.k ρ := fun h => hdead (Or.inl ⟨hV, hu, h⟩)
      rw [hG.phiLast] at hT
      obtain ⟨hVc, S, hS, hUV⟩ := closeTable_spec hV
      obtain ⟨huc, S', hS', hUu⟩ := closeTable_spec hu
      have hencV : ∀ b, G.enc (G.dec V b) = closeTable G.code G.e V b := fun b => enc_decodeWord G.enc (hVc b)
      have hencU : G.enc (G.decU u) = closeTable G.code G.e (fun _ : Unit => u) () :=
        enc_decodeWord G.enc (huc ())
      by_cases hsrc : G.src y = ∑ b, G.L ρ b • G.dec V b
      · by_cases hup : G.upart y = G.decU u
        · refine prob_le_of_forall_not (fun J hJ => hT ?_) _
          have h2 := hJ.2
          simp only [pend, hsrc, hup] at h2
          exact h2.symm
        · refine key u (G.enc (G.upart y)) ?_ (fun J hJ q => (hJ.1 q).2)
          have := le_card_ne_add hG.dist (LinearMap.mem_range_self G.enc (G.upart y)) (huc ())
            (fun h => hup (hG.inj (h.trans hencU.symm))) hS' (fun j hj => hUu j hj ())
          omega
      · have hcomb : G.enc (∑ b, G.L ρ b • G.dec V b) = ∑ b, G.L ρ b • closeTable G.code G.e V b := by
          simp only [map_sum, map_smul, hencV]
        have hmem : ∑ b, G.L ρ b • closeTable G.code G.e V b ∈ G.code :=
          hcomb ▸ LinearMap.mem_range_self G.enc _
        have hagree : ∀ j ∈ S, G.folded ρ V j = (∑ b, G.L ρ b • closeTable G.code G.e V b) j := by
          intro j hj
          simp only [folded, Finset.sum_apply, Pi.smul_apply, hUV j hj]
        refine key (G.folded ρ V) (G.enc (G.src y)) ?_ (fun J hJ q => (hJ.1 q).1)
        have := le_card_ne_add hG.dist (LinearMap.mem_range_self G.enc (G.src y)) hmem
          (fun h => hsrc (hG.inj (h.trans hcomb.symm))) hS hagree
        omega
    · refine key u (G.enc (G.upart y)) ?_ (fun J hJ q => (hJ.1 q).2)
      by_contra hlt
      exact hu (close_of_card_ne_le (LinearMap.mem_range_self G.enc (G.upart y)) (by omega))
  · have hfar : ¬ Close G.code G.e (fun _ : Unit => G.folded ρ V) := by
      rw [← close_const_iff (fun b => hG.last ρ V b)]
      exact fun h => hdead (Or.inr ⟨hV, h⟩)
    refine key (G.folded ρ V) (G.enc (G.src y)) ?_ (fun J hJ q => (hJ.1 q).1)
    by_contra hlt
    exact hfar (close_of_card_ne_le (LinearMap.mem_range_self G.enc (G.src y)) (by omega))

omit [Fintype ι] in
/-- The next claim minus its target is the draws' combination of the batched relations. -/
theorem nextVal_sub_nextTgt (V : R → ι → E) (u : ι → E) (ε : E) (ρ : ℕ → E) (tgt : E) (y : ν → E) {t : ℕ}
    (J : Fin t → ι) (β : Option (Fin t × Bool) → E) :
    G.nextVal ε ρ y J β - G.nextTgt V u ρ tgt J β = ∑ o, β o * G.comps V u ε ρ tgt y J o := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, comps, nextVal, nextTgt]
  have h : ∑ q, (β (some (q, false)) * G.enc (G.src y) (J q) + β (some (q, true)) * G.enc (G.upart y) (J q))
      - ∑ q, (β (some (q, false)) * G.folded ρ V (J q) + β (some (q, true)) * u (J q))
      = ∑ q, (β (some (q, true)) * (G.enc (G.upart y) (J q) - u (J q))
          + β (some (q, false)) * (G.enc (G.src y) (J q) - G.folded ρ V (J q))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  linear_combination h

omit [Fintype ι] in
/-- **The batching.** From a dead state after the positions (some batched relation false of the next message), the
independent draws make the next rung's claim true of that message with probability at most `1/|E|`. So the next rung
starts doomed: **the code-switch claim binds the next rung.** -/
theorem bat_round [Fintype E] [DecidableEq E] {V : R → ι → E} {u : ι → E} {ε : E} {ρ : ℕ → E} {tgt : E}
    {y : ν → E} {t : ℕ} {J : Fin t → ι} (hdead : ¬ G.AliveCol V u ε ρ tgt y J) :
    (PMF.uniformOfFintype (Option (Fin t × Bool) → E)).toOuterMeasure
        {β | G.nextVal ε ρ y J β = G.nextTgt V u ρ tgt J β}
      ≤ (1 : ℝ≥0∞) / Fintype.card E := by
  classical
  have hex : ∃ o, G.comps V u ε ρ tgt y J o ≠ 0 := by
    by_contra hno
    have hz : ∀ o, G.comps V u ε ρ tgt y J o = 0 := fun o => by
      by_contra h
      exact hno ⟨o, h⟩
    apply hdead
    refine ⟨fun q => ⟨?_, ?_⟩, ?_⟩
    · have h := hz (some (q, false))
      simp only [comps] at h
      exact sub_eq_zero.mp h
    · have h := hz (some (q, true))
      simp only [comps] at h
      exact sub_eq_zero.mp h
    · have h := hz none
      simp only [comps] at h
      exact sub_eq_zero.mp h
  refine le_trans (MeasureTheory.measure_mono fun β hβ => ?_) (batch_prob _ hex)
  show ∑ o, β o * G.comps V u ε ρ tgt y J o = 0
  rw [← nextVal_sub_nextTgt]
  exact sub_eq_zero.mpr hβ

end LaterRung

end Later

/-! ## The binary later rung: the true running sums from the tables, and its hypotheses discharged -/

section BinRung

variable {E μ : Type} [Field E]

/-- The rows not yet folded after `i` rounds, one representative each: the first `i` bits are zero. -/
def restRows (k i : ℕ) : Finset (Fin k → Bool) := univ.filter fun b => ∀ j : Fin k, (j : ℕ) < i → b j = false

variable [Fintype μ]

/-- **The true running data sum after `i` rounds**: `Σ_{rest rows} Σ_c W_i(b)_c · X_i(b)_c`, the coefficient table `W`
and the data `X` both folded `i` times at `ρ` (`product_round` after `i` shrinks). -/
def dataSum {k : ℕ} (i : ℕ) (ρ : ℕ → E) (W X : (Fin k → Bool) → μ → E) : E :=
  ∑ b ∈ restRows k i, ∑ c, binFold i ρ W b c * binFold i ρ X b c

/-- `Mask::prefix` (`uPrefix` of `B6bTowerHiding.lean`, words read by `uw`). -/
def uPre (uw : ℕ → E) (ρ : ℕ → E) (i : ℕ) : E :=
  uw 0 + ∑ j ∈ range i, ρ j * (uw (2 * j + 1) + uw (2 * j + 2) * ρ j)

/-- **U's true running sum after `i` of `k` rounds**: `U(x) = c + Σ (a_j x_j + b_j x_j²)` summed over the remaining
cube with the first `i` variables at `ρ`. -/
def uRun (k : ℕ) (uw : ℕ → E) (i : ℕ) (ρ : ℕ → E) : E :=
  2 ^ (k - i) * uPre uw ρ i + ∑ j ∈ Ico i k, 2 ^ (k - i - 1) * (uw (2 * j + 1) + uw (2 * j + 2))

/-- U's cube total. -/
def uSumB (k : ℕ) (uw : ℕ → E) : E := 2 ^ k * uw 0 + ∑ j ∈ range k, 2 ^ (k - 1) * (uw (2 * j + 1) + uw (2 * j + 2))

theorem restRows_zero (k : ℕ) : restRows k 0 = univ := by
  ext b
  simp [restRows]

theorem restRows_last (k : ℕ) : restRows k k = {fun _ => false} := by
  ext b
  simp only [restRows, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    funext j
    exact h j j.isLt
  · rintro rfl j _
    rfl

theorem dataSum_zero {k : ℕ} (ρ : ℕ → E) (W X : (Fin k → Bool) → μ → E) :
    dataSum 0 ρ W X = ∑ b, ∑ c, W b c * X b c := by
  simp only [dataSum, restRows_zero]
  rfl

theorem dataSum_last {k : ℕ} (ρ : ℕ → E) (W X : (Fin k → Bool) → μ → E) :
    dataSum k ρ W X = ∑ c, (∑ b, (∏ j : Fin k, bitW (ρ j) (b j)) * W b c)
      * (∑ b, (∏ j : Fin k, bitW (ρ j) (b j)) • X b) c := by
  simp only [dataSum, restRows_last, sum_singleton, binFold_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- One step of the rest rows: those with bit `i` zero are the next rest rows, those with bit `i` one are their images. -/
theorem sum_restRows_succ {k : ℕ} (i : ℕ) (hi : i < k) (g : (Fin k → Bool) → E) :
    ∑ b ∈ restRows k i, g b
      = ∑ b ∈ restRows k (i + 1), (g b + g (Function.update b ⟨i, hi⟩ true)) := by
  classical
  set j0 : Fin k := ⟨i, hi⟩ with hj0
  rw [← Finset.sum_filter_add_sum_filter_not (restRows k i) (fun b => b j0 = false), Finset.sum_add_distrib]
  have hlo : (restRows k i).filter (fun b => b j0 = false) = restRows k (i + 1) := by
    ext b
    simp only [restRows, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h0⟩ j hj
      by_cases hji : (j : ℕ) = i
      · have : j = j0 := Fin.ext hji
        rw [this]
        exact h0
      · exact h j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h j0 (by simp [hj0])⟩
  rw [hlo]
  congr 1
  refine Finset.sum_nbij' (fun b => Function.update b j0 false) (fun b => Function.update b j0 true) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [restRows, mem_filter, mem_univ, true_and] at hb ⊢
    intro j hj
    by_cases hji : (j : ℕ) = i
    · have : j = j0 := Fin.ext hji
      rw [this, Function.update_self]
    · rw [Function.update_of_ne (fun h => hji (by rw [h])), hb.1 j (by omega)]
  · intro b hb
    simp only [restRows, mem_filter, mem_univ, true_and] at hb ⊢
    refine ⟨fun j hj => ?_, by simp⟩
    rw [Function.update_of_ne (fun h => by rw [h] at hj; simp [hj0] at hj), hb j (by omega)]
  · intro b hb
    simp only [restRows, mem_filter, mem_univ, true_and] at hb
    have h1 : b j0 = true := by simpa using hb.2
    rw [Function.update_idem, ← h1, Function.update_eq_self]
  · intro b hb
    simp only [restRows, mem_filter, mem_univ, true_and] at hb
    have h0 : b j0 = false := hb j0 (by simp [hj0])
    rw [Function.update_idem, ← h0, Function.update_eq_self]
  · intro b hb
    simp only [restRows, mem_filter, mem_univ, true_and] at hb
    have h1 : b j0 = true := by simpa using hb.2
    rw [Function.update_idem, ← h1, Function.update_eq_self]

/-- **The data sum's round is a quadratic**: after round `i` its value at `ρ_i = x` is a polynomial of degree `≤ 2` in
`x` whose `P(0) + P(1)` is the running sum before the round. -/
theorem dataSum_step {k : ℕ} (i : ℕ) (hi : i < k) (ρ : ℕ → E) (W X : (Fin k → Bool) → μ → E) :
    ∃ P : E[X], P.natDegree ≤ 2 ∧ (∀ x, dataSum (i + 1) (Function.update ρ i x) W X = P.eval x)
      ∧ dataSum i ρ W X = quadSum P := by
  classical
  set j0 : Fin k := ⟨i, hi⟩ with hj0
  set w0 := binFold i ρ W
  set x0 := binFold i ρ X
  refine ⟨∑ b ∈ restRows k (i + 1), ∑ c,
      (C (w0 b c) + C (w0 (Function.update b j0 true) c - w0 b c) * Polynomial.X)
        * (C (x0 b c) + C (x0 (Function.update b j0 true) c - x0 b c) * Polynomial.X), ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    refine natDegree_mul_le.trans ?_
    have h1 : ∀ a b : E, (C a + C b * Polynomial.X).natDegree ≤ 1 := fun a b => by compute_degree
    have := h1 (w0 b c) (w0 (Function.update b j0 true) c - w0 b c)
    have := h1 (x0 b c) (x0 (Function.update b j0 true) c - x0 b c)
    omega
  · intro x
    have hW : binFold i (Function.update ρ i x) W = w0 :=
      binFold_congr i _ _ (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _) W
    have hX : binFold i (Function.update ρ i x) X = x0 :=
      binFold_congr i _ _ (fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _) X
    simp only [dataSum, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => ?_
    have hb0 : Function.update b j0 false = b := by
      have h0 : b j0 = false := (mem_filter.mp hb).2 j0 (by simp [hj0])
      rw [← h0]
      exact Function.update_eq_self j0 b
    simp only [binFold, hi, ↓reduceDIte, hW, hX, Function.update_self, ← hj0, hb0, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [dataSum, quadSum, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X]
    rw [sum_restRows_succ i hi]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring

/-- `2^n = 2·2^(n−1)` for `n ≥ 1`. -/
theorem two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : (2 : E) ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ']
  congr 1
  omega

theorem uPre_update (uw : ℕ → E) (ρ : ℕ → E) (i : ℕ) (x : E) :
    uPre uw (Function.update ρ i x) (i + 1) = uPre uw ρ i + x * (uw (2 * i + 1) + uw (2 * i + 2) * x) := by
  simp only [uPre, Finset.sum_range_succ, Function.update_self]
  have h : ∑ j ∈ range i, Function.update ρ i x j * (uw (2 * j + 1) + uw (2 * j + 2) * Function.update ρ i x j)
      = ∑ j ∈ range i, ρ j * (uw (2 * j + 1) + uw (2 * j + 2) * ρ j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hj))]
  rw [h]
  ring

/-- **U's round is a quadratic** with the same sum rule. -/
theorem uRun_step (k : ℕ) (uw : ℕ → E) (i : ℕ) (hi : i < k) (ρ : ℕ → E) :
    ∃ P : E[X], P.natDegree ≤ 2 ∧ (∀ x, uRun k uw (i + 1) (Function.update ρ i x) = P.eval x)
      ∧ uRun k uw i ρ = quadSum P := by
  set pre := uPre uw ρ i
  set tail := ∑ j ∈ Ico (i + 1) k, (2 : E) ^ (k - (i + 1) - 1) * (uw (2 * j + 1) + uw (2 * j + 2))
  refine ⟨C ((2 : E) ^ (k - (i + 1))) * (C pre + C (uw (2 * i + 1)) * Polynomial.X
      + C (uw (2 * i + 2)) * Polynomial.X ^ 2) + C tail, ?_, ?_, ?_⟩
  · compute_degree
  · intro x
    simp only [uRun, uPre_update, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · simp only [quadSum, uRun, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    have hp : (2 : E) ^ (k - i) = 2 * 2 ^ (k - (i + 1)) := by
      rw [two_pow_eq_two_mul (by omega)]
      congr 2
    have hp1 : (2 : E) ^ (k - i - 1) = 2 ^ (k - (i + 1)) := by
      congr 1
    have ht : ∑ j ∈ Ico (i + 1) k, (2 : E) ^ (k - i - 1) * (uw (2 * j + 1) + uw (2 * j + 2)) = 2 * tail := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := mem_Ico.mp hj
      rw [show k - i - 1 = k - (i + 1) by omega, two_pow_eq_two_mul (show 1 ≤ k - (i + 1) by omega)]
      ring
    rw [ht, hp, hp1]
    ring

theorem uRun_zero (k : ℕ) (uw : ℕ → E) (ρ : ℕ → E) : uRun k uw 0 ρ = uSumB k uw := by
  simp only [uRun, uSumB, uPre, Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero,
    Nat.Ico_zero_eq_range]

theorem uRun_last (k : ℕ) (uw : ℕ → E) (ρ : ℕ → E) : uRun k uw k ρ = uPre uw ρ k := by
  simp [uRun]

variable {ι ν : Type} [Fintype ι]

/-- **The binary later rung** (`Transition` with `shrink`, `advance`, `eq`): rows the `k`-bit cube (the real rows
followed by zero rows), the claim `Σ_b Σ_c W_b(c)·X_b(c)`, the folded coefficients `Σ_b eq(ρ, b)·W_b`, U's words read by
`uw`, the true running sums `ε·dataSum + uRun`, and `advance`'s round polynomial. -/
noncomputable def binLaterRung (enc : (μ → E) →ₗ[E] (ι → E)) (e k : ℕ) (W : (Fin k → Bool) → μ → E) (uw : (μ → E) → ℕ → E)
    (src upart : (ν → E) → μ → E) : LaterRung E ι μ ν (Fin k → Bool) (E × E) where
  enc := enc
  e := e
  k := k
  fs := binFold
  L := fun ρ b => ∏ j : Fin k, bitW (ρ j) (b j)
  claim := fun X => ∑ b, ∑ c, W b c * X b c
  uSum := fun Uh => uSumB k (uw Uh)
  fin := fun ρ x => ∑ c, (∑ b, (∏ j : Fin k, bitW (ρ j) (b j)) * W b c) * x c
  uEv := fun ρ Uh => uPre (uw Uh) ρ k
  Phi := fun ε X Uh i ρ => ε * dataSum i ρ W X + uRun k (uw Uh) i ρ
  sumH := quadSum
  rp := quadRound
  deg := 2
  src := src
  upart := upart

/-- **The binary later rung meets every hypothesis of `LaterRung.Ok`** with fold gap `N` (the RS line bound), given
only its code's injectivity, distance and BCIKS20 bound (`Rung.rs_hyps` for the RS code). -/
theorem binLaterRung_ok [Finite E] (enc : (μ → E) →ₗ[E] (ι → E)) (e k : ℕ) (W : (Fin k → Bool) → μ → E)
    (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E) {d N : ℕ} (henc : Function.Injective enc)
    (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d) (hmca : MCA (LinearMap.range enc) e N) :
    (binLaterRung enc e k W uw src upart).Ok d N where
  inj := henc
  dist := hd
  radius := h2
  fs0 _ _ := rfl
  gap i hi ρ V hfar := binFold_gap (MCAOn.caOn (mca_iff_forall_mcaOn.mp hmca (Fin k → Bool))) i hi ρ V hfar
  last ρ V b := binFold_last ρ V b
  phi0 ε X Uh ρ := by
    show ε * dataSum 0 ρ W X + uRun k (uw Uh) 0 ρ = ε * (∑ b, ∑ c, W b c * X b c) + uSumB k (uw Uh)
    rw [dataSum_zero, uRun_zero]
  phiStep ε X Uh i hi ρ := by
    obtain ⟨P, hP, hPx, hPs⟩ := dataSum_step (k := k) i hi ρ W X
    obtain ⟨Q, hQ, hQx, hQs⟩ := uRun_step k (uw Uh) i hi ρ
    refine ⟨C ε * P + Q, ?_, fun x => ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hP) hQ)
    · show ε * dataSum (i + 1) (Function.update ρ i x) W X + uRun k (uw Uh) (i + 1) (Function.update ρ i x) = _
      rw [hPx x, hQx x, eval_add, eval_mul, eval_C]
    · show ε * dataSum i ρ W X + uRun k (uw Uh) i ρ = quadSum (C ε * P + Q)
      rw [hPs, hQs]
      simp only [quadSum, eval_add, eval_mul, eval_C]
      ring
  phiLast ε X Uh ρ := by
    show ε * dataSum k ρ W X + uRun k (uw Uh) k ρ = _
    rw [dataSum_last, uRun_last]
    rfl
  rpDeg := quadRound_natDegree
  rpSum := quadRound_sum

end BinRung

/-! ## BASE -/

section Base

/-- **BASE** (`verify_base`, `tower.rs:410-452`): one data row under the encoder `enc`, the claim a linear functional of
its message (the batch weights on the message words). -/
structure BaseRung (E ι μ : Type) [Field E] where
  enc : (μ → E) →ₗ[E] (ι → E)
  e : ℕ
  claim : (μ → E) →ₗ[E] E

namespace BaseRung

variable {E ι μ : Type} [Field E] [Fintype ι] (H : BaseRung E ι μ)

/-- BASE's code. -/
abbrev code : Submodule E (ι → E) := LinearMap.range H.enc

/-- A decoded row. -/
noncomputable def decU (w : ι → E) : μ → E := decodeRows H.enc H.e (fun _ : Unit => w) ()

/-- The mask row and the data row, interleaved. -/
def pairRows (m d₀ : ι → E) : Unit ⊕ Unit → ι → E := Sum.elim (fun _ => m) (fun _ => d₀)

/-- **BASE's statement is true**: the data row is close and the claim holds of its decoding. -/
def Good (d₀ : ι → E) (T : E) : Prop := Close H.code H.e (fun _ : Unit => d₀) ∧ H.claim (H.decU d₀) = T

/-- **Alive after `λ`**: the two rows are close and the masked target is `λ`-consistent with their decodings, or they
are far and their `λ` line point is close. -/
def AliveL (m d₀ : ι → E) (Mt T lam : E) : Prop :=
  (Close H.code H.e (pairRows m d₀) ∧ Mt + lam * T = H.claim (H.decU m) + lam * H.claim (H.decU d₀))
    ∨ (¬ Close H.code H.e (pairRows m d₀) ∧ Close H.code H.e (fun _ : Unit => m + lam • d₀))

/-- **Round `λ`.** A false BASE statement survives `λ` with probability at most `A/|E|` (`A ≥ 1` the line bound), for
any mask row and mask target bound before `λ`. -/
theorem lambda_round [Fintype E] {A : ℕ} (hA : 1 ≤ A) (hca : CAOn Unit H.code H.e A) {d₀ : ι → E} {T : E}
    (hng : ¬ H.Good d₀ T) (m : ι → E) (Mt : E) :
    (PMF.uniformOfFintype E).toOuterMeasure {lam | H.AliveL m d₀ Mt T lam} ≤ (A : ℝ≥0∞) / Fintype.card E := by
  by_cases hp : Close H.code H.e (pairRows m d₀)
  · have hd0 : Close H.code H.e (fun _ : Unit => d₀) := by
      obtain ⟨S, hS, hf⟩ := hp
      exact ⟨S, hS, fun _ => hf (Sum.inr ())⟩
    have hc : T ≠ H.claim (H.decU d₀) := fun h => hng ⟨hd0, h.symm⟩
    refine le_trans (MeasureTheory.measure_mono fun lam hl => ?_)
      (le_trans (towerProb_affine_le (M := Mt) (s := H.claim (H.decU m)) hc)
        (ENNReal.div_le_div_right (by exact_mod_cast hA) _))
    simp only [Set.mem_ofPred_eq, AliveL] at hl ⊢
    rcases hl with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
      ring
    · exact absurd hp h
  · refine le_trans (MeasureTheory.measure_mono fun lam hl => ?_)
      (towerProb_le_of_cnt _ (hca (fun _ => m) (fun _ => d₀) hp))
    simp only [Set.mem_ofPred_eq, AliveL] at hl
    rcases hl with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hp
    · exact h

/-- **BASE's positions.** From a dead state after `λ`, whatever responses `r` the prover sends, `t` uniform positions
pass the claim check `⟨w, r⟩ = Mt + λ·T` and every column check `λ·data(at) + mask(at) = enc(r)(at)` with
probability at most `((N − (e + 1))/N)^t`. -/
theorem col_round [DecidableEq ι] [Nonempty ι] [DecidableEq E] {d : ℕ} (henc : Function.Injective H.enc)
    (hd : MinDist H.code d) (h2 : 2 * H.e < d) {m d₀ : ι → E} {Mt T lam : E} (hdead : ¬ H.AliveL m d₀ Mt T lam)
    (r : μ → E) (t : ℕ) :
    (PMF.uniformOfFintype (Fin t → ι)).toOuterMeasure
        {J | H.claim r = Mt + lam * T ∧ ∀ q, lam * d₀ (J q) + m (J q) = H.enc r (J q)}
      ≤ (((Fintype.card ι - (H.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t := by
  classical
  have key : H.e + 1 ≤ (univ.filter fun j => H.enc r j ≠ (m + lam • d₀) j).card →
      (PMF.uniformOfFintype (Fin t → ι)).toOuterMeasure
          {J | H.claim r = Mt + lam * T ∧ ∀ q, lam * d₀ (J q) + m (J q) = H.enc r (J q)}
        ≤ (((Fintype.card ι - (H.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t := by
    intro hc
    refine le_trans (MeasureTheory.measure_mono fun J hJ => ?_) (column_test_sound _ _ hc t)
    intro q
    have h := hJ.2 q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h]
    ring
  by_cases hp : Close H.code H.e (pairRows m d₀)
  · obtain ⟨g, S, hg, hS, hpg⟩ := hp.exists_table
    have hm : Close H.code H.e (fun _ : Unit => m) := ⟨S, hS, fun _ =>
      mem_agreeOn.mpr ⟨g (Sum.inl ()), hg _, fun j hj => hpg j hj (Sum.inl ())⟩⟩
    have hd0 : Close H.code H.e (fun _ : Unit => d₀) := ⟨S, hS, fun _ =>
      mem_agreeOn.mpr ⟨g (Sum.inr ()), hg _, fun j hj => hpg j hj (Sum.inr ())⟩⟩
    obtain ⟨hmc, Sm, hSm, hmm⟩ := closeTable_spec hm
    obtain ⟨hdc, Sd, hSd, hdd⟩ := closeTable_spec hd0
    have hgm : g (Sum.inl ()) = closeTable H.code H.e (fun _ : Unit => m) () :=
      hd.decode_unique h2 (hg _) (hmc ()) hS hSm (fun j hj => hpg j hj (Sum.inl ())) (fun j hj => hmm j hj ())
    have hgd : g (Sum.inr ()) = closeTable H.code H.e (fun _ : Unit => d₀) () :=
      hd.decode_unique h2 (hg _) (hdc ()) hS hSd (fun j hj => hpg j hj (Sum.inr ())) (fun j hj => hdd j hj ())
    have hencm : H.enc (H.decU m) = g (Sum.inl ()) := (enc_decodeWord H.enc (hmc ())).trans hgm.symm
    have hencd : H.enc (H.decU d₀) = g (Sum.inr ()) := (enc_decodeWord H.enc (hdc ())).trans hgd.symm
    have hne : Mt + lam * T ≠ H.claim (H.decU m) + lam * H.claim (H.decU d₀) :=
      fun h => hdead (Or.inl ⟨hp, h⟩)
    by_cases hr : r = H.decU m + lam • H.decU d₀
    · refine prob_le_of_forall_not (fun J hJ => hne ?_) _
      rw [← hJ.1, hr, map_add, map_smul, smul_eq_mul]
    · refine key ?_
      have hx : H.enc (H.decU m + lam • H.decU d₀) = g (Sum.inl ()) + lam • g (Sum.inr ()) := by
        rw [map_add, map_smul, hencm, hencd]
      have hagree : ∀ j ∈ S, (m + lam • d₀) j = (g (Sum.inl ()) + lam • g (Sum.inr ())) j := by
        intro j hj
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [← hpg j hj (Sum.inl ()), ← hpg j hj (Sum.inr ())]
        rfl
      have hmem : g (Sum.inl ()) + lam • g (Sum.inr ()) ∈ H.code := hx ▸ LinearMap.mem_range_self H.enc _
      have := le_card_ne_add hd (LinearMap.mem_range_self H.enc r) hmem
        (fun h => hr (henc (h.trans hx.symm))) hS hagree
      omega
  · have hfar : ¬ Close H.code H.e (fun _ : Unit => m + lam • d₀) := fun h => hdead (Or.inr ⟨hp, h⟩)
    refine key ?_
    by_contra hlt
    exact hfar (close_of_card_ne_le (LinearMap.mem_range_self H.enc r) (by omega))

end BaseRung

end Base

/-! ## Instances: the RS code of a rung, and the error terms against the accounting -/

section Instances

/-- **The RS hypotheses of a rung.** The code of a rung is `RS` of degree `≤ K − 1`, `K = width + pads` (the Rust's
`K` is the DIMENSION: `m(z) + (zⁿ − 1)p(z)` has degree `< K`), at `N = 2^code_log` points; at the accounting's radius
`e = ⌊(N − K)/2⌋` its distance `N − K + 1` exceeds `2e`, and BCIKS20 Thm 4.1 holds with `N` bad values for any number
of interleaved rows. -/
theorem Rung.rs_hyps {E : Type} [Field E] [Finite E] (r : Rung) (h1 : 1 ≤ r.width + r.pads)
    (hpad : r.width + r.pads ≤ 2 ^ r.codeLog) (dom : Fin (2 ^ r.codeLog) ↪ E) :
    MinDist (rsCode dom (r.width + r.pads - 1)) (2 ^ r.codeLog - (r.width + r.pads - 1))
      ∧ 2 * r.radius < 2 ^ r.codeLog - (r.width + r.pads - 1)
      ∧ MCA (rsCode dom (r.width + r.pads - 1)) r.radius (2 ^ r.codeLog) := by
  have hcard : Fintype.card (Fin (2 ^ r.codeLog)) = 2 ^ r.codeLog := Fintype.card_fin _
  have hrad : 2 * r.radius ≤ 2 ^ r.codeLog - (r.width + r.pads) := by
    unfold Rung.radius
    omega
  refine ⟨?_, by omega, ?_⟩
  · have := minDist_rsCode dom (r.width + r.pads - 1)
    rwa [hcard] at this
  · have := mca_rsCode dom (e := r.radius) (K := r.width + r.pads - 1) (by rw [hcard]; omega)
    rwa [hcard] at this

/-- **The proved errors of one later rung**, in units of `1/p²` plus one column term: `ε` (1), `k` fold rounds of
`max(N, 2) = N`, the batching (1), and the positions. -/
def Rung.laterErr (r : Rung) (fieldSq : ℚ) : ℚ :=
  ((r.foldRounds * 2 ^ r.codeLog + 2 : ℕ) : ℚ) / fieldSq + r.columnMiss

/-- **The proved errors of BASE**: the `λ` line (`N`) and the positions. -/
def Rung.baseErr (r : Rung) (fieldSq : ℚ) : ℚ := ((2 ^ r.codeLog : ℕ) : ℚ) / fieldSq + r.columnMiss

/-- The proved later-rung sum of a tower: its middle rungs and BASE. -/
def TowerGeom.provedLater (g : TowerGeom) (fieldSq : ℚ) : ℚ :=
  (g.mids.map fun r => r.laterErr fieldSq).sum + g.base.baseErr fieldSq

/-- **The accounting's later-rung terms** (`tower_error_of`, `joint_error`): two column terms per middle rung, one at
BASE, one line per fold round of the middle rungs and BASE's λ line. -/
def TowerGeom.allowanceLater (g : TowerGeom) (fieldSq : ℚ) : ℚ :=
  2 * (g.mids.map Rung.columnMiss).sum + g.base.columnMiss
    + (((g.mids.map fun r => r.foldRounds * 2 ^ r.codeLog).sum + 2 ^ g.base.codeLog : ℕ) : ℚ) / fieldSq

/-- **The allowance splits** into the first rung's terms, the later rungs' terms and the carried `4096/p²`. -/
theorem TowerGeom.allowance_split (g : TowerGeom) (fieldSq : ℚ) :
    g.allowance fieldSq = (2 * g.first.columnMiss + ((g.first.foldRounds * 2 ^ g.first.codeLog : ℕ) : ℚ) / fieldSq)
      + g.allowanceLater fieldSq + 4096 / fieldSq := by
  unfold TowerGeom.allowance TowerGeom.allowanceLater TowerGeom.lineCount TowerGeom.folded
  simp only [List.map_cons, List.sum_cons]
  push_cast
  ring

/-- One middle rung: its proved terms are within its accounted terms when its column term covers `2/p²`. -/
theorem Rung.laterErr_le (r : Rung) {fieldSq : ℚ} (h : 2 / fieldSq ≤ r.columnMiss) :
    r.laterErr fieldSq ≤ 2 * r.columnMiss + ((r.foldRounds * 2 ^ r.codeLog : ℕ) : ℚ) / fieldSq := by
  unfold Rung.laterErr
  rw [Nat.cast_add, add_div, Nat.cast_ofNat]
  linarith

/-- The middle rungs' proved sum against their accounted terms, when each middle rung's column term covers `2/p²`. -/
theorem laterErr_sum_le (l : List Rung) {fieldSq : ℚ} (hmiss : ∀ r ∈ l, 2 / fieldSq ≤ r.columnMiss) :
    (l.map fun r => r.laterErr fieldSq).sum
      ≤ 2 * (l.map Rung.columnMiss).sum + (((l.map fun r => r.foldRounds * 2 ^ r.codeLog).sum : ℕ) : ℚ) / fieldSq := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have h1 := ih (fun r' hr' => hmiss r' (List.mem_cons_of_mem r hr'))
    have h2 := r.laterErr_le (hmiss r List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    linarith

/-- **The proved later-rung terms fit the accounting's later-rung terms** when every middle rung's column term covers
the `2/p²` of its `ε` and batching rounds (the accounting counts two column terms per rung; the argument needs one). -/
theorem TowerGeom.provedLater_le (g : TowerGeom) {fieldSq : ℚ}
    (hmiss : ∀ r ∈ g.mids, 2 / fieldSq ≤ r.columnMiss) :
    g.provedLater fieldSq ≤ g.allowanceLater fieldSq := by
  have h := laterErr_sum_le g.mids hmiss
  unfold TowerGeom.provedLater TowerGeom.allowanceLater Rung.baseErr
  simp only [Nat.cast_add, add_div]
  linarith

/-- The column term as a ratio of naturals. -/
theorem Rung.columnMiss_eq (r : Rung) (h : r.radius + 1 ≤ 2 ^ r.codeLog) :
    r.columnMiss = (((2 ^ r.codeLog - (r.radius + 1) : ℕ) : ℚ) / ((2 ^ r.codeLog : ℕ) : ℚ)) ^ r.checks := by
  unfold Rung.columnMiss
  congr 1
  have hN : ((2 ^ r.codeLog : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub h, sub_div, div_self hN]

/-- `2/p² ≤ miss` from a comparison of naturals (checked by the kernel). -/
theorem Rung.two_div_le_columnMiss (r : Rung) (p : ℕ) (hp : 0 < p) (h : r.radius + 1 ≤ 2 ^ r.codeLog)
    (hnum : 2 * (2 ^ r.codeLog) ^ r.checks ≤ (2 ^ r.codeLog - (r.radius + 1)) ^ r.checks * p ^ 2) :
    2 / ((p : ℚ) ^ 2) ≤ r.columnMiss := by
  rw [r.columnMiss_eq h, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnum

/-- **The installed /2 block tower:** the proved W2, W3 and BASE terms fit the accounting's (`tower_error_of`). -/
theorem blockTowerV2_provedLater_le :
    blockTowerV2.provedLater ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ blockTowerV2.allowanceLater ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine blockTowerV2.provedLater_le ?_
  intro r hr
  simp only [blockTowerV2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact w2V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact w3V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

/-- **J's tower:** the proved W2, W3 and BASE terms fit the accounting's (`joint_error`). -/
theorem jointTower_provedLater_le :
    ZK60.J.tower.provedLater ((ZK60.Circuit.gP : ℚ) ^ 2)
      ≤ ZK60.J.tower.allowanceLater ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine ZK60.J.tower.provedLater_le ?_
  intro r hr
  simp only [ZK60.J.tower, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ZK60.J.w2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact ZK60.J.w3.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

/-- **And so inside the whole allowance** (the first rung's terms and the carried 4096 are nonnegative). -/
theorem TowerGeom.provedLater_le_allowance (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (hmiss : ∀ r ∈ g.mids, 2 / fieldSq ≤ r.columnMiss) (hfirst : 0 ≤ g.first.columnMiss) :
    g.provedLater fieldSq ≤ g.allowance fieldSq := by
  rw [g.allowance_split]
  have := g.provedLater_le hmiss
  have h4 : 0 ≤ (4096 : ℚ) / fieldSq := by positivity
  have hl : 0 ≤ ((g.first.foldRounds * 2 ^ g.first.codeLog : ℕ) : ℚ) / fieldSq := by positivity
  linarith

/-- **The installed /2 block tower, against its whole allowance** (`2^-104.01`, J1's C10). -/
theorem blockTowerV2_provedLater_le_allowance :
    blockTowerV2.provedLater ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ blockTowerV2.allowance ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine blockTowerV2.provedLater_le_allowance (by positivity) ?_ ?_
  · intro r hr
    simp only [blockTowerV2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact w2V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
    · exact w3V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · rw [Rung.columnMiss_eq _ (by decide)]
    positivity

/-- **J's tower, against its whole allowance** (`2^-104.75`, `classify_joint.rs:92`). -/
theorem jointTower_provedLater_le_allowance :
    ZK60.J.tower.provedLater ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ ZK60.J.tower.allowance ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine ZK60.J.tower.provedLater_le_allowance (by positivity) ?_ ?_
  · intro r hr
    simp only [ZK60.J.tower, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ZK60.J.w2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
    · exact ZK60.J.w3.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · rw [Rung.columnMiss_eq _ (by decide)]
    positivity

end Instances

end ZK60.B6b
