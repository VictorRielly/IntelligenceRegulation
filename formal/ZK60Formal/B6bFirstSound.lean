/-
D63 for profile J (`w16b6j-dev-v1`), lane J2 (the B6b tower's soundness), MILESTONE 2: the FIRST RUNG, at the shape
frozen by ruling D98 (2026-12-02), for both sources: the block's two-source A/H tower and J's single-source boundary
tower. Round by round, in the form of `B6bTowerSound.lean` (whose later-rung lemmas it reuses unchanged), with the
installed numbers and the whole tower against its accounting allowance.

Read 2026-12-02 at head 716910bf1 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* the block's bind: `wide/row_fold/native/source.rs:271-294` (`bind_with_zero_policy`: absorb the A root, the H root,
  A's values, H's values, THEN one `bat::draw_field` per claim, `publications`, `:297-314`; the H list ends with the
  balance claim of value zero, `:218-251`); `wide/row_fold.rs:227-293` (`Batch::with_zero_policy`, `from_weighted`:
  the batched target `Σ_q θ_q·v_q`, every term's coefficient `θ_q·coefficient`; rows of H follow A's, `base =
  union.a.rows`);
* the block's first rung: `wide/row_fold/native.rs:526-559` (`Geometry::from_layouts`: rows of `2^width_log`,
  `k = log₂ next_pow2(rows)` row variables, `2k + 1` U words in H's tree), `:576-592` (`transcript`,
  `source_positions`: W2's root absorbed, THEN `checks` indices on A's domain), `:1498-1547` (`replay_first`:
  `replay`, the positions, A and H authenticated at each, `fold_source_column` and `U = (u₀, u₁)` from H's last two
  lanes, the targets absorbed); `wide/row_fold.rs:584-623` (`start`: the shape, the three roots, the batched target and
  the mask sum absorbed, THEN `ε`), `:625-637` (`advance`), `:790-813` (`replay`), `:407-424` (`fold_source_column`:
  `Σ_i eq(ρ, i)·row_i(at)` over the REAL rows only; absent rows contribute zero), `:895-921` (`generator_at`:
  `m(z) + (zⁿ − 1)·p(z)` at `z = 7·ω^at`); `wide/row_fold/native.rs:1475-1495` (`u_weight`: U's `2k + 1` words then
  its pads, the same coefficient form);
* J's first rung: `wide/row_fold/native/tower/joint.rs:90-131` (`bind`: the root, the site count, every site's value
  and terms absorbed, THEN one `draw_field(…, true)` per site; `Batch::single`), `:133-139` (`start`: target, mask
  sum, THEN `ε`), `:141-144` (`positions`), `:168-192` (`replay_first`: the same rounds, the row weights
  `eq(ρ, row)` on the real rows, U from the last two lanes);
* the geometry and the accounting: `hashline/src/private_block/block_compact.rs:58` (`policy`), `:66-70` (A and H have
  36 and 40 rows), `:95-106` (`tower_at`: `from_layouts(union, policy(275), 21, 1<<15, …)`; /2 allows zero draws),
  `:254-269` (`tower_error_of`), `:393-403` (test: fold rounds `[7, 6, 6]`, the /2 block tower at `2^-104.0138`);
  `hashline/src/private_block/joint_boundary.rs:10-26` (J's source: width `2^19`, 275 pads and checks, code `2^20`,
  28 rows, 5 rounds; `JGeom.lean`), `:552-568` (`installed_tower`, now through `installed_tower_for(SHIELD_3B)`;
  `JGeom.lean`'s `:242-254` predates that move, the numbers are unchanged),
  `hashline/src/private_block/token_io/classify_joint.rs:36-55` (`joint_error`), `:82-93` (test, `:92`: J's tower at
  `2^-104.7522`).

**The first rung is a later rung with one more round in front.** Its fold, sumcheck, positions and code switch are
the later rung's (`Transition::replay` and `replay_first` run the same `start`/`advance`/positions/`bat` code), so
`binLaterRung` with the coefficient table `W = Σ_q θ_q·C_q` IS the first rung once the bind's draws `θ` are fixed. What
is new:
* **the bind** (`bind_round`): the source claims (A's 111 and H's 44 evaluation sites and the balance at the block,
  J's 54 sites) are batched with one independent draw each, drawn after the roots and the values are bound. If the
  committed table is far, or some claim is false of its decoded rows, the batched claim is false (`Good` fails) except
  with probability `≤ 1/|E|` (`batch_prob`);
* **the code at the installed form** (`firstCode_facts`, `firstRung_ok_rs`): the source rung's encoder is
  `encLin (coefForm)` (the coefficient form `m(z) + (zⁿ − 1)p(z)` of `generator_at`) at any injective points; its range
  is inside `RS[K − 1]` (`encLin_range_le`), so it has distance `N − K + 1 > 2e` at the accounting's radius
  `e = ⌊(N − K)/2⌋`, and BCIKS20's mutual bound with `N` bad values carries to it (`MCAOn.subcode`). Hence every
  hypothesis of `LaterRung.Ok` holds with `B = N`, with NO encoder hypothesis left (the later rungs' instances in
  `B6bTowerSound.lean` keep `enc` abstract);
* **base-field rows** (`firstRung_dec_base`): A, H and J's planes are base-field rows read under extension
  challenges; their decoded messages are base-field values (`decodeRows_base`, BCIKS20 Remark 1.5 in the form proved
  for W16R3), so the extracted source is a base-field matrix.

**Numbers** (`Rung.firstErr`, `TowerGeom.provedFull`). The first rung's proved terms: the bind (`1/p²`), `ε` (`1/p²`),
`k` fold rounds of `max(N, 2)/p² = N/p²`, the W2 batching (`1/p²`) and ONE column term; the accounting charges two
column terms and `k` lines (`firstShare` of `JBlockSound.lean`), and `3/p² ≤ miss` at both installed first rungs.
With J2's later rungs the whole tower is within its allowance: `blockTowerV2_provedFull_le_allowance` (DERIVED, exact
rationals then `log2`: proved `2^-104.0179` against the /2 block allowance `2^-104.0138`) and
`jointTower_provedFull_le_allowance` (proved `2^-104.9439` against J's allowance `2^-104.7522`). The block figure is the
PER-BLOCK allowance; `2^-104.75` is J's boundary tower, not a block's.

**Not covered here** (as for the later rungs): the composition of the rounds into one interactive bound and the
Fiat–Shamir lift (`RbrWide`) on the code's transcript; Merkle extraction of the committed table from the two roots;
that the executable first rung (`TowerExec.FirstBlock`/`FirstJoint`, abstract in J5) computes these rounds; the
row-index map (row `i` of the union to its bit vector, top bit first, A's rows then H's, zero rows to `2^k`) is the
caller's, as `fold_source_column`'s `eq(ρ, i)` fixes it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bTowerSound
import ZK60Formal.BlockJoinGF

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-! ## The bind: the source claims batched with independent draws -/

section Bind

variable {E ι μ ν Q : Type} [Field E] [Fintype ι] [Fintype μ] {k : ℕ}

/-- The batched coefficient table `Σ_q θ_q·C_q` (`from_weighted`: every term's coefficient times its claim's draw). -/
def firstBatch [Fintype Q] (C : Q → (Fin k → Bool) → μ → E) (θ : Q → E) : (Fin k → Bool) → μ → E :=
  ∑ q, θ q • C q

/-- The batched target `Σ_q θ_q·v_q` (`from_weighted`'s `targets`). -/
def firstTarget [Fintype Q] (v : Q → E) (θ : Q → E) : E := ∑ q, θ q * v q

/-- A claim's value on the rows: `Σ_b Σ_c C_b(c)·X_b(c)` (`binLaterRung`'s `claim`). -/
def firstDot (C X : (Fin k → Bool) → μ → E) : E := ∑ b, ∑ c, C b c * X b c

/-- **The first rung once the bind's draws `θ` are fixed**: the binary rung on the batched table. -/
noncomputable def firstRung [Fintype Q] (enc : (μ → E) →ₗ[E] (ι → E)) (e k : ℕ) (C : Q → (Fin k → Bool) → μ → E)
    (θ : Q → E) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E) : LaterRung E ι μ ν (Fin k → Bool) (E × E) :=
  binLaterRung enc e k (firstBatch C θ) uw src upart

/-- **The source claims are true**: the committed table is close, and every claim holds of its decoded rows. -/
def FirstSrcGood (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (C : Q → (Fin k → Bool) → μ → E) (v : Q → E)
    (V : (Fin k → Bool) → ι → E) : Prop :=
  Close (LinearMap.range enc) e V ∧ ∀ q, firstDot (C q) (decodeRows enc e V) = v q

/-- The batched claim's value is the draws' combination of the claims' values. -/
theorem firstDot_batch [Fintype Q] (C : Q → (Fin k → Bool) → μ → E) (θ : Q → E) (X : (Fin k → Bool) → μ → E) :
    firstDot (firstBatch C θ) X = ∑ q, θ q * firstDot (C q) X := by
  unfold firstDot firstBatch
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc ∑ b, ∑ c, ∑ q, θ q * (C q b c * X b c) = ∑ b, ∑ q, ∑ c, θ q * (C q b c * X b c) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- `Good` of the first rung at draws `θ`, unfolded. -/
theorem firstRung_good_iff [Fintype Q] (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (C : Q → (Fin k → Bool) → μ → E)
    (θ : Q → E) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E) (V : (Fin k → Bool) → ι → E) (T : E) :
    (firstRung enc e k C θ uw src upart).Good V T
      ↔ Close (LinearMap.range enc) e V ∧ ∑ q, θ q * firstDot (C q) (decodeRows enc e V) = T := by
  rw [← firstDot_batch]
  exact Iff.rfl

/-- **The bind round.** If the committed table is far, or some source claim is false of its decoded rows, then the
independent draws make the first rung's statement (`Good`, at the batched target) true with probability at most
`1/|E|`, whatever the values: the first rung starts doomed. -/
theorem bind_round [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q] (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ)
    (C : Q → (Fin k → Bool) → μ → E) (v : Q → E) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    {V : (Fin k → Bool) → ι → E} (hng : ¬ FirstSrcGood enc e C v V) :
    (PMF.uniformOfFintype (Q → E)).toOuterMeasure
        {θ | (firstRung enc e k C θ uw src upart).Good V (firstTarget v θ)}
      ≤ (1 : ℝ≥0∞) / Fintype.card E := by
  classical
  by_cases hV : Close (LinearMap.range enc) e V
  · have hex : ∃ q, firstDot (C q) (decodeRows enc e V) - v q ≠ 0 := by
      by_contra hno
      refine hng ⟨hV, fun q => ?_⟩
      by_contra hq
      exact hno ⟨q, sub_ne_zero.mpr hq⟩
    refine le_trans (MeasureTheory.measure_mono fun θ hθ => ?_) (batch_prob _ hex)
    rw [Set.mem_ofPred_eq, firstRung_good_iff] at hθ
    show ∑ q, θ q * (firstDot (C q) (decodeRows enc e V) - v q) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hθ.2, firstTarget, sub_self]
  · refine prob_le_of_forall_not (fun θ hθ => hV ?_) _
    exact ((firstRung_good_iff enc e C θ uw src upart V _).mp hθ).1

/-- **After the bind, the first rung is a binary later rung**: for every value of the draws it meets every hypothesis
of `LaterRung.Ok`, so `eps_round`, `fold_round`, `col_round` and `bat_round` apply to it unchanged. -/
theorem firstRung_ok [Fintype Q] [Finite E] (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (C : Q → (Fin k → Bool) → μ → E)
    (θ : Q → E) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E) {d N : ℕ} (henc : Function.Injective enc)
    (hd : MinDist (LinearMap.range enc) d) (h2 : 2 * e < d) (hmca : MCA (LinearMap.range enc) e N) :
    (firstRung enc e k C θ uw src upart).Ok d N :=
  binLaterRung_ok enc e k (firstBatch C θ) uw src upart henc hd h2 hmca

end Bind

/-! ## The first rung's code at the installed form -/

section Code

open ZK60.Exec

variable {E : Type} [Field E]

/-- **The source rung's code** (`generator_at`: `m(z) + (zⁿ − 1)·p(z)`, the coefficient form, at any injective points):
its encoder is injective, its distance is `N − K + 1` with `K = width + pads`, the accounting's radius
`e = ⌊(N − K)/2⌋` is below half of it, and BCIKS20's mutual bound holds with `N` bad values for any number of rows. -/
theorem firstCode_facts [Finite E] (r : Rung) (hw : 0 < r.width) (hpad : r.width + r.pads ≤ 2 ^ r.codeLog)
    (pts : Fin (2 ^ r.codeLog) → E) (hpts : Function.Injective pts) :
    Function.Injective (encLin (Q := r.pads) pts (coefForm hw))
      ∧ MinDist (LinearMap.range (encLin (Q := r.pads) pts (coefForm hw))) (2 ^ r.codeLog - (r.width + r.pads - 1))
      ∧ 2 * r.radius < 2 ^ r.codeLog - (r.width + r.pads - 1)
      ∧ MCA (LinearMap.range (encLin (Q := r.pads) pts (coefForm hw))) r.radius (2 ^ r.codeLog) := by
  have hrad : 2 * r.radius ≤ 2 ^ r.codeLog - (r.width + r.pads) := by
    unfold Rung.radius
    omega
  have h2 : 2 * r.radius < 2 ^ r.codeLog - (r.width + r.pads - 1) := by omega
  have hdR : MinDist (rsCode (⟨pts, hpts⟩ : Fin (2 ^ r.codeLog) ↪ E) (r.width + r.pads - 1))
      (2 ^ r.codeLog - (r.width + r.pads - 1)) := by
    have := minDist_rsCode (⟨pts, hpts⟩ : Fin (2 ^ r.codeLog) ↪ E) (r.width + r.pads - 1)
    rwa [Fintype.card_fin] at this
  have hmR : MCA (rsCode (⟨pts, hpts⟩ : Fin (2 ^ r.codeLog) ↪ E) (r.width + r.pads - 1)) r.radius (2 ^ r.codeLog) := by
    have := mca_rsCode (⟨pts, hpts⟩ : Fin (2 ^ r.codeLog) ↪ E) (e := r.radius) (K := r.width + r.pads - 1)
      (by rw [Fintype.card_fin]; omega)
    rwa [Fintype.card_fin] at this
  have hle := encLin_range_le (Q := r.pads) pts hpts (coefForm hw) hw
  have hN : 1 ≤ 2 ^ r.codeLog := Nat.one_le_two_pow
  refine ⟨encLin_injective hpts _ hw hpad, encLin_minDist pts hpts _ hw, h2, fun R _ => ?_⟩
  exact MCAOn.subcode hdR h2 hle (by omega) hN (hmR R)

/-- **The first rung at the installed code form meets every hypothesis of `LaterRung.Ok`** with `B = N` and
`d = N − K + 1`, for every value of the bind's draws: no encoder hypothesis is left. -/
theorem firstRung_ok_rs [Finite E] {ν Q : Type} [Fintype Q] {k : ℕ} (r : Rung) (hw : 0 < r.width)
    (hpad : r.width + r.pads ≤ 2 ^ r.codeLog) (pts : Fin (2 ^ r.codeLog) → E) (hpts : Function.Injective pts)
    (C : Q → (Fin k → Bool) → Fin (r.width + r.pads) → E) (θ : Q → E) (uw : (Fin (r.width + r.pads) → E) → ℕ → E)
    (src upart : (ν → E) → Fin (r.width + r.pads) → E) :
    (firstRung (encLin (Q := r.pads) pts (coefForm hw)) r.radius k C θ uw src upart).Ok
      (2 ^ r.codeLog - (r.width + r.pads - 1)) (2 ^ r.codeLog) := by
  obtain ⟨hinj, hd, h2, hmca⟩ := firstCode_facts r hw hpad pts hpts
  exact firstRung_ok _ _ C θ uw src upart hinj hd h2 hmca

/-- **The extracted source is a base-field matrix.** Base-field rows (A, H, J's planes) embedded in the extension
decode, at the first rung's radius and code, to embedded base-field messages (`decodeRows_base` at the coefficient
form). -/
theorem firstRung_dec_base {F K κ : Type} [Field F] [Field K] [Algebra F K] (r : Rung) (hw : 0 < r.width)
    (pts : Fin (2 ^ r.codeLog) → F) (hpts : Function.Injective pts)
    (h2 : 2 * r.radius < 2 ^ r.codeLog - (r.width + r.pads - 1)) (V : κ → Fin (2 ^ r.codeLog) → F) (i : κ)
    (t : Fin (r.width + r.pads)) :
    ∃ g : F, decodeRows (encLin (Q := r.pads) (fun j => algebraMap F K (pts j)) (coefForm hw)) r.radius
      (fun i j => algebraMap F K (V i j)) i t = algebraMap F K g :=
  ZK60.Exec.Block.Join.decodeRows_base pts hpts (coefForm hw) (coefForm hw) (coefForm_ext hw) hw r.radius h2 V i t

end Code

/-! ## Numbers: the first rung's proved terms and the whole tower against the allowance -/

section Numbers

/-- **The proved errors of the first rung**, in units of `1/p²` plus one column term: the bind (1), `ε` (1), `k` fold
rounds of `max(N, 2) = N`, the W2 batching (1), and the positions. -/
def Rung.firstErr (r : Rung) (fieldSq : ℚ) : ℚ :=
  ((r.foldRounds * 2 ^ r.codeLog + 3 : ℕ) : ℚ) / fieldSq + r.columnMiss

/-- The first rung's proved terms are within the accounting's first-rung share (two column terms and `k` lines) when
its column term covers `3/p²`. -/
theorem Rung.firstErr_le (r : Rung) {fieldSq : ℚ} (h : 3 / fieldSq ≤ r.columnMiss) :
    r.firstErr fieldSq ≤ 2 * r.columnMiss + ((r.foldRounds * 2 ^ r.codeLog : ℕ) : ℚ) / fieldSq := by
  unfold Rung.firstErr
  rw [Nat.cast_add, add_div, Nat.cast_ofNat]
  linarith

/-- `3/p² ≤ miss` from a comparison of naturals (checked by the kernel). -/
theorem Rung.three_div_le_columnMiss (r : Rung) (p : ℕ) (hp : 0 < p) (h : r.radius + 1 ≤ 2 ^ r.codeLog)
    (hnum : 3 * (2 ^ r.codeLog) ^ r.checks ≤ (2 ^ r.codeLog - (r.radius + 1)) ^ r.checks * p ^ 2) :
    3 / ((p : ℚ) ^ 2) ≤ r.columnMiss := by
  rw [r.columnMiss_eq h, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnum

/-- **The proved sum of a whole tower**: its first rung and J2's later rungs. -/
def TowerGeom.provedFull (g : TowerGeom) (fieldSq : ℚ) : ℚ := g.first.firstErr fieldSq + g.provedLater fieldSq

/-- **The whole tower's proved terms fit its allowance** (`tower_error_of`, `joint_error`) when the first rung's column
term covers `3/p²` and each middle rung's covers `2/p²`. -/
theorem TowerGeom.provedFull_le_allowance (g : TowerGeom) {fieldSq : ℚ} (hf : 0 < fieldSq)
    (hfirst : 3 / fieldSq ≤ g.first.columnMiss) (hmiss : ∀ r ∈ g.mids, 2 / fieldSq ≤ r.columnMiss) :
    g.provedFull fieldSq ≤ g.allowance fieldSq := by
  rw [g.allowance_split]
  have h1 := g.first.firstErr_le hfirst
  have h2 := g.provedLater_le hmiss
  have h4 : 0 ≤ (4096 : ℚ) / fieldSq := by positivity
  unfold TowerGeom.provedFull
  linarith

set_option exponentiation.threshold 300 in
/-- The installed /2 block tower's first rung: its column term covers `3/p²` (275 checks: the kernel evaluates the
power; the elaborator's threshold only governs a warning). -/
theorem blockTowerV2_first_three_le :
    3 / ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ blockTowerV2.first.columnMiss :=
  firstRungV2.three_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

set_option exponentiation.threshold 300 in
/-- J's source rung: its column term covers `3/p²`. -/
theorem jointTower_first_three_le :
    3 / ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ ZK60.J.tower.first.columnMiss :=
  ZK60.J.sourceRung.three_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

/-- **The installed /2 block tower, whole, against its per-block allowance** (`2^-104.0138`, `block_compact.rs:402-403`):
DERIVED, proved `2^-104.0179`. -/
theorem blockTowerV2_provedFull_le_allowance :
    blockTowerV2.provedFull ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ blockTowerV2.allowance ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine blockTowerV2.provedFull_le_allowance (by positivity) blockTowerV2_first_three_le ?_
  intro r hr
  simp only [blockTowerV2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact w2V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact w3V2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

/-- **J's boundary tower, whole, against its allowance** (`2^-104.7522`, `classify_joint.rs:92`): DERIVED, proved
`2^-104.9439`. -/
theorem jointTower_provedFull_le_allowance :
    ZK60.J.tower.provedFull ((ZK60.Circuit.gP : ℚ) ^ 2) ≤ ZK60.J.tower.allowance ((ZK60.Circuit.gP : ℚ) ^ 2) := by
  refine ZK60.J.tower.provedFull_le_allowance (by positivity) jointTower_first_three_le ?_
  intro r hr
  simp only [ZK60.J.tower, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ZK60.J.w2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact ZK60.J.w3.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

end Numbers

end ZK60.B6b
