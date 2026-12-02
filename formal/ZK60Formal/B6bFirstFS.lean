/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 3, part 1: **the round-by-round soundness
of a rung's rounds on digest transcripts** (`RbrWide`, `FSWideRbr.lean`), with the code's challenge derivations and
their bias, for the first rung's two halves: the BIND (one round, one draw per source claim, on the outer clone) and
the rung's own rounds (`ε`, the `k` fold points, the `t` positions, the `1 + 2t` BAT draws, on the child transcript).

Read 2026-12-02 at head `b0d374345` (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `wide/row_fold/native/bat.rs:40-46` (`draw_field`: ONE `challenge_fp2`, a zero refused unless allowed),
  `:57-83` (`draws`: the label absorbed, then the scalar, then per generator `a` then `u`: `1 + 2t` draws);
* `zkp-core/src/transcript.rs:139-148` (`challenge_fp2`: one squeeze, two 128-bit halves), `:155-167`
  (`challenge_indices`: four 8-byte chunks per squeeze, each masked by `bound − 1`);
* `wide/row_fold.rs:584-623` (`start`: absorbs, then `ε` by `tr.draw()`), `:625-637` (`advance`: the round message
  `[c, q]` absorbed, then the fold point), `:790-813` (`replay`: `k` rounds);
* `wide/row_fold/native.rs:576-592` (`transcript`, `source_positions`: W2's root absorbed, then
  `challenge_indices(checks, domain)`), `:1498-1547` (`replay_first`: the positions, A's and H's columns authenticated,
  the targets absorbed before the BAT draws); `wide/row_fold/native/tower/joint.rs:90-131` (J's bind: one
  `draw_field(…, true)` per site), `:133-192` (J's `start`, positions and `replay_first`);
* `wide/row_fold/native/source.rs:271-314` (the block's bind: the roots and values absorbed, then one draw per claim).

**The rung's rounds are the same for the first rung's child and every later rung**: `ε`, `k` fold rounds, the
positions, the BAT draws (`Transition::replay` and `replay_first` share `start`/`advance`/the positions/`draws`). So the
instance is proved ONCE, for any `LaterRung` (`rung_rbrWide`); the first rung's child is `firstRung … θ` at the draws
the bind produced (`B6bFirstSound.lean`), J2's later rungs are `binLaterRung`.
* `RungRd`: how a digest transcript is read (round widths, the default digest, the message decoders, the challenge
  derivations). `rungSt`: the state, from `B6bTowerSound.lean`'s round predicates: before, `Good`; after `ε` and each
  fold round, `AliveFold`; after the positions, `AliveCol`; after the BAT draws, the next rung's claim on the next
  message is TRUE at the draws (`nextVal = nextTgt`): the W2 claim the first rung hands down.
* **`rung_rbrWide`**: `RbrWide (k + 3)` with per-round error `rungErr`, the maximum of `1/|E|·βE` (`eps_round`),
  `max(B, deg)/|E|·βR` (`fold_round`), `((N − (e + 1))/N)^t·βJ` (`col_round`) and `1/|E|·βB` (`bat_round`), for ANY
  derivations with bias factors `β` (the premises `hE`, `hR`, `hJ`, `hB`).
* `bindSt`, **`bind_rbrWide`**: the bind, one round: before, `FirstSrcGood`; after, the first rung's statement at the
  draws. Error `1/|E|·βT` (`bind_round`).
* `batOrder` (the code's draw order: the scalar, then `a₀, u₀, a₁, u₁, …`), `rungRdCode`, **`rung_rbrWide_code`**,
  **`bind_rbrWide_code`**: the code's derivations (`challenge_fp2` for `ε`, each fold point and each bind/BAT draw,
  `challenge_indices` for the positions), biases `(1 + p/2^128)²`, `1`, `(1 + p/2^128)^(2(1+2t))`,
  `(1 + p/2^128)^(2·|claims|)`.
* `bias_pow_le_three_halves`, **`firstRungV2_rungErr_le`**, **`jointSource_rungErr_le`**, `bind_err_le`: at the
  installed first rungs (the /2 block's `2^20 × 2^21`, 275 checks, 7 fold rounds; J's `2^19 × 2^20`, 275 checks, 5
  rounds) every round of the child is within `2^-106`, and the bind's round too.

**What is not here.** The two halves composed on their two transcripts (`B6bFirstNest.lean`); the placement of these
rounds in the block's executable transcript (several absorbs per round in the code, the reader of
`ExecComposeFS.lean` takes one); the identification of the final state with the executable `W2Good`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstSound
import ZK60Formal.ExecOpeningFS

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open Finset Prob Code Polynomial ZK60.Sound

/-! ## Reading a rung's digest transcript -/

/-- **How a rung's digest transcript is read**: `k` fold rounds and `t` positions; the round widths (`wE` for `ε`, `wR`
per fold point, `wJ` for the positions, `wB` for the BAT draws); a default digest; the message decoders (`gM` the U sum
of round `ε`, `gR` a fold round's message, `gY` the next rung's message, decoded from what the positions round binds);
the challenge derivations. -/
structure RungRd (E ι ν Msg M D : Type) where
  k : ℕ
  t : ℕ
  wE : ℕ
  wR : ℕ
  wJ : ℕ
  wB : ℕ
  d₀ : D
  gM : M → E
  gR : M → Msg
  gY : M → ν → E
  chE : (Fin wE → D) → E
  chR : (Fin wR → D) → E
  chJ : (Fin wJ → D) → Fin t → ι
  chB : (Fin wB → D) → Option (Fin t × Bool) → E

namespace RungRd

variable {E ι ν Msg M D : Type} [Field E] (Rd : RungRd E ι ν Msg M D)

/-- The round widths: `ε`, the `k` fold rounds, the positions, the BAT draws. -/
def w : ℕ → ℕ := fun i =>
  if i = 0 then Rd.wE else if i ≤ Rd.k then Rd.wR else if i = Rd.k + 1 then Rd.wJ else Rd.wB

/-- `ε`, from round 0's digests. -/
def eps : List (M × List D) → E
  | [] => 0
  | e :: _ => Rd.chE (vecOf Rd.d₀ Rd.wE e.2)

/-- The U sum, round 0's message. -/
def mask : List (M × List D) → E
  | [] => 0
  | e :: _ => Rd.gM e.1

/-- The fold rounds' entries (rounds `1 … k`). -/
def fents (τ : List (M × List D)) : List (M × List D) := (τ.drop 1).take Rd.k

/-- The fold points so far (zero beyond). -/
def rho (τ : List (M × List D)) : ℕ → E := fun j =>
  (((Rd.fents τ)[j]?).map (fun e => Rd.chR (vecOf Rd.d₀ Rd.wR e.2))).getD 0

/-- The running target: `mask + ε·T`, then each fold round's polynomial at its point (`advance`). -/
def tgt (rp : Msg → E → E[X]) (T : E) (τ : List (M × List D)) : E :=
  (Rd.fents τ).foldl (fun s e => (rp (Rd.gR e.1) s).eval (Rd.chR (vecOf Rd.d₀ Rd.wR e.2))) (Rd.mask τ + Rd.eps τ * T)

/-- The next rung's message, from round `k + 1`'s message. -/
def y (τ : List (M × List D)) : ν → E := ((τ[Rd.k + 1]?).map (fun e => Rd.gY e.1)).getD 0

/-- The positions, from round `k + 1`'s digests. -/
def pos (τ : List (M × List D)) : Fin Rd.t → ι :=
  Rd.chJ (vecOf Rd.d₀ Rd.wJ (((τ[Rd.k + 1]?).map Prod.snd).getD []))

/-- The BAT draws, from round `k + 2`'s digests. -/
def beta (τ : List (M × List D)) : Option (Fin Rd.t × Bool) → E :=
  Rd.chB (vecOf Rd.d₀ Rd.wB (((τ[Rd.k + 2]?).map Prod.snd).getD []))

theorem w_zero : Rd.w 0 = Rd.wE := by simp [w]

theorem w_fold {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ Rd.k) : Rd.w i = Rd.wR := by
  unfold w
  rw [if_neg (show ¬ i = 0 by omega), if_pos h2]

theorem w_cols : Rd.w (Rd.k + 1) = Rd.wJ := by
  unfold w
  rw [if_neg (show ¬ Rd.k + 1 = 0 by omega), if_neg (show ¬ Rd.k + 1 ≤ Rd.k by omega), if_pos rfl]

theorem w_bat : Rd.w (Rd.k + 2) = Rd.wB := by
  unfold w
  rw [if_neg (show ¬ Rd.k + 2 = 0 by omega), if_neg (show ¬ Rd.k + 2 ≤ Rd.k by omega),
    if_neg (show ¬ Rd.k + 2 = Rd.k + 1 by omega)]

/-- The widths are positive when each of the four is. -/
theorem w_pos_all (h : 0 < Rd.wE ∧ 0 < Rd.wR ∧ 0 < Rd.wJ ∧ 0 < Rd.wB) (i : ℕ) : 0 < Rd.w i := by
  unfold w
  split_ifs
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

variable {Rd}

theorem eps_snoc {τ : List (M × List D)} (hτ : τ ≠ []) (e : M × List D) : Rd.eps (τ ++ [e]) = Rd.eps τ := by
  cases τ with
  | nil => exact absurd rfl hτ
  | cons a τ => rfl

theorem mask_snoc {τ : List (M × List D)} (hτ : τ ≠ []) (e : M × List D) : Rd.mask (τ ++ [e]) = Rd.mask τ := by
  cases τ with
  | nil => exact absurd rfl hτ
  | cons a τ => rfl

theorem eps_one (m : M) (ds : List D) : Rd.eps [(m, ds)] = Rd.chE (vecOf Rd.d₀ Rd.wE ds) := rfl

theorem fents_one (e : M × List D) : Rd.fents [e] = [] := by simp [fents]

theorem fents_length {τ : List (M × List D)} (h2 : τ.length ≤ Rd.k + 1) : (Rd.fents τ).length = τ.length - 1 := by
  simp only [fents, List.length_take, List.length_drop]
  omega

theorem fents_snoc_lt {τ : List (M × List D)} (h1 : 1 ≤ τ.length) (h2 : τ.length ≤ Rd.k) (e : M × List D) :
    Rd.fents (τ ++ [e]) = Rd.fents τ ++ [e] := by
  have hd : (τ.drop 1).length ≤ Rd.k := by
    simp only [List.length_drop]
    omega
  have hd' : ([e] : List (M × List D)).length ≤ Rd.k - (τ.drop 1).length := by
    simp only [List.length_drop, List.length_singleton]
    omega
  unfold fents
  rw [List.drop_append_of_le_length h1, List.take_append, List.take_of_length_le hd, List.take_of_length_le hd']

theorem fents_snoc_ge {τ : List (M × List D)} (h : Rd.k + 1 ≤ τ.length) (e : M × List D) :
    Rd.fents (τ ++ [e]) = Rd.fents τ := by
  have hz : Rd.k - (τ.drop 1).length = 0 := by
    simp only [List.length_drop]
    omega
  unfold fents
  rw [List.drop_append_of_le_length (show 1 ≤ τ.length by omega), List.take_append, hz, List.take_zero,
    List.append_nil]

/-- Appending to a list updates its `getD` reading at the old length. -/
theorem getD_map_snoc {α β : Type} [Zero β] (f : α → β) (l : List α) (a : α) :
    (fun j => ((l ++ [a])[j]?.map f).getD 0) = Function.update (fun j => (l[j]?.map f).getD 0) l.length (f a) := by
  funext j
  rcases lt_trichotomy j l.length with h | rfl | h
  · rw [Function.update_of_ne (show j ≠ l.length by omega), List.getElem?_append_left h]
  · rw [Function.update_self, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [Function.update_of_ne (show j ≠ l.length by omega),
      List.getElem?_eq_none (show (l ++ [a]).length ≤ j by
        simp only [List.length_append, List.length_singleton]; omega),
      List.getElem?_eq_none (show l.length ≤ j by omega)]

theorem rho_snoc_lt {τ : List (M × List D)} (h1 : 1 ≤ τ.length) (h2 : τ.length ≤ Rd.k) (m : M) (ds : List D) :
    Rd.rho (τ ++ [(m, ds)]) = Function.update (Rd.rho τ) (τ.length - 1) (Rd.chR (vecOf Rd.d₀ Rd.wR ds)) := by
  have hl : (Rd.fents τ).length = τ.length - 1 := fents_length (show τ.length ≤ Rd.k + 1 by omega)
  unfold rho
  rw [fents_snoc_lt h1 h2, ← hl]
  exact getD_map_snoc (fun e => Rd.chR (vecOf Rd.d₀ Rd.wR e.2)) (Rd.fents τ) (m, ds)

theorem rho_snoc_ge {τ : List (M × List D)} (h : Rd.k + 1 ≤ τ.length) (e : M × List D) :
    Rd.rho (τ ++ [e]) = Rd.rho τ := by
  unfold rho
  rw [fents_snoc_ge h]

theorem rho_one (e : M × List D) : Rd.rho [e] = fun _ => 0 := by
  unfold rho
  rw [fents_one]
  rfl

theorem tgt_snoc_lt (rp : Msg → E → E[X]) (T : E) {τ : List (M × List D)} (h1 : 1 ≤ τ.length) (h2 : τ.length ≤ Rd.k)
    (m : M) (ds : List D) :
    Rd.tgt rp T (τ ++ [(m, ds)]) = (rp (Rd.gR m) (Rd.tgt rp T τ)).eval (Rd.chR (vecOf Rd.d₀ Rd.wR ds)) := by
  have hne : τ ≠ [] := by
    rintro rfl
    simp at h1
  unfold tgt
  rw [fents_snoc_lt h1 h2, eps_snoc hne, mask_snoc hne, List.foldl_append]
  rfl

theorem tgt_snoc_ge (rp : Msg → E → E[X]) (T : E) {τ : List (M × List D)} (h : Rd.k + 1 ≤ τ.length)
    (e : M × List D) : Rd.tgt rp T (τ ++ [e]) = Rd.tgt rp T τ := by
  have hne : τ ≠ [] := by
    rintro rfl
    simp at h
  unfold tgt
  rw [fents_snoc_ge h, eps_snoc hne, mask_snoc hne]

theorem tgt_one (rp : Msg → E → E[X]) (T : E) (m : M) (ds : List D) :
    Rd.tgt rp T [(m, ds)] = Rd.gM m + Rd.chE (vecOf Rd.d₀ Rd.wE ds) * T := by
  unfold tgt
  rw [fents_one]
  rfl

theorem y_snoc_eq {τ : List (M × List D)} (h : τ.length = Rd.k + 1) (m : M) (ds : List D) :
    Rd.y (τ ++ [(m, ds)]) = Rd.gY m := by
  unfold y
  rw [List.getElem?_append_right (show τ.length ≤ Rd.k + 1 by omega), h, Nat.sub_self]
  rfl

theorem pos_snoc_eq {τ : List (M × List D)} (h : τ.length = Rd.k + 1) (m : M) (ds : List D) :
    Rd.pos (τ ++ [(m, ds)]) = Rd.chJ (vecOf Rd.d₀ Rd.wJ ds) := by
  unfold pos
  rw [List.getElem?_append_right (show τ.length ≤ Rd.k + 1 by omega), h, Nat.sub_self]
  rfl

theorem y_snoc_ge {τ : List (M × List D)} (h : Rd.k + 2 ≤ τ.length) (e : M × List D) :
    Rd.y (τ ++ [e]) = Rd.y τ := by
  unfold y
  rw [List.getElem?_append_left (show Rd.k + 1 < τ.length by omega)]

theorem pos_snoc_ge {τ : List (M × List D)} (h : Rd.k + 2 ≤ τ.length) (e : M × List D) :
    Rd.pos (τ ++ [e]) = Rd.pos τ := by
  unfold pos
  rw [List.getElem?_append_left (show Rd.k + 1 < τ.length by omega)]

theorem beta_snoc_eq {τ : List (M × List D)} (h : τ.length = Rd.k + 2) (m : M) (ds : List D) :
    Rd.beta (τ ++ [(m, ds)]) = Rd.chB (vecOf Rd.d₀ Rd.wB ds) := by
  unfold beta
  rw [List.getElem?_append_right (show τ.length ≤ Rd.k + 2 by omega), h, Nat.sub_self]
  rfl

end RungRd

/-! ## A rung's rounds, round by round -/

/-- **A rung's per-round error**: the maximum of `ε`'s `1/|E|`, a fold round's `max(B, deg)/|E|`, the positions'
`((N − (e + 1))/N)^t` and the BAT's `1/|E|`, each times its derivation's bias factor. -/
noncomputable def rungErr (E ι : Type) [Fintype E] [Fintype ι] (B dg e t : ℕ) (βE βR βJ βB : ℝ≥0∞) : ℝ≥0∞ :=
  max (((1 : ℕ) : ℝ≥0∞) / Fintype.card E * βE)
    (max (((max B dg : ℕ) : ℝ≥0∞) / Fintype.card E * βR)
      (max ((((Fintype.card ι - (e + 1) : ℕ) : ℝ≥0∞) / Fintype.card ι) ^ t * βJ)
        ((1 : ℝ≥0∞) / Fintype.card E * βB)))

section RungFS

variable {E ι μ ν R Msg M D Sx : Type} [Field E] [Fintype ι] [Fintype R]

/-- **The data a rung's statement names**: the committed source table `V`, U's committed row `u`, the target `T`. -/
structure RungData (E ι R : Type) where
  V : R → ι → E
  u : ι → E
  T : E

/-- **A rung's state on digest transcripts** (`B6bTowerSound.lean`'s round predicates): before, the statement is
true (`Good`); after `ε` and after each fold round, `AliveFold`; after the positions, `AliveCol`; after the BAT draws,
the next rung's claim on the next message holds at the draws (`nextVal = nextTgt`). -/
def rungSt (Rd : RungRd E ι ν Msg M D) (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R) (x : Sx)
    (τ : List (M × List D)) : Prop :=
  if τ.length = 0 then (G x).Good (dat x).V (dat x).T
  else if τ.length ≤ Rd.k + 1 then
    (G x).AliveFold (dat x).V (dat x).u (Rd.eps τ) (τ.length - 1) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ)
  else if τ.length = Rd.k + 2 then
    (G x).AliveCol (dat x).V (dat x).u (Rd.eps τ) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.y τ) (Rd.pos τ)
  else (G x).nextVal (Rd.eps τ) (Rd.rho τ) (Rd.y τ) (Rd.pos τ) (Rd.beta τ)
    = (G x).nextTgt (dat x).V (dat x).u (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.pos τ) (Rd.beta τ)

variable (Rd : RungRd E ι ν Msg M D) (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R) (x : Sx)

theorem rungSt_nil : rungSt Rd G dat x [] ↔ (G x).Good (dat x).V (dat x).T := by
  unfold rungSt
  rw [if_pos List.length_nil]

theorem rungSt_fold {τ : List (M × List D)} (h1 : 1 ≤ τ.length) (h2 : τ.length ≤ Rd.k + 1) :
    rungSt Rd G dat x τ
      ↔ (G x).AliveFold (dat x).V (dat x).u (Rd.eps τ) (τ.length - 1) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) := by
  unfold rungSt
  rw [if_neg (show ¬ τ.length = 0 by omega), if_pos h2]

theorem rungSt_col {τ : List (M × List D)} (h : τ.length = Rd.k + 2) :
    rungSt Rd G dat x τ
      ↔ (G x).AliveCol (dat x).V (dat x).u (Rd.eps τ) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.y τ)
          (Rd.pos τ) := by
  unfold rungSt
  rw [if_neg (show ¬ τ.length = 0 by omega), if_neg (show ¬ τ.length ≤ Rd.k + 1 by omega), if_pos h]

/-- **The final state**: the next rung's claim on the next message holds at the BAT draws. -/
theorem rungSt_fin {τ : List (M × List D)} (h : Rd.k + 3 ≤ τ.length) :
    rungSt Rd G dat x τ
      ↔ (G x).nextVal (Rd.eps τ) (Rd.rho τ) (Rd.y τ) (Rd.pos τ) (Rd.beta τ)
        = (G x).nextTgt (dat x).V (dat x).u (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.pos τ) (Rd.beta τ) := by
  unfold rungSt
  rw [if_neg (show ¬ τ.length = 0 by omega), if_neg (show ¬ τ.length ≤ Rd.k + 1 by omega),
    if_neg (show ¬ τ.length = Rd.k + 2 by omega)]

/-- **A rung's rounds are round-by-round sound** (`k + 3` rounds, vector challenges), for any derivations with bias
factors `βE`, `βR`, `βJ`, `βB`, with error `rungErr`: `eps_round`, `fold_round`, `col_round` and `bat_round` of
`B6bTowerSound.lean`, one per round. For any `LaterRung` family with the same `k`, radius `e`, degree bound `dg` and
fold gap `B`: the first rung's child (`firstRung … θ`) and J2's later rungs (`binLaterRung`). -/
theorem rung_rbrWide [Fintype E] [DecidableEq E] [DecidableEq ι] [Nonempty ι] [Nonempty R] [Fintype D] [Nonempty D]
    {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = Rd.k) (hdeg : ∀ x, (G x).deg ≤ dg)
    (he : ∀ x, (G x).e = e) (βE βR βJ βB : ℝ≥0∞)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB) :
    RbrWide (Rd.k + 3) Rd.w (rungSt Rd G dat) (rungErr E ι B dg e Rd.t βE βR βJ βB) where
  round x τ m hτ hns := by
    rcases (by omega : τ.length = 0 ∨ (1 ≤ τ.length ∧ τ.length ≤ Rd.k) ∨ τ.length = Rd.k + 1
        ∨ τ.length = Rd.k + 2) with h0 | ⟨h1, h2⟩ | h3 | h4
    · -- round `ε`
      obtain rfl : τ = [] := List.length_eq_zero_iff.mp h0
      refine (le_of_eq (prob_ofFn_congr (D := D) Rd.w_zero
        (fun ds => rungSt Rd G dat x ([] ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hE fun ε => (G x).AliveFold (dat x).V (dat x).u ε 0 (fun _ => 0) (Rd.gM m + ε * (dat x).T)).trans ?_)
      · have hb' : rungSt Rd G dat x [(m, List.ofFn b)] := hb
        have hl1 : 1 ≤ ([(m, List.ofFn b)] : List (M × List D)).length := by
          simp only [List.length_singleton]; omega
        have hl2 : ([(m, List.ofFn b)] : List (M × List D)).length ≤ Rd.k + 1 := by
          simp only [List.length_singleton]; omega
        rw [rungSt_fold Rd G dat x hl1 hl2, RungRd.eps_one, RungRd.rho_one, RungRd.tgt_one, vecOf_ofFn] at hb'
        exact hb'
      · refine le_trans (mul_le_mul' ((G x).eps_round (hOk x) ((rungSt_nil Rd G dat x).not.mp hns) _ _ _) le_rfl) ?_
        exact le_max_left _ _
    · -- a fold round
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h1
      have hdead := (rungSt_fold Rd G dat x h1 (by omega)).not.mp hns
      refine (le_of_eq (prob_ofFn_congr (D := D) (Rd.w_fold h1 h2)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hR fun z => (G x).AliveFold (dat x).V (dat x).u (Rd.eps τ) (τ.length - 1 + 1)
          (Function.update (Rd.rho τ) (τ.length - 1) z) (((G x).rp (Rd.gR m) (Rd.tgt (G x).rp (dat x).T τ)).eval z)).trans
          ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl1 : 1 ≤ (τ ++ [(m, List.ofFn b)]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hl2 : (τ ++ [(m, List.ofFn b)]).length ≤ Rd.k + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hl : (τ ++ [(m, List.ofFn b)]).length - 1 = τ.length - 1 + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [rungSt_fold Rd G dat x hl1 hl2, RungRd.eps_snoc hne, RungRd.rho_snoc_lt h1 h2,
          RungRd.tgt_snoc_lt _ _ h1 h2, hl, vecOf_ofFn] at hb'
        exact hb'
      · have hi : τ.length - 1 < (G x).k := by rw [hk x]; omega
        refine le_trans (mul_le_mul' (le_trans ((G x).fold_round (hOk x) hi hdead (Rd.gR m))
          (ENNReal.div_le_div_right (Nat.cast_le.mpr (max_le_max le_rfl (hdeg x))) _)) le_rfl) ?_
        exact le_trans (le_max_left _ _) (le_max_right _ _)
    · -- the positions
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h3
      have hdead0 := (rungSt_fold Rd G dat x (τ := τ) (by omega) (by omega)).not.mp hns
      have hkk : τ.length - 1 = (G x).k := by rw [hk x]; omega
      rw [hkk] at hdead0
      refine (le_of_eq (prob_ofFn_congr (D := D) (show Rd.w τ.length = Rd.wJ by rw [h3]; exact Rd.w_cols)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hJ fun J => (G x).AliveCol (dat x).V (dat x).u (Rd.eps τ) (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ)
          (Rd.gY m) J).trans ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl : (τ ++ [(m, List.ofFn b)]).length = Rd.k + 2 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hk1 : Rd.k + 1 ≤ τ.length := by omega
        rw [rungSt_col Rd G dat x hl, RungRd.eps_snoc hne, RungRd.rho_snoc_ge hk1,
          RungRd.tgt_snoc_ge _ _ hk1, RungRd.y_snoc_eq h3, RungRd.pos_snoc_eq h3, vecOf_ofFn] at hb'
        exact hb'
      · have hc := (G x).col_round (hOk x) hdead0 (Rd.gY m) Rd.t
        rw [he x] at hc
        refine le_trans (mul_le_mul' hc le_rfl) ?_
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · -- the BAT draws
      have hne : τ ≠ [] := by
        rintro rfl
        simp at h4
      have hdead := (rungSt_col Rd G dat x h4).not.mp hns
      refine (le_of_eq (prob_ofFn_congr (D := D) (show Rd.w τ.length = Rd.wB by rw [h4]; exact Rd.w_bat)
        (fun ds => rungSt Rd G dat x (τ ++ [(m, ds)])))).trans ?_
      refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
        ((hB fun β => (G x).nextVal (Rd.eps τ) (Rd.rho τ) (Rd.y τ) (Rd.pos τ) β
          = (G x).nextTgt (dat x).V (dat x).u (Rd.rho τ) (Rd.tgt (G x).rp (dat x).T τ) (Rd.pos τ) β).trans ?_)
      · have hb' : rungSt Rd G dat x (τ ++ [(m, List.ofFn b)]) := hb
        have hl : Rd.k + 3 ≤ (τ ++ [(m, List.ofFn b)]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hk1 : Rd.k + 1 ≤ τ.length := by omega
        have hk2 : Rd.k + 2 ≤ τ.length := by omega
        rw [rungSt_fin Rd G dat x hl, RungRd.eps_snoc hne, RungRd.rho_snoc_ge hk1,
          RungRd.tgt_snoc_ge _ _ hk1, RungRd.y_snoc_ge hk2, RungRd.pos_snoc_ge hk2,
          RungRd.beta_snoc_eq h4, vecOf_ofFn] at hb'
        exact hb'
      · refine le_trans (mul_le_mul' ((G x).bat_round hdead) le_rfl) ?_
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

end RungFS

/-! ## The bind, one round -/

section BindFS

variable {E ι μ ν Q M D Sx : Type} [Field E] [Fintype ι] [Fintype μ] [Fintype Q] {k : ℕ}

/-- **The data the bind's statement names**: the claims' coefficient tables `C`, their values `v`, the committed
source table `V`. -/
structure BindData (E ι μ Q : Type) (k : ℕ) where
  C : Q → (Fin k → Bool) → μ → E
  v : Q → E
  V : (Fin k → Bool) → ι → E

/-- **The bind's state**: before, the source claims are true of the committed table (`FirstSrcGood`); after, the first
rung's statement at the draws `θ` (round 0's digests read by `chT`) is true. -/
def bindSt (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    (dat : Sx → BindData E ι μ Q k) (wT : ℕ) (chT : (Fin wT → D) → Q → E) (d₀ : D) (x : Sx) :
    List (M × List D) → Prop
  | [] => FirstSrcGood enc e (dat x).C (dat x).v (dat x).V
  | p :: _ => (firstRung enc e k (dat x).C (chT (vecOf d₀ wT p.2)) uw src upart).Good (dat x).V
      (firstTarget (dat x).v (chT (vecOf d₀ wT p.2)))

/-- **The bind is round-by-round sound** (one round, one draw per claim) with error `1/|E|·βT` (`bind_round`), for any
derivation `chT` with bias factor `βT`. -/
theorem bind_rbrWide [Fintype E] [DecidableEq E] [DecidableEq Q] [Fintype D] [Nonempty D]
    (enc : (μ → E) →ₗ[E] (ι → E)) (e : ℕ) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E)
    (dat : Sx → BindData E ι μ Q k) (wT : ℕ) (chT : (Fin wT → D) → Q → E) (d₀ : D) (βT : ℝ≥0∞)
    (hT : ∀ Ev : (Q → E) → Prop, (PMF.uniformOfFintype (Fin wT → D)).toOuterMeasure {b | Ev (chT b)}
      ≤ (PMF.uniformOfFintype (Q → E)).toOuterMeasure {y | Ev y} * βT) :
    RbrWide (M := M) 1 (fun _ => wT) (bindSt enc e uw src upart dat wT chT d₀)
      ((1 : ℝ≥0∞) / Fintype.card E * βT) where
  round x τ m hτ hns := by
    obtain rfl : τ = [] := List.length_eq_zero_iff.mp (by omega)
    refine le_trans (MeasureTheory.measure_mono fun b hb => ?_)
      ((hT fun θ => (firstRung enc e k (dat x).C θ uw src upart).Good (dat x).V (firstTarget (dat x).v θ)).trans ?_)
    · have hb' : bindSt enc e uw src upart dat wT chT d₀ x [(m, List.ofFn b)] := hb
      simp only [bindSt, vecOf_ofFn] at hb'
      exact hb'
    · exact mul_le_mul' (bind_round enc e (dat x).C (dat x).v uw src upart hns) le_rfl

end BindFS

/-! ## The code's derivations -/

section Code

open ZK60.Exec

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The code's BAT draw order** (`draws`, `bat.rs:57-83`): the scalar first, then per position `q` its `a` (the
folded source's draw, `false`) and its `u` (`true`): index `0`, then `1 + 2q`, `2 + 2q`. -/
def batOrder (t : ℕ) : Option (Fin t × Bool) ≃ Fin (1 + 2 * t) :=
  (Equiv.optionCongr ((Equiv.prodCongr (Equiv.refl (Fin t)) finTwoEquiv.symm).trans finProdFinEquiv)).trans
    ((finSuccEquiv (t * 2)).symm.trans (finCongr (by ring)))

theorem batOrder_none (t : ℕ) : ((batOrder t none : Fin (1 + 2 * t)) : ℕ) = 0 := by
  simp [batOrder]

theorem batOrder_some (t : ℕ) (q : Fin t) (c : Bool) :
    ((batOrder t (some (q, c)) : Fin (1 + 2 * t)) : ℕ) = 1 + 2 * q + (if c then 1 else 0) := by
  have h0 : (finTwoEquiv.symm false : Fin 2) = 0 := by decide
  have h1 : (finTwoEquiv.symm true : Fin 2) = 1 := by decide
  cases c <;> simp [batOrder, finProdFinEquiv, h0, h1] <;> omega

/-- **The code's reading of a rung's transcript**: `ε` and each fold point one `challenge_fp2` (`fp2Field` of one
squeeze), the positions `challenge_indices(t, 2^h)` (`m2` squeezes), the BAT draws `1 + 2t` `challenge_fp2`s in
`batOrder`; digests `Dg`, default `dg0`; the message decoders are the caller's. -/
def rungRdCode {ν Msg M : Type} (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h k t m2 : ℕ) (hnQ : t ≤ m2 * 4)
    (gM : M → F) (gR : M → Msg) (gY : M → ν → F) : RungRd F (Fin (2 ^ h)) ν Msg M Dg where
  k := k
  t := t
  wE := 1
  wR := 1
  wJ := m2
  wB := 1 + 2 * t
  d₀ := dg0
  gM := gM
  gR := gR
  gY := gY
  chE := chalTheta p eF
  chR := chalTheta p eF
  chJ := idxCode h hnQ
  chB := chalRows p eF (batOrder t)

/-- The bias of one `challenge_fp2`, `(1 + p/2^128)`. -/
noncomputable def fp2Bias (p : ℕ) : ℝ≥0∞ := 1 + (p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)

/-- **A rung's rounds with the code's derivations are round-by-round sound**, with error
`rungErr … (bias²) (bias²) 1 (bias^(2(1+2t)))`. -/
theorem rung_rbrWide_code {μ ν R Msg M Sx : Type} [Fintype R] [Nonempty R] (p : ℕ) [NeZero p]
    (eF : ZMod p × ZMod p ≃ F) {h : ℕ} (hh : h ≤ 64) (k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg)
    (gY : M → ν → F) (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R)
    {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = k) (hdeg : ∀ x, (G x).deg ≤ dg)
    (he : ∀ x, (G x).e = e) :
    RbrWide (k + 3) (rungRdCode p eF h k t m2 hnQ gM gR gY).w (rungSt (rungRdCode p eF h k t m2 hnQ gM gR gY) G dat)
      (rungErr F (Fin (2 ^ h)) B dg e t (fp2Bias p ^ 2) (fp2Bias p ^ 2) 1 (fp2Bias p ^ (2 * (1 + 2 * t)))) := by
  have : Nonempty F := ⟨eF 0⟩
  exact rung_rbrWide (rungRdCode p eF h k t m2 hnQ gM gR gY) G dat hOk hk hdeg he _ _ _ _
    (chalTheta_prob_le p eF) (chalTheta_prob_le p eF) (idxCode_prob_le hh hnQ)
    (chalRows_prob_le p eF (batOrder t))

/-- **The bind with the code's derivation** (one `challenge_fp2` per claim, in the claims' order `eQ`): round-by-round
sound with error `1/|E|·bias^(2·|claims|)`. -/
theorem bind_rbrWide_code {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ}
    (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ) (uw : (μ → F) → ℕ → F)
    (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) :
    RbrWide (M := M) 1 (fun _ => wT) (bindSt enc e uw src upart dat wT (chalRows p eF eQ) dg0)
      ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias p ^ (2 * wT)) := by
  have : Nonempty F := ⟨eF 0⟩
  exact bind_rbrWide enc e uw src upart dat wT (chalRows p eF eQ) dg0 _ (chalRows_prob_le p eF eQ)

/-! ### The L8-5 transfer: the two halves on the code's chain -/

/-- **A rung's rounds as a sub-protocol on the code's chain** (`toCSub`): its window at entry `a`, the round schedule
`k + 3` rounds of `rungRdCode`'s widths (labels `lab`, messages where `hasMsg`), its statement read off the header by
`xOf`, its messages decoded from the absorbed bytes by `dec`, its error `rungErr` at the code's biases. -/
noncomputable def rungCSub {μ ν R Msg M Sx : Type} [Fintype R] (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h k t m2 : ℕ)
    (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg) (gY : M → ν → F) (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg)
    (dat : Sx → RungData F (Fin (2 ^ h)) R) (B dg e : ℕ) (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8)
    (xOf : List (ZK60.Exec.TItem × Dig) → Sx) (dec : List UInt8 → M) (rel : List (ZK60.Exec.TItem × Dig) → Prop) :
    CSub Dig :=
  toCSub a ⟨k + 3, (rungRdCode p eF h k t m2 hnQ gM gR gY).w, hasMsg, lab⟩
    (rungErr F (Fin (2 ^ h)) B dg e t (fp2Bias p ^ 2) (fp2Bias p ^ 2) 1 (fp2Bias p ^ (2 * (1 + 2 * t))))
    (rungSt (rungRdCode p eF h k t m2 hnQ gM gR gY) G dat) xOf dec rel

/-- **A rung's rounds are round-by-round sound on the code's chain** (`rbrWide_toCode` on `rung_rbrWide_code`): the
`hR` premise of `fs_code_chain_sound_sched` for this sub-protocol. -/
theorem rungCSub_rbr {μ ν R Msg M Sx : Type} [Fintype R] [Nonempty R] (p : ℕ) [NeZero p] (eF : ZMod p × ZMod p ≃ F)
    {h : ℕ} (hh : h ≤ 64) (k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg) (gY : M → ν → F)
    (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R) {d B dg e : ℕ}
    (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = k) (hdeg : ∀ x, (G x).deg ≤ dg) (he : ∀ x, (G x).e = e)
    (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (ZK60.Exec.TItem × Dig) → Sx)
    (dec : List UInt8 → M) (rel : List (ZK60.Exec.TItem × Dig) → Prop) :
    RbrWide (rungCSub p eF h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).R.n
      (rungCSub p eF h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).R.w
      (rungCSub p eF h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).St
      (rungCSub p eF h k t m2 hnQ gM gR gY G dat B dg e a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (rung_rbrWide_code p eF hh k t m2 hnQ gM gR gY G dat hOk hk hdeg he)

/-- **The bind as a sub-protocol on the code's chain**: one round of `wT` squeezes. -/
noncomputable def bindCSub {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] {k : ℕ} (p : ℕ)
    (eF : ZMod p × ZMod p ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ) (uw : (μ → F) → ℕ → F)
    (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (ZK60.Exec.TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (ZK60.Exec.TItem × Dig) → Prop) : CSub Dig :=
  toCSub a ⟨1, fun _ => wT, hasMsg, lab⟩ ((1 : ℝ≥0∞) / Fintype.card F * fp2Bias p ^ (2 * wT))
    (bindSt enc e uw src upart dat wT (chalRows p eF eQ) dg0) xOf dec rel

/-- **The bind is round-by-round sound on the code's chain** (`rbrWide_toCode` on `bind_rbrWide_code`). -/
theorem bindCSub_rbr {ι μ ν Q M Sx : Type} [Fintype ι] [Fintype μ] [Fintype Q] [DecidableEq Q] {k : ℕ} (p : ℕ)
    [NeZero p] (eF : ZMod p × ZMod p ≃ F) (enc : (μ → F) →ₗ[F] (ι → F)) (e : ℕ) (uw : (μ → F) → ℕ → F)
    (src upart : (ν → F) → μ → F) (dat : Sx → BindData F ι μ Q k) {wT : ℕ} (eQ : Q ≃ Fin wT) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (ZK60.Exec.TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (ZK60.Exec.TItem × Dig) → Prop) :
    RbrWide (bindCSub p eF enc e uw src upart dat eQ a hasMsg lab xOf dec rel).R.n
      (bindCSub p eF enc e uw src upart dat eQ a hasMsg lab xOf dec rel).R.w
      (bindCSub p eF enc e uw src upart dat eQ a hasMsg lab xOf dec rel).St
      (bindCSub p eF enc e uw src upart dat eQ a hasMsg lab xOf dec rel).ε :=
  rbrWide_toCode a _ _ _ xOf dec rel (bind_rbrWide_code (M := M) p eF enc e uw src upart dat eQ)

end Code

/-! ## Numbers at the installed first rungs -/

section Numbers

open ZK60.Circuit (gP)

/-- **The bias, many times over, is at most `3/2`**: `(1 + p/2^128)^j ≤ 3/2` for `p ≤ 2^64`, `j ≤ 2^61`
(`one_add_pow_le`). -/
theorem bias_pow_le_three_halves {p j : ℕ} (hp : p ≤ 2 ^ 64) (hj : j ≤ 2 ^ 61) :
    fp2Bias p ^ j ≤ ((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
  have hx : 2 * (j : ℝ≥0∞) * ((p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ≤ ((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
    rw [← mul_div_assoc, show (2 : ℝ≥0∞) * j * p = ((2 * j * p : ℕ) : ℝ≥0∞) by push_cast; ring]
    refine natCast_div_le_div (by positivity) (by norm_num) ?_
    calc 2 * j * p * 2 ≤ 2 * 2 ^ 61 * 2 ^ 64 * 2 := by gcongr
      _ ≤ 1 * 2 ^ 128 := by norm_num
  have hx1 : 2 * (j : ℝ≥0∞) * ((p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ≤ 1 :=
    hx.trans (by rw [Nat.cast_one, Nat.cast_ofNat]; exact ENNReal.div_le_of_le_mul (by norm_num))
  calc fp2Bias p ^ j ≤ 1 + 2 * (j : ℝ≥0∞) * ((p : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) := one_add_pow_le _ j hx1
    _ ≤ ((2 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.div_self (by norm_num) (by norm_num)]
        exact add_le_add le_rfl hx
    _ = ((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.add_div, ← Nat.cast_add]

/-- A small numerator over `p²` times the bias: `a/p² · 3/2 ≤ 2^-106` for `a ≤ 2^21`. -/
theorem small_bias_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {a j : ℕ} (ha : a ≤ 2 ^ 21)
    (hj : j ≤ 2 ^ 61) : (a : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ j ≤ (2⁻¹ : ℝ≥0∞) ^ 106 := by
  rw [inv_two_pow_eq, hF]
  calc (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * fp2Bias gP ^ j
      ≤ (a : ℝ≥0∞) / ((gP ^ 2 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) := by
        exact mul_le_mul' le_rfl (bias_pow_le_three_halves (by norm_num [gP]) hj)
    _ = ((a * 3 : ℕ) : ℝ≥0∞) / ((gP ^ 2 * 2 : ℕ) : ℝ≥0∞) := natCast_div_mul_div _ _ _ _
    _ ≤ _ := natCast_div_le_div (by norm_num [gP]) (by norm_num) (by
        calc a * 3 * 2 ^ 106 ≤ 2 ^ 21 * 3 * 2 ^ 106 := by gcongr
          _ ≤ 1 * (gP ^ 2 * 2) := by norm_num [gP])

set_option exponentiation.threshold 300 in
/-- The /2 block's first rung: `(1573001/2^21)^275 ≤ 2^-106` (its radius is `524150`). -/
theorem firstRungV2_col_nat :
    (2 ^ 21 - (firstRungV2.radius + 1)) ^ 275 * 2 ^ 106 ≤ 1 * (2 ^ 21) ^ 275 := by
  rw [show firstRungV2.radius = 524150 by decide]
  norm_num

set_option exponentiation.threshold 300 in
/-- J's source rung: `(786569/2^20)^275 ≤ 2^-106` (its radius is `262006`). -/
theorem jointSource_col_nat :
    (2 ^ 20 - (ZK60.J.sourceRung.radius + 1)) ^ 275 * 2 ^ 106 ≤ 1 * (2 ^ 20) ^ 275 := by
  rw [show ZK60.J.sourceRung.radius = 262006 by decide]
  norm_num

/-- **A first rung's child within `2^-106` per round** at code length `2^c` (`c ≤ 21`), `275` positions and the
column term below `2^-106`. -/
theorem rungErr_code_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {c e : ℕ} (hc1 : 1 ≤ c)
    (hc : c ≤ 21) (hcol : (2 ^ c - (e + 1)) ^ 275 * 2 ^ 106 ≤ 1 * (2 ^ c) ^ 275) :
    rungErr F (Fin (2 ^ c)) (2 ^ c) 2 e 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1 (fp2Bias gP ^ (2 * (1 + 2 * 275)))
      ≤ (2⁻¹ : ℝ≥0∞) ^ 106 := by
  have hN : 2 ≤ 2 ^ c := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
  refine max_le (small_bias_le hF (by norm_num) (by norm_num)) (max_le ?_ (max_le ?_ ?_))
  · rw [max_eq_left hN]
    exact small_bias_le hF (Nat.pow_le_pow_right (by norm_num) hc) (by norm_num)
  · rw [mul_one, Fintype.card_fin, natCast_div_pow, inv_two_pow_eq]
    exact natCast_div_le_div (by positivity) (by positivity) hcol
  · have := small_bias_le hF (a := 1) (j := 2 * (1 + 2 * 275)) (by norm_num) (by norm_num)
    rwa [Nat.cast_one] at this

/-- **The /2 block's first rung, each round of its child within `2^-106`**: `ε`, the 7 fold rounds (`2^21/p²`), the
275 positions, the BAT draws; the code's derivations' biases included. -/
theorem firstRungV2_rungErr_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) :
    rungErr F (Fin (2 ^ 21)) (2 ^ 21) 2 firstRungV2.radius 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
      (fp2Bias gP ^ (2 * (1 + 2 * 275))) ≤ (2⁻¹ : ℝ≥0∞) ^ 106 :=
  rungErr_code_le hF (by norm_num) le_rfl firstRungV2_col_nat

/-- **J's source rung, each round of its child within `2^-106`** (code `2^20`, 5 fold rounds, 275 positions). -/
theorem jointSource_rungErr_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) :
    rungErr F (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275 (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
      (fp2Bias gP ^ (2 * (1 + 2 * 275))) ≤ (2⁻¹ : ℝ≥0∞) ^ 106 :=
  rungErr_code_le hF (by norm_num) (by norm_num) jointSource_col_nat

/-- **The bind's round within `2^-106`** for up to `2^30` claims (the block binds 156, J 54). -/
theorem bind_err_le {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {wT : ℕ} (hw : wT ≤ 2 ^ 30) :
    (1 : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ (2 * wT) ≤ (2⁻¹ : ℝ≥0∞) ^ 106 := by
  have := small_bias_le hF (a := 1) (j := 2 * wT) (by norm_num) (by omega)
  rwa [Nat.cast_one] at this

end Numbers

end ZK60.B6b
