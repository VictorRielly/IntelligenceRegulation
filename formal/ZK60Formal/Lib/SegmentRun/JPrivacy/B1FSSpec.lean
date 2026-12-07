/-
Route (b1), D110: the exposure specification of a Fiat–Shamir receipt model, and the three counting premises of
`ZKW16.FSModel.fs_step` (`hK`, `hKc`, `hU`) it discharges.

`B1ExposureSpec M x H` tags every point `i` of the model, at every draw `ω = (coins, values)`, with a selected
coordinate (`sel i ω`, a lens into the draws: a coin salt or an earlier answer), possibly chosen from earlier answers.
It asks:
* `sel_line`: the selector does not read its own coordinate (`B1Exposure.LineInv`);
* `exposes`: the point's query is injective in the selected coordinate;
* `pair`: for every earlier point, along the later point's selected line, the earlier query is constant (it does not
  read the coordinate: FRESH) or always different from the later one (FORMAT-SEPARATED); the choice may vary per draw;
* `depF`: the oracle points the model reads directly (`FSModel.dep`, the public header chain) lie in one finite set;
* `dbl`, `sel₂`: the points that expose two coordinates (Merkle nodes: both children), for the `2^-512` rate;
* `hsel`, `hout`: at every value vector, every hidden point exposes a coin coordinate that the receipt does not read;
* `nS`, `nD`, `nH`: per-draw caps on the single, double and hidden points.

Proved: `B1ExposureSpec.hK` (`#hit ≤ N·nS/|D| + N·nD/|D|²`), `B1ExposureSpec.hKc`
(`#coll ≤ pairs·(N/|D|) + k·(N·|depF|/|D|)`), `B1ExposureSpec.hU` (`#hidden hit ≤ nH·(|C|·q₂/|D|)`), from
`B1Exposure.b1_hit_card_on`, `b1_pair_card`, `b1_mem_card`. These are exactly `fs_step`'s `hK`, `hKc`, `hU` shapes.

Lenses: `valLens` (an answer), `coinLens` (a coin coordinate, lifted), `valPairLens` (two distinct answers).
`b1_line_card_on`: the conditioning lemma on a class of draws closed along the selected lines, with the selector
line-invariant only there (`#{P ∧ A}·|E| ≤ Σ_{ω ∈ A} m ω`), for selectors that are adaptive-correct only on a good
class (e.g. when applied to oracle coordinates before an earlier hit).

Fixture `toyM` (3 points, `C = Bool × Bool`, `D = Bool`): a hidden salted leaf, a chain point reading answer `0`, and a
point whose exposed answer is `1` or `0` by a coin (branch-dependent exposure; when it reads answer `0`, which point 1
also reads, it is format-separated). `toySpec : B1ExposureSpec toyM () H`. Non-vacuity: the hidden-hit bound evaluates
to `2` of `4` coins with a hit of positive mass. Failure fixture: `toyReusePts` (two points reading answer `0` with one
format) collide on every draw, and neither `pair` branch holds for them.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Exposure

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec

open Finset
open Classical
open ZK60.ZKW16 (FSModel Causal)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity

/-! ## The conditioning lemma on a closed class of draws -/

/-- **`b1_line_card` restricted to a class `A`** that is closed along the selected lines and on which the selector is
line-invariant (for selectors that are only adaptive-correct on a good class, e.g. no earlier hit of an oracle
coordinate): `#{P ∧ A} · |E| ≤ Σ_{ω ∈ A} m ω`. -/
theorem b1_line_card_on {Ω E : Type} [Fintype Ω] [Fintype E] {σ : Ω → B1Lens Ω E}
    (A : Ω → Prop) [DecidablePred A]
    (hA : ∀ ω, A ω → ∀ e, A ((σ ω).set ω e) ∧ σ ((σ ω).set ω e) = σ ω)
    (P : Ω → Prop) [DecidablePred P] (m : Ω → ℕ)
    (hP : ∀ ω, A ω → (univ.filter (fun e : E => P ((σ ω).set ω e))).card ≤ m ω) :
    (univ.filter (fun ω => P ω ∧ A ω)).card * Fintype.card E ≤ ∑ ω ∈ univ.filter A, m ω := by
  have hinv : ∀ ω e, A ω → b1Swap σ (b1Swap σ (ω, e)) = (ω, e) := by
    intro ω e hω
    simp only [b1Swap]
    rw [(hA ω hω e).2, (σ ω).set_set, (σ ω).set_get, (σ ω).get_set]
  have h1 : (univ.filter (fun ω => P ω ∧ A ω)).card * Fintype.card E
      = (univ.filter (fun p : Ω × E => P p.1 ∧ A p.1)).card := by
    rw [card_filter_prod_fst, card_filter (fun ω => P ω ∧ A ω), sum_mul]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases h : P ω ∧ A ω <;> simp [h]
  have h2 : (univ.filter (fun p : Ω × E => P p.1 ∧ A p.1)).card
      = (univ.filter (fun p : Ω × E => P (b1Swap σ p).1 ∧ A p.1)).card := by
    refine card_nbij' (b1Swap σ) (b1Swap σ) ?_ ?_ ?_ ?_
    · rintro ⟨ω, e⟩ hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [hinv ω e hp.2]
      exact ⟨hp.1, (hA ω hp.2 e).1⟩
    · rintro ⟨ω, e⟩ hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨hp.1, (hA ω hp.2 e).1⟩
    · rintro ⟨ω, e⟩ hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact hinv ω e hp.2
    · rintro ⟨ω, e⟩ hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact hinv ω e hp.2
  have h3 : (univ.filter (fun p : Ω × E => P (b1Swap σ p).1 ∧ A p.1)).card
      = ∑ ω : Ω, (univ.filter (fun e : E => P ((σ ω).set ω e) ∧ A ω)).card := by
    rw [card_filter_prod_fst]
    rfl
  rw [h1, h2, h3, sum_filter]
  refine sum_le_sum (fun ω _ => ?_)
  by_cases hω : A ω
  · rw [ite_eq_left hω]
    refine (card_le_card (fun e he => ?_)).trans (hP ω hω)
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact he.1
  · rw [ite_eq_right hω]
    refine Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun e _ he => hω he.2)))

/-! ## Lenses into the draws `C × (Fin k → D)` -/

/-- One answer `j`, as a lens into the draws. -/
def valLens {C D : Type} {k : ℕ} (j : Fin k) : B1Lens (C × (Fin k → D)) D where
  get ω := ω.2 j
  set ω e := (ω.1, Function.update ω.2 j e)
  get_set ω e := Function.update_self j e ω.2
  set_get ω := by simp only [Function.update_eq_self]
  set_set ω e e' := by simp only [Function.update_idem]

/-- A coin lens, lifted to the draws. -/
def coinLens {C D V : Type} (L : B1Lens C D) : B1Lens (C × V) D where
  get ω := L.get ω.1
  set ω e := (L.set ω.1 e, ω.2)
  get_set ω e := L.get_set ω.1 e
  set_get ω := by simp only [L.set_get]
  set_set ω e e' := by simp only [L.set_set]

/-- Two distinct answers (a Merkle node's two children), as one lens into the draws. -/
def valPairLens {C D : Type} {k : ℕ} (j₁ j₂ : Fin k) (h : j₁ ≠ j₂) : B1Lens (C × (Fin k → D)) (D × D) where
  get ω := (ω.2 j₁, ω.2 j₂)
  set ω e := (ω.1, Function.update (Function.update ω.2 j₁ e.1) j₂ e.2)
  get_set ω e := by
    simp only [Function.update_self, Function.update_of_ne h, Prod.mk.eta]
  set_get ω := by simp only [Function.update_eq_self]
  set_set ω e e' := by
    refine Prod.ext rfl (funext fun t => ?_)
    simp only [Function.update_apply]
    split_ifs <;> rfl

/-! ## The exposure specification -/

variable {Q D X C Out : Type} [DecidableEq Q]

/-- Point `i` as a function of the draws `(coins, values)`. -/
def ptAt (M : FSModel Q D X C Out) (x : X) (H : Q → D) (i : Fin M.k) (ω : C × (Fin M.k → D)) : Q :=
  M.pts x ω.1 H ω.2 i

/-- **The (b1) exposure specification of a receipt model at `(x, H)`** (see the header). -/
structure B1ExposureSpec (M : FSModel Q D X C Out) (x : X) (H : Q → D) where
  sel : Fin M.k → C × (Fin M.k → D) → B1Lens (C × (Fin M.k → D)) D
  sel_line : ∀ i, LineInv (sel i)
  exposes : ∀ i, Exposes (sel i) (ptAt M x H i)
  pair : ∀ i' i : Fin M.k, i'.val < i.val → ∀ ω,
    (∀ e, ptAt M x H i' ((sel i ω).set ω e) = ptAt M x H i' ω) ∨
      (∀ e, ptAt M x H i' ((sel i ω).set ω e) ≠ ptAt M x H i ((sel i ω).set ω e))
  depF : Finset Q
  dep_sub : ∀ c, M.dep x c ⊆ ↑depF
  dbl : Fin M.k → C × (Fin M.k → D) → Prop
  sel₂ : Fin M.k → C × (Fin M.k → D) → B1Lens (C × (Fin M.k → D)) (D × D)
  sel₂_line : ∀ i, LineInv (sel₂ i)
  exposes₂ : ∀ i ω, dbl i ω → ∀ e e',
    ptAt M x H i ((sel₂ i ω).set ω e) = ptAt M x H i ((sel₂ i ω).set ω e') → e = e'
  dbl_line : ∀ i ω e, dbl i ((sel i ω).set ω e) ↔ dbl i ω
  dbl_line₂ : ∀ i ω e, dbl i ((sel₂ i ω).set ω e) ↔ dbl i ω
  nS : ℕ
  nD : ℕ
  cntS : ∀ ω, (univ.filter (fun i => ¬ dbl i ω)).card ≤ nS
  cntD : ∀ ω, (univ.filter (fun i => dbl i ω)).card ≤ nD
  hsel : Fin M.k → (Fin M.k → D) → C → B1Lens C D
  hsel_line : ∀ i v, LineInv (hsel i v)
  hexposes : ∀ i v, ¬ M.vis v i → Exposes (hsel i v) (fun c => M.pts x c H v i)
  hout : ∀ i v, ¬ M.vis v i → ∀ c e, M.out x ((hsel i v c).set c e) v = M.out x c v
  nH : ℕ
  cntH : ∀ v, (univ.filter (fun i => ¬ M.vis v i)).card ≤ nH

namespace B1ExposureSpec

variable {M : FSModel Q D X C Out} {x : X} {H : Q → D}

/-- Summing a per-draw cap over the points: `Σ_i #{ω | A i ω} ≤ |Ω| · n` when every draw has at most `n` such points. -/
theorem sum_card_le {Ω : Type} [Fintype Ω] {k : ℕ} (A : Fin k → Ω → Prop) [∀ i ω, Decidable (A i ω)] (n : ℕ)
    (h : ∀ ω, (univ.filter (fun i => A i ω)).card ≤ n) :
    ∑ i : Fin k, (univ.filter (fun ω => A i ω)).card ≤ Fintype.card Ω * n := by
  calc ∑ i : Fin k, (univ.filter (fun ω => A i ω)).card
      = ∑ i : Fin k, ∑ ω : Ω, (if A i ω then 1 else 0) := sum_congr rfl (fun i _ => card_filter _ _)
    _ = ∑ ω : Ω, ∑ i : Fin k, (if A i ω then 1 else 0) := sum_comm
    _ = ∑ ω : Ω, (univ.filter (fun i => A i ω)).card := sum_congr rfl (fun ω _ => (card_filter _ _).symm)
    _ ≤ ∑ _ω : Ω, n := sum_le_sum (fun ω _ => h ω)
    _ = Fintype.card Ω * n := by rw [sum_const, card_univ, smul_eq_mul]

/-- `#(P) = #(P ∧ ¬A) + #(P ∧ A)`. -/
theorem card_split {Ω : Type} [Fintype Ω] (P A : Ω → Prop) [DecidablePred P] [DecidablePred A] :
    (univ.filter P).card = (univ.filter (fun ω => P ω ∧ ¬ A ω)).card + (univ.filter (fun ω => P ω ∧ A ω)).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun ω _ => ?_)
  by_cases h1 : P ω <;> by_cases h2 : A ω <;> simp [h1, h2]

/-- **`hK` of `fs_step`**: a fixed query is hit by some point on at most `N·nS/|D| + N·nD/|D|²` draws. -/
theorem hK [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpec M x H) (z : Q) :
    (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card
      ≤ Fintype.card (C × (Fin M.k → D)) * S.nS / Fintype.card D
        + Fintype.card (C × (Fin M.k → D)) * S.nD / Fintype.card (D × D) := by
  set N := Fintype.card (C × (Fin M.k → D))
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  have hDD0 : 0 < Fintype.card (D × D) := Fintype.card_pos
  have hS : ∀ i, (univ.filter (fun ω : C × (Fin M.k → D) => ptAt M x H i ω = z ∧ ¬ S.dbl i ω)).card
      * Fintype.card D ≤ (univ.filter (fun ω => ¬ S.dbl i ω)).card := fun i =>
    b1_hit_card_on (S.sel_line i) (ptAt M x H i) (fun ω => ¬ S.dbl i ω)
      (fun ω e => not_congr (S.dbl_line i ω e)) (fun ω _ => S.exposes i ω) z
  have hDb : ∀ i, (univ.filter (fun ω : C × (Fin M.k → D) => ptAt M x H i ω = z ∧ S.dbl i ω)).card
      * Fintype.card (D × D) ≤ (univ.filter (fun ω => S.dbl i ω)).card := fun i =>
    b1_hit_card_on (S.sel₂_line i) (ptAt M x H i) (fun ω => S.dbl i ω)
      (fun ω e => S.dbl_line₂ i ω e) (fun ω h => S.exposes₂ i ω h) z
  have sS : (∑ i : Fin M.k, (univ.filter (fun ω : C × (Fin M.k → D) =>
      ptAt M x H i ω = z ∧ ¬ S.dbl i ω)).card) ≤ N * S.nS / Fintype.card D := by
    rw [Nat.le_div_iff_mul_le hD0, sum_mul]
    exact (sum_le_sum (fun i _ => hS i)).trans (sum_card_le (fun i ω => ¬ S.dbl i ω) S.nS S.cntS)
  have sD : (∑ i : Fin M.k, (univ.filter (fun ω : C × (Fin M.k → D) =>
      ptAt M x H i ω = z ∧ S.dbl i ω)).card) ≤ N * S.nD / Fintype.card (D × D) := by
    rw [Nat.le_div_iff_mul_le hDD0, sum_mul]
    exact (sum_le_sum (fun i _ => hDb i)).trans (sum_card_le (fun i ω => S.dbl i ω) S.nD S.cntD)
  have hsub : univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)
      ⊆ (univ : Finset (Fin M.k)).biUnion (fun i => univ.filter (fun ω => ptAt M x H i ω = z)) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hs ⊢
    exact hs
  calc (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card
      ≤ ∑ i : Fin M.k, (univ.filter (fun ω => ptAt M x H i ω = z)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ = ∑ i : Fin M.k, ((univ.filter (fun ω => ptAt M x H i ω = z ∧ ¬ S.dbl i ω)).card
          + (univ.filter (fun ω => ptAt M x H i ω = z ∧ S.dbl i ω)).card) :=
        sum_congr rfl (fun i _ => card_split (fun ω => ptAt M x H i ω = z) (fun ω => S.dbl i ω))
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add sS sD

/-- **`hKc` of `fs_step`**: two points collide, or one lands in the dependency set, on at most
`pairs·(N/|D|) + k·(N·|depF|/|D|)` draws. -/
theorem hKc [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpec M x H) :
    (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1)).card
      ≤ (univ.filter (fun p : Fin M.k × Fin M.k => p.1.val < p.2.val)).card
          * (Fintype.card (C × (Fin M.k → D)) / Fintype.card D)
        + M.k * (Fintype.card (C × (Fin M.k → D)) * S.depF.card / Fintype.card D) := by
  set N := Fintype.card (C × (Fin M.k → D))
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  let Ω := C × (Fin M.k → D)
  let pairs : Finset (Fin M.k × Fin M.k) := univ.filter (fun p => p.1.val < p.2.val)
  let badPairs : Finset Ω := pairs.biUnion (fun p => univ.filter (fun ω => ptAt M x H p.1 ω = ptAt M x H p.2 ω))
  let badDep : Finset Ω := (univ : Finset (Fin M.k)).biUnion (fun i => univ.filter (fun ω => ptAt M x H i ω ∈ S.depF))
  have hsub : univ.filter (fun s : Ω =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1) ⊆ badPairs ∪ badDep := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [mem_union]
    rcases hs with hni | ⟨i, hi⟩
    · left
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      have hneVal : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      simp only [badPairs, mem_biUnion, pairs, mem_filter, mem_univ, true_and]
      rcases Nat.lt_or_gt_of_ne hneVal with hlt | hgt
      · exact ⟨(i, j), hlt, hij⟩
      · exact ⟨(j, i), hgt, hij.symm⟩
    · right
      simp only [badDep, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨i, S.dep_sub s.1 hi⟩
  have hpCard : badPairs.card ≤ pairs.card * (N / Fintype.card D) := by
    calc badPairs.card
        ≤ ∑ p ∈ pairs, (univ.filter (fun ω => ptAt M x H p.1 ω = ptAt M x H p.2 ω)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (N / Fintype.card D) := by
          refine sum_le_sum fun p hp => ?_
          have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
          rw [Nat.le_div_iff_mul_le hD0]
          exact b1_pair_card (S.sel_line p.2) (S.exposes p.2) (ptAt M x H p.1) (S.pair p.1 p.2 hlt)
      _ = pairs.card * (N / Fintype.card D) := by rw [sum_const, smul_eq_mul]
  have hdCard : badDep.card ≤ M.k * (N * S.depF.card / Fintype.card D) := by
    calc badDep.card
        ≤ ∑ i : Fin M.k, (univ.filter (fun ω => ptAt M x H i ω ∈ S.depF)).card := card_biUnion_le
      _ ≤ ∑ _i : Fin M.k, (N * S.depF.card / Fintype.card D) := by
          refine sum_le_sum fun i _ => ?_
          rw [Nat.le_div_iff_mul_le hD0]
          exact b1_mem_card (S.sel_line i) (S.exposes i) (fun _ => ()) (fun _ _ => rfl) (fun _ => S.depF)
            S.depF.card (fun _ => le_rfl)
      _ = M.k * (N * S.depF.card / Fintype.card D) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hpCard hdCard))

/-- **`hU` of `fs_step`**: at every value vector, a query set read off the receipt catches a hidden point on at most
`nH·(|C|·q₂/|D|)` coins. -/
theorem hU [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpec M x H) (q₂ : ℕ) (v : Fin M.k → D)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂) :
    (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))).card
      ≤ S.nH * (Fintype.card C * q₂ / Fintype.card D) := by
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  let hid : Finset (Fin M.k) := univ.filter (fun i => ¬ M.vis v i)
  have hsub : univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))
      ⊆ hid.biUnion (fun i => univ.filter (fun c => M.pts x c H v i ∈ Z' (M.out x c v))) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hid] at hc ⊢
    exact hc
  calc (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))).card
      ≤ ∑ i ∈ hid, (univ.filter (fun c => M.pts x c H v i ∈ Z' (M.out x c v))).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ hid, (Fintype.card C * q₂ / Fintype.card D) := by
        refine sum_le_sum fun i hi => ?_
        have hnv : ¬ M.vis v i := (mem_filter.mp hi).2
        rw [Nat.le_div_iff_mul_le hD0]
        exact b1_mem_card (S.hsel_line i v) (S.hexposes i v hnv) (fun c => M.out x c v) (S.hout i v hnv) Z' q₂ hZ
    _ = hid.card * (Fintype.card C * q₂ / Fintype.card D) := by rw [sum_const, smul_eq_mul]
    _ ≤ S.nH * (Fintype.card C * q₂ / Fintype.card D) := Nat.mul_le_mul_right _ (S.cntH v)

end B1ExposureSpec

/-! ## Fixture: three points, branch-dependent exposure -/

/-- The toy points: a hidden salted leaf, a chain point on answer `0`, and a point on answer `1` (coin bit set) or on
answer `0` with another format (coin bit clear). -/
def toyPts (c : Bool × Bool) (v : Fin 3 → Bool) (i : Fin 3) : Bool × Bool × Bool :=
  if i.val = 0 then (false, c.1, false)
  else if i.val = 1 then (true, v 0, false)
  else (true, if c.2 then v 1 else v 0, !c.2)

/-- The toy receipt: the last answer and the visible coin bit (the salt `c.1` is never shown). -/
def toyOut (c : Bool × Bool) (v : Fin 3 → Bool) : Bool × Bool := (v 2, c.2)

theorem toyPts_causal (c : Bool × Bool) : Causal (fun v => toyPts c v) := by
  intro v v' i h
  show toyPts c v i = toyPts c v' i
  fin_cases i
  · rfl
  · simp [toyPts, h 0 (by decide)]
  · simp [toyPts, h 0 (by decide), h 1 (by decide)]

/-- **The toy receipt model.** -/
def toyM : FSModel (Bool × Bool × Bool) Bool Unit (Bool × Bool) (Bool × Bool) where
  k := 3
  dep _ _ := ∅
  pts _ c _ v := toyPts c v
  out _ c v := toyOut c v
  vis _ i := i.val ≠ 0
  vp o _ v i := toyPts (false, o.2) v i
  causal _ c _ := toyPts_causal c
  sep _ _ _ _ _ _ := rfl
  vis_pts _ c _ v i hi := by
    show toyPts c v i = toyPts (false, (toyOut c v).2) v i
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl

/-- The toy's salt lens on the coins. -/
def toySaltLens : B1Lens (Bool × Bool) Bool where
  get c := c.1
  set c e := (e, c.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The toy's selector: the salt for point `0`, answer `0` for point `1`, answer `1` or `0` by the coin bit for point
`2`. -/
def toySelS (i : Fin 3) (ω : (Bool × Bool) × (Fin 3 → Bool)) : B1Lens ((Bool × Bool) × (Fin 3 → Bool)) Bool :=
  if i.val = 0 then coinLens toySaltLens
  else if i.val = 1 then valLens 0
  else valLens (if ω.1.2 then 1 else 0)

/-- The coins as a pair lens (the toy has no double point). -/
def toyCoinsLens : B1Lens ((Bool × Bool) × (Fin 3 → Bool)) (Bool × Bool) where
  get ω := ω.1
  set ω e := (e, ω.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

theorem toySelS_line (i : Fin 3) : LineInv (toySelS i) := by
  intro ω e
  unfold toySelS
  by_cases h0 : i.val = 0
  · simp only [h0, ite_true]
  · by_cases h1 : i.val = 1
    · simp only [h0, h1, ite_false, ite_true]
    · simp only [h0, h1, ite_false, valLens]

theorem toySpec_exposes (H : Bool × Bool × Bool → Bool) (i : Fin toyM.k) :
    Exposes (toySelS i) (ptAt toyM () H i) := by
  have h : ∀ i : Fin 3, Exposes (toySelS i)
      (fun ω : (Bool × Bool) × (Fin 3 → Bool) => toyPts ω.1 ω.2 i) := by
    unfold Exposes toySelS toyPts coinLens valLens toySaltLens
    decide
  exact h i

theorem toySpec_pair (H : Bool × Bool × Bool → Bool) : ∀ i' i : Fin toyM.k, i'.val < i.val → ∀ ω,
    (∀ e, ptAt toyM () H i' ((toySelS i ω).set ω e) = ptAt toyM () H i' ω) ∨
      (∀ e, ptAt toyM () H i' ((toySelS i ω).set ω e) ≠ ptAt toyM () H i ((toySelS i ω).set ω e)) := by
  have h : ∀ i' i : Fin 3, i'.val < i.val → ∀ ω : (Bool × Bool) × (Fin 3 → Bool),
      (∀ e, toyPts ((toySelS i ω).set ω e).1 ((toySelS i ω).set ω e).2 i' = toyPts ω.1 ω.2 i') ∨
        (∀ e, toyPts ((toySelS i ω).set ω e).1 ((toySelS i ω).set ω e).2 i'
          ≠ toyPts ((toySelS i ω).set ω e).1 ((toySelS i ω).set ω e).2 i) := by
    unfold toySelS toyPts coinLens valLens toySaltLens
    decide
  exact h

/-- **The toy exposure specification.** -/
noncomputable def toySpec (H : Bool × Bool × Bool → Bool) : B1ExposureSpec toyM () H where
  sel := toySelS
  sel_line := toySelS_line
  exposes := toySpec_exposes H
  pair := toySpec_pair H
  depF := ∅
  dep_sub _ := by simp [toyM]
  dbl _ _ := False
  sel₂ _ _ := toyCoinsLens
  sel₂_line _ _ _ := rfl
  exposes₂ _ _ h := h.elim
  dbl_line _ _ _ := Iff.rfl
  dbl_line₂ _ _ _ := Iff.rfl
  nS := 3
  nD := 0
  cntS _ := (card_le_univ _).trans (by simp [toyM])
  cntD _ := by simp
  hsel _ _ _ := toySaltLens
  hsel_line _ _ _ _ := rfl
  hexposes i _ hi := by
    have hi0 : i.val = 0 := by simpa [toyM] using hi
    intro c e e' h
    simp only [toyM, toyPts, hi0, ite_true, toySaltLens, Prod.mk.injEq] at h
    exact h.2.1
  hout _ _ _ _ _ := rfl
  nH := 1
  cntH v := by
    refine (card_le_card (t := {(0 : Fin 3)}) (fun i hi => ?_)).trans (by simp)
    simp only [mem_filter, toyM, not_not] at hi
    exact mem_singleton.mpr (Fin.ext hi.2)

/-- The toy's hidden-hit event at `v = 0` against the one-query set `{(false, true, false)}`: the salt is `true`. -/
theorem toy_hidden_hit :
    0 < (univ.filter (fun c : Bool × Bool => ∃ i, ¬ toyM.vis (fun _ => false) i ∧
        toyM.pts () c (fun _ => false) (fun _ => false) i ∈
          (fun _ : Bool × Bool => ({(false, true, false)} : Finset (Bool × Bool × Bool)))
            (toyM.out () c (fun _ => false)))).card ∧
      (univ.filter (fun c : Bool × Bool => ∃ i, ¬ toyM.vis (fun _ => false) i ∧
        toyM.pts () c (fun _ => false) (fun _ => false) i ∈
          (fun _ : Bool × Bool => ({(false, true, false)} : Finset (Bool × Bool × Bool)))
            (toyM.out () c (fun _ => false)))).card
        ≤ (toySpec (fun _ => false)).nH * (Fintype.card (Bool × Bool) * 1 / Fintype.card Bool) ∧
      (toySpec (fun _ => false)).nH * (Fintype.card (Bool × Bool) * 1 / Fintype.card Bool)
        < Fintype.card (Bool × Bool) := by
  refine ⟨?_, (toySpec (fun _ => false)).hU 1 (fun _ => false)
    (fun _ => ({(false, true, false)} : Finset (Bool × Bool × Bool))) (fun _ => (card_singleton _).le), ?_⟩
  · refine card_pos.mpr ⟨(true, false), ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨0, by decide⟩, by simp [toyM], by simp [toyM, toyPts]⟩
  · show (1 : ℕ) * (Fintype.card (Bool × Bool) * 1 / Fintype.card Bool) < Fintype.card (Bool × Bool)
    simp [Fintype.card_prod, Fintype.card_bool]

/-- Failure fixture: two points reading answer `0` with one format. They collide on every draw, so no `pair` tag
exists for them (`toyReuse_noPair`) and the collision count is the whole draw space. -/
def toyReusePts (v : Fin 2 → Bool) (_i : Fin 2) : Bool × Bool := (true, v 0)

theorem toyReuse_noPair :
    ¬ ((∀ e, toyReusePts ((valLens (C := Unit) (D := Bool) (0 : Fin 2)).set ((), fun _ => true) e).2 0
          = toyReusePts (fun _ => true) 0) ∨
        (∀ e, toyReusePts ((valLens (C := Unit) (D := Bool) (0 : Fin 2)).set ((), fun _ => true) e).2 0
          ≠ toyReusePts ((valLens (C := Unit) (D := Bool) (0 : Fin 2)).set ((), fun _ => true) e).2 1)) ∧
      (univ.filter (fun ω : Unit × (Fin 2 → Bool) =>
        ¬ Function.Injective (toyReusePts ω.2))).card = Fintype.card (Unit × (Fin 2 → Bool)) := by
  refine ⟨?_, ?_⟩
  · unfold toyReusePts valLens
    decide
  · rw [filter_true_of_mem (fun ω _ hinj => absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)), card_univ]

/-- **Non-vacuity**: the toy model with its exposure specification (branch-dependent exposure, a format-separated
pair, a fresh pair, a hidden salt), and `hU` evaluated: a hit of positive mass, bound `2/4 < 1`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := B1ExposureSpec toyM () (fun _ => false)
  premises S := S.nH = 1 ∧ S.sel = toySelS
  honestAccepts S :=
    0 < (univ.filter (fun c : Bool × Bool => ∃ i, ¬ toyM.vis (fun _ => false) i ∧
        toyM.pts () c (fun _ => false) (fun _ => false) i ∈
          (fun _ : Bool × Bool => ({(false, true, false)} : Finset (Bool × Bool × Bool)))
            (toyM.out () c (fun _ => false)))).card ∧
      (univ.filter (fun c : Bool × Bool => ∃ i, ¬ toyM.vis (fun _ => false) i ∧
        toyM.pts () c (fun _ => false) (fun _ => false) i ∈
          (fun _ : Bool × Bool => ({(false, true, false)} : Finset (Bool × Bool × Bool)))
            (toyM.out () c (fun _ => false)))).card
        ≤ S.nH * (Fintype.card (Bool × Bool) * 1 / Fintype.card Bool) ∧
      S.nH * (Fintype.card (Bool × Bool) * 1 / Fintype.card Bool) < Fintype.card (Bool × Bool)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨toySpec (fun _ => false), ⟨rfl, rfl⟩, toy_hidden_hit⟩

end ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec
