/-
D102 step 3.2 (`ZK60_D102_LEAN_COMPONENTS.md` §1.4, §3.2, §4 row 3): **the one hash-chain theorem.**

The tree proves the hash-chain (fresh-hit) argument four times, each version stronger in one direction only:
* `chain_sound` (`FSChain.lean`): one chain, single-item steps, one escape count `k` per step;
* `chain_sound_wide` (`FSWide.lean`): one chain, vector steps, one error `ε` per hash position: `(q + ℓ + 1)·ε`;
* `chain_sound_wide_seq_step` (`FSPathWide.lean`): one chain, per-step errors, the verifier's own chain charged
  path-wise: `q·εmax + B`;
* `tree_sound_wide` (`FSTree.lean`): a FAMILY of chains (forks and a join), branch steps read off the traced path, one
  error `ε`: `(q + v)·ε`.
Every protocol-level Fiat–Shamir theorem of the tree (the round-by-round, zone, schedule, code-chain, codec and tree
forms) is a lift onto one of the four. **`chain_sound_sched`** has all four strengths at once: any verifier `V` hashing
a family of chains (each whole steps of its branch, the family possibly reading the oracle, as a join does), branch
steps read off the traced path, per-step errors `e τ it ≤ εmax`, and the verifier's own positions charged through a
READER `rd` of its log (the chain its next query extends; `none` charges `εmax`). The bound is

  `q·εmax + B + collBound (q + v) D + collBound (q + v + 1) D`,

`B` any bound on the verifier's charges along its own log (`hB`). One union over all queries, whatever the number of
chains; the query-free part is the sum along the verifier's own chains, not `(ℓ + 1)·ε`.

* `rdErr`, `schedErr`: the charge at a verifier's position (read through `rd`) and at any position of the run (the
  prover's: `εmax`, found by replaying the prover, `OC.replay`); `schedErr_le`.
* `schedBad`: `FSTree.lean`'s `stepBadT`, restricted at a verifier's position where `rd` names a chain to the case
  where the traced chain IS that chain; `stepBadT_prob_le_at`, `schedBad_prob_le`: its probability is at most the
  charge.
* `schedErr_sum_le`: the charges along the run sum to at most `q·εmax + B`.
* `flip_subset_sched`: the event inclusion for one chain of the family (`FSTree.lean`'s `flip_subset` with the
  step-local stability premise of `chain_sound_wide_seq_step`, and the reader's restriction discharged from `hrd`: a
  named chain is logged before the query and ends at its digest, so without a collision the trace-back returns it).
* **`chain_sound_sched`**: the theorem, from `Lib/FSChainHit.lean`'s `wideHitP_prob_le_pos`.
* The one-chain reader: `oneRd` (the verifier's chain read back from its log, `vChainOf`), `oneRd_ok` (it meets
  `hrd`), `oneRd_sum` (its charges are the verifier's charge `vSumFrom`), `vSumFrom_const_le`.
* **`chain_sound_one`**: the one-chain instance, `FSPathWide.lean`'s `chain_sound_wide_seq_step` statement (its
  compatibility alias is in `Lib/FSChainCompat.lean`).

**Error terms** (D103): `q·εmax + B + collBound (q + v) D + collBound (q + v + 1) D`, explicit in the prover's query
count `q`, the largest step error `εmax`, the verifier's path charge `B`, its query budget `v` and `|D|`.

**Non-vacuity.** A chain that exists on finite types (`smallChain`: items `Bool`, digests `Fin 8`, oracle domain
`Option (Fin 8 × Bool)`), single-item steps (`oneSteps`), the state "some digest is `0`" (`smallSt`), step error
`1/8`. `nonVacuity`: the theorem's premises on this instance (the step bound, the verifier's query budget and its
charge) and the verifier's chain of the honest heads `[true]` alive at its end under the oracle `0`. False-claim
fixture: the zero-query prover `zeroProver` outputs the heads `[true]` whose empty prefix is doomed; under the chosen
oracle (all answers `0`) the chain escapes (`fixture_event`), `chainFixture` applies `chain_sound_sched` (`q = 0`,
`B = 1/8`, `v = 2`), and `fixture_bound_lt_one` evaluates the bound to `5/8 < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.FSChainHit

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound

/-! ## The charges -/

section Charges

variable {It Q D : Type}

/-- **The verifier's charge at one of its positions**: `εmax` when the reader names no chain; otherwise the error of
the step its query starts, from the chain the reader names (`0` for a query that is no link). -/
noncomputable def rdErr (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) {α : Type}
    (rd : α → List (Q × D) → Option (List (It × D))) (o : α) (P : List (Q × D)) (y : Q) : ℝ≥0∞ :=
  match rd o P with
  | none => εmax
  | some ρ =>
    match C.ldec y with
    | none => 0
    | some p => e ρ p.2

/-- **The charge at a position of the run**: `εmax` at the prover's positions (its replay does not end within the log
before the query); at the verifier's, its charge read off its own log. -/
noncomputable def schedErr (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) {α : Type}
    (A : OC Q D α) (rd : α → List (Q × D) → Option (List (It × D))) (P : List (Q × D)) (y : Q) : ℝ≥0∞ :=
  match A.replay P with
  | none => εmax
  | some r => rdErr C e εmax rd r.1 (P.drop r.2) y

theorem rdErr_le (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax) {α : Type} (rd : α → List (Q × D) → Option (List (It × D))) (o : α)
    (P : List (Q × D)) (y : Q) : rdErr C e εmax rd o P y ≤ εmax := by
  unfold rdErr
  split
  · exact le_rfl
  · split
    · exact zero_le
    · exact he _ _

theorem schedErr_le (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax) {α : Type} (A : OC Q D α) (rd : α → List (Q × D) → Option (List (It × D)))
    (P : List (Q × D)) (y : Q) : schedErr C e εmax A rd P y ≤ εmax := by
  unfold schedErr
  split
  · exact le_rfl
  · exact rdErr_le C e εmax he rd _ _ _

/-- **The charges along the run** (the prover, then the verifier `V`) sum to at most `q·εmax + B`, for a verifier
whose charges along its own log sum to at most `B`. -/
theorem schedErr_sum_le (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax) {α β : Type} (A : OC Q D α) (V : α → OC Q D β)
    (rd : α → List (Q × D) → Option (List (It × D))) (q v : ℕ) (hA : A.Bounded q) (hV : ∀ o, (V o).Bounded v)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), ∑ t ∈ range v, gpos (rdErr C e εmax rd o) ((V o).runLog H).2 t ≤ B)
    (H : Q → D) :
    ∑ t ∈ range (q + v), gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t ≤ (q : ℝ≥0∞) * εmax + B := by
  set LA := (A.runLog H).2 with hLA
  set LV := ((V (A.run H)).runLog H).2 with hLV
  set k := LA.length with hk
  have hL : ((A.bind V).runLog H).2 = LA ++ LV := OC.runLog_bind H A V
  have hkq : k ≤ q := OC.runLog_length_le H A q hA
  have hlenV : LV.length ≤ v := OC.runLog_length_le H _ v (hV _)
  have hgle : ∀ t, gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t ≤ εmax := by
    intro t
    unfold gpos
    split
    · exact schedErr_le C e εmax he A rd _ _
    · exact zero_le
  have hgV : ∀ t, gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 (k + t)
      = gpos (rdErr C e εmax rd (A.run H)) LV t := by
    intro t
    have hrep : A.replay (LA ++ LV.take t) = some (A.run H, k) := OC.replay_runLog_append H A _
    have htake : (LA ++ LV).take (k + t) = LA ++ LV.take t := by
      rw [List.take_append, List.take_of_length_le (by omega), show k + t - LA.length = t by omega]
    have hget : (LA ++ LV)[k + t]? = LV[t]? := by
      rw [List.getElem?_append_right (by omega), show k + t - LA.length = t by omega]
    have hdrop : (LA ++ LV.take t).drop k = LV.take t := List.drop_left' rfl
    have hrd : ∀ y, schedErr C e εmax A rd (LA ++ LV.take t) y = rdErr C e εmax rd (A.run H) (LV.take t) y := by
      intro y
      unfold schedErr
      rw [hrep]
      exact congrArg (fun P => rdErr C e εmax rd (A.run H) P y) hdrop
    unfold gpos
    rw [hL, hget, htake]
    rcases LV[t]? with _ | en
    · rfl
    · exact hrd en.1
  calc ∑ t ∈ range (q + v), gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t
      ≤ ∑ t ∈ range (k + (q + v)), gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range k, gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t
          + ∑ t ∈ range (q + v), gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 (k + t) :=
        Finset.sum_range_add _ _ _
    _ ≤ (k : ℝ≥0∞) * εmax + ∑ t ∈ range (q + v), gpos (rdErr C e εmax rd (A.run H)) LV t := by
        refine add_le_add ?_ (le_of_eq (sum_congr rfl (fun t _ => hgV t)))
        calc ∑ t ∈ range k, gpos (schedErr C e εmax A rd) ((A.bind V).runLog H).2 t
            ≤ ∑ _t ∈ range k, εmax := sum_le_sum (fun t _ => hgle t)
          _ = (k : ℝ≥0∞) * εmax := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (q : ℝ≥0∞) * εmax + B := by
        refine add_le_add (mul_le_mul' (by exact_mod_cast hkq) le_rfl) ?_
        rw [show q + v = v + q by omega, Finset.sum_range_add]
        have hzero : ∑ t ∈ range q, gpos (rdErr C e εmax rd (A.run H)) LV (v + t) = 0 := by
          refine sum_eq_zero (fun t _ => ?_)
          unfold gpos
          rw [List.getElem?_eq_none (show LV.length ≤ v + t by omega)]
        rw [hzero, add_zero]
        exact hB H (A.run H)

end Charges

/-! ## The named sets -/

section Bad

variable {It Q D B : Type} [DecidableEq Q] [DecidableEq D]

/-- **The set named at a position**: `FSTree.lean`'s `stepBadT`; at a verifier's position where the reader names a
chain, only when the traced chain is that chain. -/
def schedBad (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) {α : Type} (A : OC Q D α)
    (rd : α → List (Q × D) → Option (List (It × D))) (P : List (Q × D)) (y : Q) (ds : List D) : Prop :=
  C.stepBadT S br b₀ St s ℓ P y ds ∧ ∀ r, A.replay P = some r → ∀ ρ, rd r.1 (P.drop r.2) = some ρ →
    ∀ d it τ, C.ldec y = some (d, it) → C.traceBack P (ℓ + 1) d = some τ → τ = ρ

variable [Fintype D] [Nonempty D]

/-- **The step-bad set of a query whose digest traces back to `τ`** has probability at most the error of `τ`'s next
step. -/
theorem stepBadT_prob_le_at (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) (e : List (It × D) → It → ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S (br (τ.map Prod.fst))).items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin ((S (br (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St P (τ ++ (S (br (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ e τ it)
    (P : List (Q × D)) (y : Q) (d : D) (it : It) (τ : List (It × D)) (hy : C.ldec y = some (d, it))
    (htb : C.traceBack P (ℓ + 1) d = some τ) :
    (PMF.uniformOfFintype (Fin (C.wdT S br b₀ ℓ P y) → D)).toOuterMeasure
      {b | C.stepBadT S br b₀ St s ℓ P y (List.ofFn b)} ≤ e τ it := by
  unfold ChainEnc.wdT ChainEnc.stepBadT
  rw [C.stQ_eq S br b₀ ℓ P hy htb]
  set S' := S (br (τ.map Prod.fst)) with hS'
  by_cases hc : s ≤ τ.length ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S'.items) ∧ ¬ St P τ
  · have hw : C.wdQ S' y = S'.wd it := by simp [ChainEnc.wdQ, hy]
    have hset : {b : Fin (C.wdQ S' y) → D | C.stepBad S' St s ℓ P y (List.ofFn b)}
        = {b | St P (τ ++ S'.ents it (List.ofFn b))} := by
      ext b
      simp only [ChainEnc.stepBad, hy, Option.some.injEq, Prod.mk.injEq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d', it', τ', ⟨rfl, rfl⟩, h2, -, -, -, h6⟩
        rw [htb] at h2
        cases h2
        exact h6
      · intro h
        exact ⟨d, it, τ, ⟨rfl, rfl⟩, htb, hc.1, hc.2.1, hc.2.2, h⟩
    rw [hset, prob_ofFn_congr hw (fun ds => St P (τ ++ S'.ents it ds))]
    exact hround P τ it hc.1 hc.2.1 hc.2.2
  · have hE : {b : Fin (C.wdQ S' y) → D | C.stepBad S' St s ℓ P y (List.ofFn b)} = ∅ := by
      ext b
      simp only [ChainEnc.stepBad, hy, Option.some.injEq, Prod.mk.injEq, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro d' it' τ' ⟨rfl, rfl⟩ h2 h3 h4 h5 -
      rw [htb] at h2
      cases h2
      exact hc ⟨h3, h4, h5⟩
    rw [hE, MeasureTheory.measure_empty]
    exact zero_le

/-- **The named set has probability at most the charge.** -/
theorem schedBad_prob_le (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S (br (τ.map Prod.fst))).items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin ((S (br (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St P (τ ++ (S (br (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ e τ it)
    {α : Type} (A : OC Q D α) (rd : α → List (Q × D) → Option (List (It × D))) (P : List (Q × D)) (y : Q) :
    (PMF.uniformOfFintype (Fin (C.wdT S br b₀ ℓ P y) → D)).toOuterMeasure
      {b | schedBad C S br b₀ St s ℓ A rd P y (List.ofFn b)} ≤ schedErr C e εmax A rd P y := by
  have hsubT : {b : Fin (C.wdT S br b₀ ℓ P y) → D | schedBad C S br b₀ St s ℓ A rd P y (List.ofFn b)}
      ⊆ {b | C.stepBadT S br b₀ St s ℓ P y (List.ofFn b)} := fun b hb => hb.1
  have hmax : (PMF.uniformOfFintype (Fin (C.wdT S br b₀ ℓ P y) → D)).toOuterMeasure
      {b | schedBad C S br b₀ St s ℓ A rd P y (List.ofFn b)} ≤ εmax :=
    (MeasureTheory.measure_mono hsubT).trans
      (C.stepBadT_prob_le S br b₀ St s ℓ εmax (fun P τ it h1 h2 h3 => (hround P τ it h1 h2 h3).trans (he τ it)) P y)
  have hnull : ∀ (E : Set (Fin (C.wdT S br b₀ ℓ P y) → D)), E = ∅ →
      ∀ c : ℝ≥0∞, (PMF.uniformOfFintype (Fin (C.wdT S br b₀ ℓ P y) → D)).toOuterMeasure E ≤ c := by
    rintro E rfl c
    rw [MeasureTheory.measure_empty]
    exact zero_le
  unfold schedErr
  split
  · exact hmax
  · rename_i r hr
    unfold rdErr
    split
    · exact hmax
    · rename_i ρ hρ
      split
      · rename_i hy
        refine hnull _ ?_ _
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨d', it', τ', h1, -⟩, -⟩
        rw [hy] at h1
        cases h1
      · rename_i p hy
        obtain ⟨d, it⟩ := p
        rcases htb : C.traceBack P (ℓ + 1) d with _ | τ
        · refine hnull _ ?_ _
          ext b
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨d', it', τ', h1, h2, -⟩, -⟩
          rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rw [htb] at h2
          cases h2
        · by_cases hτρ : τ = ρ
          · subst hτρ
            exact (MeasureTheory.measure_mono hsubT).trans
              (stepBadT_prob_le_at C S br b₀ St s ℓ e hround P y d it τ hy htb)
          · refine hnull _ ?_ _
            ext b
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨-, hres⟩
            exact hτρ (hres r hr ρ hρ d it τ hy htb)

end Bad

/-! ## The event inclusion, for one chain of the family -/

section Flip

variable {It Q D B : Type} [DecidableEq Q] [DecidableEq D]

/-- **The event inclusion for one chain of the family** (`FSTree.lean`'s `flip_subset`, the stability premise
step-local): a chain of branch `b` whose queries the run asks, doomed at its first `s` heads and not at its end, gives a
wide hit of `schedBad` in the run's log, or a collision, or a guess. At a verifier's position the reader's chain is the
traced chain: by `hrd` it is logged before the query and ends at the query's digest, so without a collision the
trace-back returns it. -/
theorem flip_subset_sched (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P τ ↔ St P' τ) ∧ ∀ (it : It) (ds : List D),
          (St P (τ ++ (S (br (τ.map Prod.fst))).ents it ds) ↔ St P' (τ ++ (S (br (τ.map Prod.fst))).ents it ds)))
    {α β : Type} (A : OC Q D α) (V : α → OC Q D β) (rd : α → List (Q × D) → Option (List (It × D)))
    (hrd : ∀ (H : Q → D) (o : α) (t : ℕ) (en : Q × D), ((V o).runLog H).2[t]? = some en →
      ∀ ρ, rd o (((V o).runLog H).2.take t) = some ρ → ∀ d it, C.ldec en.1 = some (d, it) →
        ρ.length ≤ ℓ ∧ C.lastD H ρ = d
          ∧ ∃ qs, C.Chain H ρ qs ∧ ∀ z ∈ qs, z ∈ (((V o).runLog H).2.take t).map Prod.fst)
    (H : Q → D) (b : B) (hds : List It)
    (hbr : ∀ its : List It, br ((hds.take s).flatMap (S b).items ++ its) = b)
    (hℓ : (hds.flatMap (S b).items).length ≤ ℓ)
    (hqV : ∀ y ∈ OC.queries H (C.chainOC (hds.flatMap (S b).items)), y ∈ OC.queries H (A.bind V))
    (hns : ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((hds.take s).flatMap (S b).items)))
    (hs : St ((A.bind V).runLog H).2 (C.chainFrom H [] (hds.flatMap (S b).items))) :
    (WideHitP (C.wdT S br b₀ ℓ) (C.nxT S br b₀ ℓ) (schedBad C S br b₀ St s ℓ A rd) H ((A.bind V).runLog H).2
      ∨ ∃ a ∈ OC.queries H (A.bind V), ∃ a' ∈ OC.queries H (A.bind V), a ≠ a' ∧ H a = H a')
      ∨ FreshHitQ C.chainTargets ((A.bind V).runLog H).2 := by
  classical
  by_cases hg : FreshHitQ C.chainTargets ((A.bind V).runLog H).2
  · exact Or.inr hg
  by_cases hc : ∃ a ∈ OC.queries H (A.bind V), ∃ a' ∈ OC.queries H (A.bind V), a ≠ a' ∧ H a = H a'
  · exact Or.inl (Or.inr hc)
  refine Or.inl (Or.inl ?_)
  have hnc : ∀ a ∈ OC.queries H (A.bind V), ∀ a' ∈ OC.queries H (A.bind V), a ≠ a' → H a ≠ H a' := by
    intro a ha a' ha' hne hH
    exact hc ⟨a, ha, a', ha', hne, hH⟩
  set SB := S b with hSB
  set L := ((A.bind V).runLog H).2 with hLdef
  have hL : ∀ e ∈ L, e.2 = H e.1 := OC.runLog_answer H (A.bind V)
  set its := hds.flatMap SB.items with hits
  -- the chain's queries are logged
  have hqL : ∀ y ∈ OC.queries H (C.chainOC its), y ∈ L.map Prod.fst := fun y hy => hqV y hy
  -- the header is followed by at least one step
  have htl : hds.drop s ≠ [] := by
    intro h0
    apply hns
    rw [List.drop_eq_nil_iff] at h0
    rw [List.take_of_length_le h0]
    exact hs
  have hlen_hd : (hds.take s).length = s := by
    rw [List.length_take]
    have : s < hds.length := by
      by_contra hle
      exact htl (List.drop_eq_nil_iff.mpr (by omega))
    omega
  have hfull : C.chainFrom H [] its
      = C.chainFrom H (C.chainFrom H [] ((hds.take s).flatMap SB.items)) ((hds.drop s).flatMap SB.items) := by
    rw [← C.chainFrom_append, ← List.flatMap_append, List.take_append_drop]
  rw [hfull] at hs
  obtain ⟨pre, it, post, hpre, hns', hs'⟩ := C.chain_flip_steps SB H (St L) (hds.drop s) _ hns hs
  set τ' := C.chainFrom H (C.chainFrom H [] ((hds.take s).flatMap SB.items)) (pre.flatMap SB.items) with hτ'
  have hτ'0 : τ' = C.chainFrom H [] ((hds.take s ++ pre).flatMap SB.items) := by
    rw [hτ', List.flatMap_append, C.chainFrom_append]
  have hits_split : its = (hds.take s ++ pre).flatMap SB.items ++ (SB.items it ++ post.flatMap SB.items) := by
    rw [hits]
    conv_lhs => rw [← List.take_append_drop s hds, hpre]
    simp [List.flatMap_append, List.append_assoc]
  have hτ'len : τ'.length = ((hds.take s ++ pre).flatMap SB.items).length := by
    rw [hτ'0, C.chainFrom_length, List.length_nil, zero_add]
  have hs_le : s ≤ τ'.length := by
    rw [hτ'len]
    refine le_trans ?_ (SB.length_le_flatMap _)
    rw [List.length_append, hlen_hd]
    omega
  have hτ'ℓ : τ'.length + SB.wd it ≤ ℓ := by
    have h1 := hℓ
    rw [hits_split, List.length_append, List.length_append, SB.items_length] at h1
    omega
  -- the chain `τ'` and its queries
  have hc' := C.chain_chainFrom H ((hds.take s ++ pre).flatMap SB.items) [] [C.start] ChainEnc.Chain.nil
  rw [← hτ'0] at hc'
  set qs' := [C.start] ++ OC.queries H (C.chainOCFrom (H C.start) [] ((hds.take s ++ pre).flatMap SB.items))
    with hqs'
  have hqsplit : OC.queries H (C.chainOC its) = C.start ::
      (OC.queries H (C.chainOCFrom (H C.start) [] ((hds.take s ++ pre).flatMap SB.items))
        ++ (OC.queries H (C.chainOCFrom (H C.start) τ' (SB.items it))
          ++ OC.queries H (C.chainOCFrom (H C.start) (C.chainFrom H τ' (SB.items it)) (post.flatMap SB.items)))) := by
    rw [ChainEnc.chainOC, OC.queries_ask, hits_split, C.chainOCFrom_queries_append,
      C.chainOCFrom_queries_append, ← hτ'0]
  have hq'L : ∀ z ∈ qs', z ∈ L.map Prod.fst := by
    intro z hz
    refine hqL z ?_
    rw [hqsplit]
    rcases List.mem_append.mp hz with hz | hz
    · rw [List.mem_singleton] at hz
      rw [hz]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
  have hstepL : ∀ z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (SB.items it)), z ∈ L.map Prod.fst := by
    intro z hz
    refine hqL z ?_
    rw [hqsplit]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hz))
  -- the step's first query and its first occurrence
  set y := C.link (C.lastD H τ') it with hy
  obtain ⟨rest, hrest⟩ := SB.items_cons it
  have hyq : y ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (SB.items it)) := by
    rw [hrest, ChainEnc.chainOCFrom, OC.queries_ask]
    exact List.mem_cons_self
  obtain ⟨t, ⟨e1, e2⟩, ht, he, hfirst⟩ := exists_first (hstepL y hyq)
  simp only at he
  subst he
  have hPL : ∀ e ∈ L.take t, e.2 = H e.1 := fun e he => hL e (List.mem_of_mem_take he)
  have hPnc : ∀ a ∈ (L.take t).map Prod.fst, ∀ a' ∈ (L.take t).map Prod.fst, a ≠ a' → H a ≠ H a' := by
    intro a ha a' ha'
    exact hnc a (mem_of_mem_take_map ha) a' (mem_of_mem_take_map ha')
  have hord : ∀ z ∈ qs', z ∈ (L.take t).map Prod.fst := C.chain_ordered H hL hg hc' hq'L it ht rfl
  -- the trace-back recovers `τ'`, so the query attacks branch `b`
  have htb := C.traceBack_chain H hPL hPnc hc' hord (ℓ - τ'.length)
  rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
  have hτ'map : τ'.map Prod.fst = (hds.take s).flatMap SB.items ++ pre.flatMap SB.items := by
    rw [hτ'0, C.chainFrom_nil_map_fst, List.flatMap_append]
  have hbrτ : br (τ'.map Prod.fst) = b := by
    rw [hτ'map]
    exact hbr _
  have hstQ : C.stQ S br b₀ ℓ (L.take t) y = SB := by
    rw [C.stQ_eq S br b₀ ℓ (L.take t) (C.ldec_link _ _) htb, hbrτ]
  have hwd : C.wdT S br b₀ ℓ (L.take t) y = SB.wd it := by
    rw [ChainEnc.wdT, hstQ]
    exact C.wdQ_link SB _ it
  have hnx : C.nxT S br b₀ ℓ (L.take t) y = C.stepNx SB it := by
    rw [ChainEnc.nxT, hstQ]
    exact C.nxQ_link SB _ it
  -- the later queries of the step were not asked before its first one
  have hpts : ∀ j, widePts y (C.nxT S br b₀ ℓ (L.take t) y)
      (wideVals H y (C.nxT S br b₀ ℓ (L.take t) y) (C.wdT S br b₀ ℓ (L.take t) y)) j ∉ (L.take t).map Prod.fst := by
    intro j
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero =>
      rw [widePts_zero]
      exact hfirst
    | succ i =>
      have hi : i + 1 < SB.wd it := hwd ▸ hj
      rw [widePts_succ]
      simp only [wideVals]
      rw [hnx]
      intro hmem
      obtain ⟨e', he'mem, he'1⟩ := List.mem_map.mp hmem
      obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.mp he'mem
      rw [List.getElem?_take] at ht'
      split_ifs at ht' with htt'
      set f := stepItem SB.cont it with hf
      have hc'' := C.chain_chainFrom H ((List.range (i + 1)).map f) τ' qs' hc'
      have hpre_items : SB.items it = (List.range (i + 1)).map f
          ++ (List.range (SB.wd it - (i + 1))).map (fun j => f (i + 1 + j)) := by
        rw [Steps.items, ← hf]
        conv_lhs => rw [show SB.wd it = (i + 1) + (SB.wd it - (i + 1)) by omega]
        rw [List.range_add, List.map_append, List.map_map]
        rfl
      have hpq : ∀ z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' ((List.range (i + 1)).map f)),
          z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (SB.items it)) := by
        intro z hz
        rw [hpre_items, C.chainOCFrom_queries_append]
        exact List.mem_append_left _ hz
      have hq''L : ∀ z ∈ qs' ++ OC.queries H (C.chainOCFrom (H C.start) τ' ((List.range (i + 1)).map f)),
          z ∈ L.map Prod.fst := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hq'L z hz
        · exact hstepL z (hpq z hz)
      have hlast : C.lastD H (C.chainFrom H τ' ((List.range (i + 1)).map f))
          = wideValsN H y (C.stepNx SB it) i := by
        rw [C.chainFrom_stepPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, Steps.ents,
          zipItems_snoc, ← List.append_assoc, ChainEnc.lastD_snoc]
      have hpt : e'.1 = C.link (C.lastD H (C.chainFrom H τ' ((List.range (i + 1)).map f))) (f (i + 1)) := by
        rw [he'1, hlast]
        rfl
      have hyq' : y ∈ qs' ++ OC.queries H (C.chainOCFrom (H C.start) τ' ((List.range (i + 1)).map f)) := by
        refine List.mem_append_right _ ?_
        rw [List.range_succ_eq_map, List.map_cons, ChainEnc.chainOCFrom, OC.queries_ask]
        exact List.mem_cons_self
      have hy' := C.chain_ordered H hL hg hc'' hq''L (f (i + 1)) ht' hpt y hyq'
      exact hfirst (mem_take_mono hy' htt'.le)
  -- the step's digests are named by the log before it
  have hbad1 : C.stepBadT S br b₀ St s ℓ (L.take t) y
      (List.ofFn (wideVals H y (C.nxT S br b₀ ℓ (L.take t) y) (C.wdT S br b₀ ℓ (L.take t) y))) := by
    have hst := hstab H (L.take t) L τ' qs' hc' hs_le hord (List.take_prefix t L) hL
    have hst1 := hst.1
    have hst2 := hst.2 it
      (List.ofFn (wideVals H y (C.nxT S br b₀ ℓ (L.take t) y) (C.wdT S br b₀ ℓ (L.take t) y)))
    rw [hbrτ] at hst2
    have hvals : List.ofFn (wideVals H y (C.nxT S br b₀ ℓ (L.take t) y) (C.wdT S br b₀ ℓ (L.take t) y))
        = (List.range (SB.wd it)).map (wideValsN H y (C.stepNx SB it)) := by
      rw [ofFn_wideVals, hwd, hnx]
    rw [C.chainFrom_step] at hs'
    show C.stepBad (C.stQ S br b₀ ℓ (L.take t) y) St s ℓ (L.take t) y _
    rw [hstQ]
    refine ⟨C.lastD H τ', it, τ', C.ldec_link _ _, htb, hs_le, ⟨hds.take s ++ pre, ?_⟩,
      fun h => hns' (hst1.mp h), hst2.mpr ?_⟩
    · rw [hτ'0, C.chainFrom_nil_map_fst]
    · rw [hvals]
      exact hs'
  -- at a verifier's position where the reader names a chain, the traced chain is it
  have hbad2 : ∀ r, A.replay (L.take t) = some r → ∀ ρ, rd r.1 ((L.take t).drop r.2) = some ρ →
      ∀ d' it' τ'', C.ldec y = some (d', it') → C.traceBack (L.take t) (ℓ + 1) d' = some τ'' → τ'' = ρ := by
    intro r hr ρ hρ d' it' τ'' hy' htb'
    rw [C.ldec_link, Option.some.injEq, Prod.mk.injEq] at hy'
    obtain ⟨rfl, rfl⟩ := hy'
    rw [htb, Option.some.injEq] at htb'
    subst htb'
    set LA := (A.runLog H).2 with hLA
    set LV := ((V (A.run H)).runLog H).2 with hLV
    have hLsplit : L = LA ++ LV := by
      rw [hLdef]
      exact OC.runLog_bind H A V
    have hrfull : A.replay L = some r := by
      have h := ZK60.OC.replay_append_of_some A (L.take t) (L.drop t) r hr
      rwa [List.take_append_drop] at h
    have hrr : r = (A.run H, LA.length) := by
      rw [hLsplit, OC.replay_runLog_append] at hrfull
      exact (Option.some.inj hrfull).symm
    subst hrr
    have hkt : LA.length ≤ t := by
      have h := ZK60.OC.replay_le_length A (L.take t) _ hr
      rw [List.length_take] at h
      exact le_trans h (min_le_left _ _)
    have hget : LV[t - LA.length]? = some (y, e2) := by
      rw [← List.getElem?_append_right hkt, ← hLsplit]
      exact ht
    have htake : L.take t = LA ++ LV.take (t - LA.length) := by
      rw [hLsplit, List.take_append, List.take_of_length_le hkt]
    have hdrop : (L.take t).drop LA.length = LV.take (t - LA.length) := by
      rw [htake, List.drop_left' rfl]
    rw [hdrop] at hρ
    obtain ⟨hρℓ, hρd, qs, hcρ, hρq⟩ :=
      hrd H (A.run H) (t - LA.length) (y, e2) hget ρ hρ _ _ (C.ldec_link _ _)
    have hρq' : ∀ z ∈ qs, z ∈ (L.take t).map Prod.fst := by
      intro z hz
      rw [htake, List.map_append]
      exact List.mem_append_right _ (hρq z hz)
    have htbρ := C.traceBack_chain H hPL hPnc hcρ hρq' (ℓ - ρ.length)
    rw [show ρ.length + 1 + (ℓ - ρ.length) = ℓ + 1 by omega, hρd, htb, Option.some.injEq] at htbρ
    exact htbρ
  exact ⟨t, (y, e2), ht, hfirst, hpts, And.intro hbad1 hbad2⟩

end Flip

/-! ## The theorem -/

section Main

variable {It Q D B : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness on the code's chains, the one theorem.** A prover making at most `q` hash queries, then a
verifier `V` making at most `v`, which hashes a family of chains `chains H o` (each `(b, hs)`: the heads `hs` from the
start query, expanded by branch `b`'s steps `S b`; the family may read the oracle, as a join's heads do). Let `St` be a
state on chains (it may read the log; stable once a chain's queries are logged, step-locally: `hstab`) such that from a
doomed path of at least `s` items, whole steps of its own branch (`br`), a uniform vector of the next step's digests
escapes with probability at most `e τ it ≤ εmax`. Let `rd` read, off the verifier's own log, the chain its next query
extends (`hrd`: logged, of length at most `ℓ`, ending at the query's digest; `none` is always allowed), and let the
verifier's charges along its log sum to at most `B` (`hB`). If each chain's branch is fixed by its first `s` heads
(`hbr`), the probability that SOME chain of the family is doomed at its first `s` heads and not doomed at its end is at
most `q·εmax + B + collBound (q + v) D + collBound (q + v + 1) D`. -/
theorem chain_sound_sched (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S (br (τ.map Prod.fst))).items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin ((S (br (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St P (τ ++ (S (br (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P τ ↔ St P' τ) ∧ ∀ (it : It) (ds : List D),
          (St P (τ ++ (S (br (τ.map Prod.fst))).ents it ds) ↔ St P' (τ ++ (S (br (τ.map Prod.fst))).ents it ds)))
    {α β : Type} (V : α → OC Q D β) (v : ℕ) (hV : ∀ o, (V o).Bounded v)
    (chains : (Q → D) → α → List (B × List It)) (ℓ : ℕ)
    (hℓ : ∀ H o, ∀ c ∈ chains H o, (c.2.flatMap (S c.1).items).length ≤ ℓ)
    (hbr : ∀ H o, ∀ c ∈ chains H o, ∀ its : List It, br ((c.2.take s).flatMap (S c.1).items ++ its) = c.1)
    (hqV : ∀ H o, ∀ c ∈ chains H o, ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S c.1).items)),
      y ∈ OC.queries H (V o))
    (rd : α → List (Q × D) → Option (List (It × D)))
    (hrd : ∀ (H : Q → D) (o : α) (t : ℕ) (en : Q × D), ((V o).runLog H).2[t]? = some en →
      ∀ ρ, rd o (((V o).runLog H).2.take t) = some ρ → ∀ d it, C.ldec en.1 = some (d, it) →
        ρ.length ≤ ℓ ∧ C.lastD H ρ = d
          ∧ ∃ qs, C.Chain H ρ qs ∧ ∀ z ∈ qs, z ∈ (((V o).runLog H).2.take t).map Prod.fst)
    (Bv : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), ∑ t ∈ range v, gpos (rdErr C e εmax rd o) ((V o).runLog H).2 t ≤ Bv)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ∃ c ∈ chains H (A.run H),
        ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((c.2.take s).flatMap (S c.1).items))
        ∧ St ((A.bind V).runLog H).2 (C.chainFrom H [] (c.2.flatMap (S c.1).items)))
      ≤ (q : ℝ≥0∞) * εmax + Bv + collBound (q + v) D + collBound (q + v + 1) D := by
  classical
  set T := q + v with hT
  have hCm : (A.bind V).Bounded T := hA.bind hV
  have hW := wideHitP_prob_le_pos (A.bind V) T hCm (C.wdT S br b₀ ℓ) (C.nxT S br b₀ ℓ)
    (fun P y b => C.widePts_injective (C.stQ S br b₀ ℓ P y) y b) (schedBad C S br b₀ St s ℓ A rd)
    (schedErr C e εmax A rd) (fun P y => schedBad_prob_le C S br b₀ St s ℓ e εmax he hround A rd P y)
    ((q : ℝ≥0∞) * εmax + Bv) (fun H => schedErr_sum_le C e εmax he A V rd q v hA hV Bv hB H)
  have hcoll := collision_prob_le (A.bind V) T hCm
  have hgs := freshHitQ_prob_le_gen (A.bind V) T hCm C.chainTargets (fun t => t + 1)
    (fun P y => C.chainTargets_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ∃ c ∈ chains H (A.run H),
        ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((c.2.take s).flatMap (S c.1).items))
        ∧ St ((A.bind V).runLog H).2 (C.chainFrom H [] (c.2.flatMap (S c.1).items))}
      ⊆ ({H | WideHitP (C.wdT S br b₀ ℓ) (C.nxT S br b₀ ℓ) (schedBad C S br b₀ St s ℓ A rd) H
            ((A.bind V).runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H (A.bind V), ∃ a' ∈ OC.queries H (A.bind V), a ≠ a' ∧ H a = H a'})
        ∪ {H | FreshHitQ C.chainTargets ((A.bind V).runLog H).2} := by
    rintro H ⟨c, hcm, hns, hs⟩
    have hq : ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S c.1).items)), y ∈ OC.queries H (A.bind V) := by
      intro y hy
      rw [OC.queries_bind]
      exact List.mem_append_right _ (hqV H _ c hcm y hy)
    exact flip_subset_sched C S br b₀ St s ℓ hstab A V rd hrd H c.1 c.2 (hbr H _ c hcm) (hℓ H _ c hcm) hq hns hs
  calc prH (fun H => ∃ c ∈ chains H (A.run H),
        ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((c.2.take s).flatMap (S c.1).items))
        ∧ St ((A.bind V).runLog H).2 (C.chainFrom H [] (c.2.flatMap (S c.1).items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHitP (C.wdT S br b₀ ℓ) (C.nxT S br b₀ ℓ) (schedBad C S br b₀ St s ℓ A rd) H
              ((A.bind V).runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H (A.bind V), ∃ a' ∈ OC.queries H (A.bind V), a ≠ a' ∧ H a = H a'})
            ∪ {H | FreshHitQ C.chainTargets ((A.bind V).runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHitP (C.wdT S br b₀ ℓ) (C.nxT S br b₀ ℓ) (schedBad C S br b₀ St s ℓ A rd) H
            ((A.bind V).runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H (A.bind V), ∃ a' ∈ OC.queries H (A.bind V), a ≠ a' ∧ H a = H a')
          + prH (fun H => FreshHitQ C.chainTargets ((A.bind V).runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end Main

/-! ## One chain: the verifier's chain read back from its log -/

section One

variable {It Q D : Type}

/-- **The one-chain reader**: the verifier's chain, read back from its log (`vChainOf`). -/
def oneRd {α : Type} (its : α → List It) : α → List (Q × D) → Option (List (It × D)) :=
  fun o P => some (ChainEnc.vChainOf (its o) P)

/-- **The one-chain reader meets `hrd`**: at entry `m + 1` of the verifier's log it names the chain of the first `m`
items, logged in the first `m + 1` entries and ending at the digest the entry's link carries. -/
theorem oneRd_ok (C : ChainEnc It Q D) {α : Type} (its : α → List It) (ℓ : ℕ) (hℓ : ∀ o, (its o).length ≤ ℓ)
    (H : Q → D) (o : α) (t : ℕ) (en : Q × D) (hen : ((C.chainOC (its o)).runLog H).2[t]? = some en)
    (ρ : List (It × D)) (hρ : oneRd its o (((C.chainOC (its o)).runLog H).2.take t) = some ρ)
    (d : D) (it : It) (hy : C.ldec en.1 = some (d, it)) :
    ρ.length ≤ ℓ ∧ C.lastD H ρ = d
      ∧ ∃ qs, C.Chain H ρ qs ∧ ∀ z ∈ qs, z ∈ (((C.chainOC (its o)).runLog H).2.take t).map Prod.fst := by
  have hlenV : ((C.chainOC (its o)).runLog H).2.length = (its o).length + 1 := C.chainOC_runLog_length H (its o)
  have htlt : t < ((C.chainOC (its o)).runLog H).2.length := (List.getElem?_eq_some_iff.mp hen).1
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := by
    rcases t with _ | m
    · exfalso
      have h0 : ((((C.chainOC (its o)).runLog H).2[0]?).map Prod.fst) = some C.start :=
        C.chainOC_runLog_zero H (its o)
      rw [hen, Option.map_some, Option.some.injEq] at h0
      rw [h0, C.ldec_start] at hy
      cases hy
    · exact ⟨m, rfl⟩
  have hm : m < (its o).length := by omega
  have hq := C.chainOC_runLog_succ H (its o) m hm
  rw [hen, Option.map_some, Option.some.injEq] at hq
  rw [hq, C.ldec_link, Option.some.injEq, Prod.mk.injEq] at hy
  have hρ' : ρ = C.chainFrom H [] ((its o).take m) := by
    simp only [oneRd, Option.some.injEq] at hρ
    rw [← hρ, C.vChainOf_take H (its o) m hm.le]
  subst hρ'
  refine ⟨?_, hy.1, [C.start] ++ OC.queries H (C.chainOCFrom (H C.start) [] ((its o).take m)),
    C.chain_chainFrom H ((its o).take m) [] [C.start] ChainEnc.Chain.nil, fun z hz => ?_⟩
  · rw [C.chainFrom_length, List.length_nil, zero_add, List.length_take, min_eq_left hm.le]
    exact hm.le.trans (hℓ o)
  · rw [C.chainOC_runLog_take_fst H (its o) m hm]
    simpa using hz

/-- **The one-chain reader's charges are the verifier's charge** `vSumFrom` along its own chain. -/
theorem oneRd_sum (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) {α : Type}
    (its : α → List It) (H : Q → D) (o : α) (v : ℕ) (hv : (its o).length + 1 ≤ v) :
    ∑ t ∈ range v, gpos (rdErr C e εmax (oneRd its) o) ((C.chainOC (its o)).runLog H).2 t
      = C.vSumFrom e H [] (its o) := by
  set LV := ((C.chainOC (its o)).runLog H).2 with hLV
  have hlen : LV.length = (its o).length + 1 := C.chainOC_runLog_length H (its o)
  have hg0 : gpos (rdErr C e εmax (oneRd its) o) LV 0 = 0 := by
    unfold gpos
    have h0 : (LV[0]?).map Prod.fst = some C.start := C.chainOC_runLog_zero H (its o)
    rcases hv0 : LV[0]? with _ | en
    · rfl
    · rw [hv0, Option.map_some, Option.some.injEq] at h0
      simp only [rdErr, oneRd, h0, C.ldec_start]
  have hgS : ∀ m, gpos (rdErr C e εmax (oneRd its) o) LV (m + 1) = C.vPos e H [] (its o) m := by
    intro m
    unfold gpos ChainEnc.vPos
    by_cases hm : m < (its o).length
    · have h1 := C.chainOC_runLog_succ H (its o) m hm
      rw [← hLV] at h1
      obtain ⟨en, hen, hen1⟩ := Option.map_eq_some_iff.mp h1
      rw [hen, List.getElem?_eq_getElem hm]
      simp only [rdErr, oneRd, hen1, C.ldec_link]
      rw [hLV, C.vChainOf_take H (its o) m hm.le]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, v = ((its o).length + 1) + k := ⟨v - ((its o).length + 1), by omega⟩
  rw [Finset.sum_range_add]
  have hzero : ∑ t ∈ range k, gpos (rdErr C e εmax (oneRd its) o) LV ((its o).length + 1 + t) = 0 := by
    refine sum_eq_zero (fun t _ => ?_)
    unfold gpos
    rw [List.getElem?_eq_none (by omega)]
  rw [hzero, add_zero, Finset.sum_range_succ', hg0, add_zero]
  rw [← C.vSumFrom_eq_sum e H [] (its o) (its o).length le_rfl]
  exact sum_congr rfl (fun m _ => hgS m)

/-- A constant charge along `its` is at most `|its|·ε`. -/
theorem vSumFrom_const_le (C : ChainEnc It Q D) (ε : ℝ≥0∞) (H : Q → D) :
    ∀ (τ : List (It × D)) (its : List It), C.vSumFrom (fun _ _ => ε) H τ its ≤ (its.length : ℝ≥0∞) * ε
  | _, [] => by simp [ChainEnc.vSumFrom]
  | τ, it :: its => by
    rw [ChainEnc.vSumFrom, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ε]
    exact add_le_add (vSumFrom_const_le C ε H _ its) le_rfl

variable [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The one-chain instance** (`FSPathWide.lean`'s `chain_sound_wide_seq_step`, from `chain_sound_sched` with one
branch, the verifier hashing the steps of the prover's heads, and the one-chain reader). -/
theorem chain_sound_one (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P τ ↔ St P' τ) ∧ ∀ (it : It) (ds : List D), (St P (τ ++ S.ents it ds) ↔ St P' (τ ++ S.ents it ds)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), C.vSumFrom e H [] ((heads o).flatMap S.items) ≤ B)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (q : ℝ≥0∞) * εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have h := chain_sound_sched C (fun _ : Unit => S) (fun _ => ()) () St s e εmax he hround hstab
    (fun o => C.chainOC ((heads o).flatMap S.items)) (ℓ + 1)
    (fun o => (C.chainOC_bounded ((heads o).flatMap S.items)).mono (by have := hℓ o; omega))
    (fun _ o => [((), heads o)]) ℓ
    (fun _ o c hc => by rw [List.mem_singleton.mp hc]; exact hℓ o)
    (fun _ _ c _ _ => Subsingleton.elim _ _)
    (fun _ o c hc y hy => by rw [List.mem_singleton.mp hc] at hy; exact hy)
    (oneRd (fun o => (heads o).flatMap S.items))
    (fun H o t en hen ρ hρ d it hy => oneRd_ok C (fun o => (heads o).flatMap S.items) ℓ hℓ H o t en hen ρ hρ d it hy)
    B (fun H o => (le_of_eq (oneRd_sum C e εmax (fun o => (heads o).flatMap S.items) H o (ℓ + 1)
      (by have := hℓ o; omega))).trans (hB H o)) q A hA
  rw [show q + (ℓ + 1) = q + ℓ + 1 by omega] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  exact ⟨((), heads (A.run H)), List.mem_singleton_self _, hH⟩

end One

/-! ## A family of chains with one error: the tree -/

section Tree

variable {It Q D B : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The tree instance** (`FSTree.lean`'s `tree_sound_wide`, from `chain_sound_sched` with one error `ε` and no
reader: every position, the prover's and the verifier's, is charged `ε`, so `B = v·ε`). -/
theorem chain_sound_tree (C : ChainEnc It Q D) (S : B → Steps It) (br : List It → B) (b₀ : B)
    (St : List (Q × D) → List (It × D) → Prop) (s : ℕ) (ε : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length →
      (∃ hs : List It, τ.map Prod.fst = hs.flatMap (S (br (τ.map Prod.fst))).items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin ((S (br (τ.map Prod.fst))).wd it) → D)).toOuterMeasure
        {b | St P (τ ++ (S (br (τ.map Prod.fst))).ents it (List.ofFn b))} ≤ ε)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q) (ext : List (It × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P (τ ++ ext) ↔ St P' (τ ++ ext)))
    {α β : Type} (V : α → OC Q D β) (v : ℕ) (hV : ∀ o, (V o).Bounded v)
    (chains : (Q → D) → α → List (B × List It)) (ℓ : ℕ)
    (hℓ : ∀ H o, ∀ c ∈ chains H o, (c.2.flatMap (S c.1).items).length ≤ ℓ)
    (hbr : ∀ H o, ∀ c ∈ chains H o, ∀ its : List It, br ((c.2.take s).flatMap (S c.1).items ++ its) = c.1)
    (hqV : ∀ H o, ∀ c ∈ chains H o, ∀ y ∈ OC.queries H (C.chainOC (c.2.flatMap (S c.1).items)),
      y ∈ OC.queries H (V o))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => ∃ c ∈ chains H (A.run H),
        ¬ St ((A.bind V).runLog H).2 (C.chainFrom H [] ((c.2.take s).flatMap (S c.1).items))
        ∧ St ((A.bind V).runLog H).2 (C.chainFrom H [] (c.2.flatMap (S c.1).items)))
      ≤ ((q + v : ℕ) : ℝ≥0∞) * ε + collBound (q + v) D + collBound (q + v + 1) D := by
  have h := chain_sound_sched C S br b₀ St s (fun _ _ => ε) ε (fun _ _ => le_rfl) hround
    (fun H P P' τ qs hc hs hq hpre hans =>
      ⟨by simpa using hstab H P P' τ qs [] hc hs hq hpre hans, fun _ _ => hstab H P P' τ qs _ hc hs hq hpre hans⟩)
    V v hV chains ℓ hℓ hbr hqV (fun _ _ => none) (fun _ _ _ _ _ ρ hρ => absurd hρ (by simp))
    ((v : ℝ≥0∞) * ε) (fun _ _ => gposSum_const_le ε _ v) q A hA
  rw [Nat.cast_add, add_mul]
  exact h

end Tree

/-! ## Non-vacuity: a chain that exists, and a false claim -/

/-- **Single-item steps**: every item is its own step. -/
def oneSteps (It : Type) : Steps It where
  wd _ := 1
  wd_pos _ := Nat.one_pos
  cont it _ := it
  distinct _ i j hi hj _ := by
    have h1 : i < 1 := hi
    have h2 : j < 1 := hj
    omega

theorem oneSteps_items {It : Type} (it : It) : (oneSteps It).items it = [it] := rfl

theorem oneSteps_ents {It D : Type} (it : It) (d : D) : (oneSteps It).ents it [d] = [(it, d)] := rfl

theorem flatMap_oneSteps {It : Type} : ∀ l : List It, l.flatMap (oneSteps It).items = l
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, oneSteps_items, flatMap_oneSteps l, List.singleton_append]

namespace FSChain

/-- **A chain that exists**: items `Bool`, digests `Fin 8`, the start query `none`, the link of `d` and `it` is
`some (d, it)`, decoded by the identity. -/
def smallChain : ChainEnc Bool (Option (Fin 8 × Bool)) (Fin 8) where
  start := none
  link d it := some (d, it)
  ldec y := y
  ldec_link _ _ := rfl
  ldec_start := rfl

/-- The state: some digest of the chain is `0` (the chain is alive); a chain with none is doomed. -/
def smallSt : List (Option (Fin 8 × Bool) × Fin 8) → List (Bool × Fin 8) → Prop := fun _ τ => ∃ e ∈ τ, e.2 = 0

/-- The step error, `1/8`. -/
noncomputable def smallErr : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞)

/-- The prover's heads: its output's first item. -/
def smallHeads : List Bool → List Bool := fun o => o.take 1

/-- The verifier: it hashes the steps of the heads. -/
def smallV : List Bool → OC (Option (Fin 8 × Bool)) (Fin 8) (List (Bool × Fin 8)) :=
  fun o => smallChain.chainOC ((smallHeads o).flatMap (oneSteps Bool).items)

/-- The verifier's chain items. -/
def smallIts : List Bool → List Bool := fun o => (smallHeads o).flatMap (oneSteps Bool).items

theorem ofFn_one (b : Fin 1 → Fin 8) : List.ofFn b = [b 0] := by simp [List.ofFn_succ]

/-- **The step bound**: from a doomed chain, one fresh digest revives it with probability `1/8` (it must be `0`). -/
theorem small_round (P : List (Option (Fin 8 × Bool) × Fin 8)) (τ : List (Bool × Fin 8)) (it : Bool)
    (hns : ¬ smallSt P τ) :
    (PMF.uniformOfFintype (Fin ((oneSteps Bool).wd it) → Fin 8)).toOuterMeasure
      {b | smallSt P (τ ++ (oneSteps Bool).ents it (List.ofFn b))} ≤ smallErr := by
  classical
  show (PMF.uniformOfFintype (Fin 1 → Fin 8)).toOuterMeasure
      {b | smallSt P (τ ++ (oneSteps Bool).ents it (List.ofFn b))} ≤ smallErr
  have hset : {b : Fin 1 → Fin 8 | smallSt P (τ ++ (oneSteps Bool).ents it (List.ofFn b))}
      ⊆ {b | b 0 = 0} := by
    intro b hb
    obtain ⟨e, he, he0⟩ := hb
    rw [ofFn_one, oneSteps_ents] at he
    rcases List.mem_append.mp he with h | h
    · exact absurd ⟨e, h, he0⟩ hns
    · rw [List.mem_singleton] at h
      rw [h] at he0
      exact he0
  refine (MeasureTheory.measure_mono hset).trans ?_
  rw [prob_uniform_eq_card (fun b : Fin 1 → Fin 8 => b 0 = 0)]
  have hc : (univ.filter (fun b : Fin 1 → Fin 8 => b 0 = 0)).card = 1 := by decide
  rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
  exact le_rfl

theorem smallIts_length (o : List Bool) : (smallIts o).length ≤ 1 := by
  show ((o.take 1).flatMap (oneSteps Bool).items).length ≤ 1
  rw [flatMap_oneSteps, List.length_take]
  omega

theorem smallV_bounded (o : List Bool) : (smallV o).Bounded 2 :=
  (smallChain.chainOC_bounded (smallIts o)).mono (by have := smallIts_length o; omega)

/-- **The verifier's charge**: one link at `1/8` (the start query is charged nothing). -/
theorem small_hB (H : Option (Fin 8 × Bool) → Fin 8) (o : List Bool) :
    ∑ t ∈ range 2, gpos (rdErr smallChain (fun _ _ => smallErr) smallErr (oneRd smallIts) o) ((smallV o).runLog H).2 t
      ≤ smallErr := by
  rw [show smallV o = smallChain.chainOC (smallIts o) from rfl,
    oneRd_sum smallChain (fun _ _ => smallErr) smallErr smallIts H o 2 (by have := smallIts_length o; omega)]
  refine (vSumFrom_const_le smallChain smallErr H [] (smallIts o)).trans ?_
  calc ((smallIts o).length : ℝ≥0∞) * smallErr ≤ ((1 : ℕ) : ℝ≥0∞) * smallErr :=
        mul_le_mul' (by exact_mod_cast smallIts_length o) le_rfl
    _ = smallErr := by rw [Nat.cast_one, one_mul]

/-- The oracle answering `0` everywhere: the chosen challenge. -/
def zeroOracle : Option (Fin 8 × Bool) → Fin 8 := fun _ => 0

/-- **Premises and honest acceptance of `chain_sound_sched`** on `smallChain`: the step bound at `1/8`, the verifier's
query budget `2` and its charge at most `1/8` under the fixture oracle (premises); and the verifier's chain of the honest
heads `[true]` alive at its end (honest acceptance). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises H := (∀ P τ it, ¬ smallSt P τ →
      (PMF.uniformOfFintype (Fin ((oneSteps Bool).wd it) → Fin 8)).toOuterMeasure
        {b | smallSt P (τ ++ (oneSteps Bool).ents it (List.ofFn b))} ≤ smallErr)
    ∧ (∀ o, (smallV o).Bounded 2)
    ∧ ∀ o, ∑ t ∈ range 2, gpos (rdErr smallChain (fun _ _ => smallErr) smallErr (oneRd smallIts) o)
        ((smallV o).runLog H).2 t ≤ smallErr
  honestAccepts H := smallSt ((smallV [true]).runLog H).2 (smallChain.chainFrom H [] (smallIts [true]))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, ⟨fun P τ it hns => small_round P τ it hns, smallV_bounded, fun o => small_hB zeroOracle o⟩,
    ⟨(true, 0), List.mem_singleton.mpr rfl, rfl⟩⟩

/-- The zero-query prover of the false claim: it outputs the heads `[true]`. -/
def zeroProver : OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) := .ret [true]

/-- The family of chains: the one chain of the prover's heads, branch `()`. -/
def smallChains : (Option (Fin 8 × Bool) → Fin 8) → List Bool → List (Unit × List Bool) :=
  fun _ o => [((), smallHeads o)]

/-- **The cheating transcript at the chosen challenge**: the heads' empty prefix is doomed (the false claim), and under
the oracle `0` the whole chain is alive. -/
theorem fixture_event : ∃ c ∈ smallChains zeroOracle (zeroProver.run zeroOracle),
    ¬ smallSt ((zeroProver.bind smallV).runLog zeroOracle).2
      (smallChain.chainFrom zeroOracle [] ((c.2.take 0).flatMap ((fun _ : Unit => oneSteps Bool) c.1).items))
    ∧ smallSt ((zeroProver.bind smallV).runLog zeroOracle).2
      (smallChain.chainFrom zeroOracle [] (c.2.flatMap ((fun _ : Unit => oneSteps Bool) c.1).items)) := by
  refine ⟨((), [true]), List.mem_singleton_self _, ?_, ⟨(true, 0), ?_, rfl⟩⟩
  · rintro ⟨e, he, -⟩
    cases he
  · exact List.mem_singleton.mpr rfl

/-- **`chain_sound_sched` applied to the false claim**: the zero-query prover, the one chain of its heads, `s = 0`,
the one-chain reader; every premise discharged. -/
theorem chainFixture :
    prH (fun H => ∃ c ∈ smallChains H (zeroProver.run H),
        ¬ smallSt ((zeroProver.bind smallV).runLog H).2
          (smallChain.chainFrom H [] ((c.2.take 0).flatMap ((fun _ : Unit => oneSteps Bool) c.1).items))
        ∧ smallSt ((zeroProver.bind smallV).runLog H).2
          (smallChain.chainFrom H [] (c.2.flatMap ((fun _ : Unit => oneSteps Bool) c.1).items)))
      ≤ ((0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 2) (Fin 8) + collBound (0 + 2 + 1) (Fin 8) :=
  chain_sound_sched smallChain (fun _ : Unit => oneSteps Bool) (fun _ => ()) () smallSt 0 (fun _ _ => smallErr)
    smallErr (fun _ _ => le_rfl) (fun P τ it _ _ hns => small_round P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) smallV 2 smallV_bounded smallChains 1
    (fun _ o c hc => by rw [List.mem_singleton.mp hc]; exact smallIts_length o)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ o c hc y hy => by rw [List.mem_singleton.mp hc] at hy; exact hy)
    (oneRd smallIts)
    (fun H o t en hen ρ hρ d it hy => oneRd_ok smallChain smallIts 1 smallIts_length H o t en hen ρ hρ d it hy)
    smallErr small_hB 0 zeroProver trivial

theorem collBound_fin8 (T : ℕ) : collBound T (Fin 8) = ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) := by
  rw [collBound, Fintype.card_fin]

/-- **The evaluated bound is below `1`**: `0 + 1/8 + 1/8 + 3/8 = 5/8`. -/
theorem fixture_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 2) (Fin 8) + collBound (0 + 2 + 1) (Fin 8) < 1 := by
  rw [Nat.cast_zero, zero_mul, zero_add, collBound_fin8, collBound_fin8, smallErr, ENNReal.div_add_div_same,
    ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact_mod_cast (by decide : 1 + (0 + 2) * (0 + 2 - 1) / 2 + (0 + 2 + 1) * (0 + 2 + 1 - 1) / 2 < 8)

end FSChain

end ZK60.Lib
