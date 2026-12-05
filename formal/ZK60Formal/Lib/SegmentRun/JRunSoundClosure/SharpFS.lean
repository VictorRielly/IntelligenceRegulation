/-
D102 step 7, lane J7 closure, session 14 (Neon 2026-12-05T05:16:00Z, finding 1 option (a); design approved
05:38:00Z): **the sharper Fiat–Shamir lift: a prover query is charged only when it can name a nonempty set**.

`FSPathWide.chain_sound_wide_seq_step` charges EVERY prover position `εmax` (`posErr_sum_le`: `k·εmax ≤ q·εmax`). But
the set a position names (`posBad ⊆ stepBad`, `FSWide.lean`) REQUIRES the query to decode as a link `link(d, it)`, `d`
to trace back through the log before it to a chain `τ`, and `s ≤ τ.length`. A prover query whose traced-back chain is
shorter than the window start `s` (or that is no link, or does not trace back) names the EMPTY set, so it may be
charged `0`. This file proves the bound with that charge (originals untouched; no protocol parameter changes; the
prover's budget `q` of `KnowledgeSound` is unchanged and still enters the collision terms).

* `LongQ C s ℓ P y`: `y` decodes as `link(d, it)`, `d` traces back through `P` to `τ`, `s ≤ τ.length` (exactly the
  first three conjuncts of `stepBad`). `NoCollL P`: no two logged questions with different queries share an answer.
  `LongAt C s ℓ L t`: position `t` of the log `L` holds a query that is `LongQ` against the log before it, and that
  log has no collision.
* `posErrS` (`posErr` where `NoCollL P ∧ LongQ`, else `0`), `posBadS` (`posBad ∧ NoCollL P`);
  `posBadS_prob_le` (the named set has probability at most the new charge: empty in the other case);
  `posErrS_sum_le` (the charges along the run are at most `q'·εmax` plus the verifier's charge, when the run's
  `LongAt` positions lie in a set of at most `q'` positions).
* **`chain_sound_wide_seq_sharp`**: `chain_sound_wide_seq_step`'s statement with the extra `(q' : ℕ)` and `hlong` (for
  every oracle, the prover log's `LongAt` positions lie in a set of at most `q'` positions); conclusion
  `≤ q'·εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D`. The proof is `chain_sound_wide_seq_step`'s
  with `posBadS` / `posErrS`; at the escaping step's first occurrence the log before it has no collision (outside the
  collision event), which `posBadS` records. `chain_sound_wide_seq_sharpS`: the same from the strong `hstab` of
  `chain_sound_wide_seq` (the form `CountW16Chain` uses).

`hlong` is strictly weaker than `hA`-style counting: it is implied by `A.Bounded q'` (every position counted) and is
satisfied with `q' < q` whenever some prover queries cannot extend a chain to the window (fixture `jsfOneQ_hlong`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `FSChain.smallChain` (items `Bool`, digests `Fin 8`), the zero-query
prover of the false claim `[true]`: `hlong` at `q' = 0`; the event holds at the oracle `0` (`jsf_event`);
`jsfFixture` applies `chain_sound_wide_seq_sharp`; `jsf_bound_lt_one` evaluates the bound to `5/8 < 1`. Sharpness
fixtures: `jsfOneQ_hlong` (a prover asking the start query satisfies `hlong` at `q' = 0 < 1 = q`) and `jsfTwoQ_long`
(a prover asking a link from `H(start)` has a `LongAt` position at `s = 0`, so `hlong` at `q' = 0` FAILS for it:
`jsfTwoQ_not_hlong`; the premise is not vacuous).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSPathWide
import ZK60Formal.Lib.FSChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS

open ZK60.Sound
open scoped ENNReal
open Finset

/-! ## 1. The long queries and the sharper charge -/

section Charge

variable {It Q D : Type}

/-- **No collision in a log**: two logged questions with different queries have different answers. -/
def NoCollL (P : List (Q × D)) : Prop := ∀ a ∈ P, ∀ b ∈ P, a.1 ≠ b.1 → a.2 ≠ b.2

variable [DecidableEq Q] [DecidableEq D]

/-- **A long query**: `y` decodes as `link(d, it)`, `d` traces back through `P` to a chain of at least `s` items
(`stepBad`'s first three conjuncts). -/
def LongQ (C : ChainEnc It Q D) (s ℓ : ℕ) (P : List (Q × D)) (y : Q) : Prop :=
  ∃ d it τ, C.ldec y = some (d, it) ∧ C.traceBack P (ℓ + 1) d = some τ ∧ s ≤ τ.length

/-- **A long position of a log**: its query is long against the log before it, and that log has no collision. -/
def LongAt (C : ChainEnc It Q D) (s ℓ : ℕ) (L : List (Q × D)) (t : ℕ) : Prop :=
  ∃ en, L[t]? = some en ∧ NoCollL (L.take t) ∧ LongQ C s ℓ (L.take t) en.1

open Classical in
/-- **The sharper charge**: `posErr` at a position whose log has no collision and whose query is long, else `0`. -/
noncomputable def posErrS (C : ChainEnc It Q D) (S : Steps It) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (s ℓ : ℕ) {α : Type} (A : OC Q D α) (heads : α → List It) (P : List (Q × D)) (y : Q) : ℝ≥0∞ :=
  if NoCollL P ∧ LongQ C s ℓ P y then C.posErr S e εmax A heads P y else 0

/-- **The set named at a position, collision-free**: `posBad`, when the log before it has no collision. -/
def posBadS (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) {α : Type}
    (A : OC Q D α) (heads : α → List It) (P : List (Q × D)) (y : Q) (ds : List D) : Prop :=
  C.posBad S St s ℓ A heads P y ds ∧ NoCollL P

/-- The sharper charge is at most the old one. -/
theorem posErrS_le_posErr (C : ChainEnc It Q D) (S : Steps It) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (s ℓ : ℕ) {α : Type} (A : OC Q D α) (heads : α → List It) (P : List (Q × D)) (y : Q) :
    posErrS C S e εmax s ℓ A heads P y ≤ C.posErr S e εmax A heads P y := by
  unfold posErrS
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- **The named set has probability at most the sharper charge**: where the charge is `0`, the set is empty (a short
query names no chain of `s` items; a log with a collision is excluded). -/
theorem posBadS_prob_le [Fintype D] [Nonempty D] (C : ChainEnc It Q D) (S : Steps It)
    (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    {α : Type} (A : OC Q D α) (heads : α → List It) (P : List (Q × D)) (y : Q) :
    (PMF.uniformOfFintype (Fin (C.wdQ S y) → D)).toOuterMeasure
        {b | posBadS C S St s ℓ A heads P y (List.ofFn b)} ≤ posErrS C S e εmax s ℓ A heads P y := by
  classical
  unfold posErrS
  split_ifs with h
  · exact (MeasureTheory.measure_mono (fun b hb => hb.1)).trans
      (C.posBad_prob_le S St s ℓ e εmax he hround A heads P y)
  · have hE : {b : Fin (C.wdQ S y) → D | posBadS C S St s ℓ A heads P y (List.ofFn b)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun b hb => ?_
      obtain ⟨⟨⟨d, it, τ, h1, h2, h3, -⟩, -⟩, hnc⟩ := hb
      exact h ⟨hnc, d, it, τ, h1, h2, h3⟩
    rw [hE, MeasureTheory.measure_empty]

end Charge

/-! ## 2. The sum of the sharper charges -/

section Sum

variable {It Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

omit [Fintype Q] [Fintype D] [Nonempty D] in
/-- **The sharper charges along the run sum to at most `q'·εmax` plus the verifier's charge**, when the prover log's
long positions lie in a set `T` of at most `q'` positions: a prover position outside `T` is charged `0`, one inside at
most `εmax`; the verifier's positions as in `posErr_sum_le`. -/
theorem posErrS_sum_le (C : ChainEnc It Q D) (S : Steps It) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ εmax) {α : Type} (heads : α → List It) (s ℓ : ℕ)
    (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ) (q : ℕ) (A : OC Q D α)
    (H : Q → D) (q' : ℕ) (T : Finset ℕ) (hT : T.card ≤ q')
    (hTl : ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ T) :
    ∑ t ∈ range (q + ℓ + 1), gpos (posErrS C S e εmax s ℓ A heads) ((C.stepRun S heads A).runLog H).2 t
      ≤ (q' : ℝ≥0∞) * εmax + C.vSumFrom e H [] ((heads (A.run H)).flatMap S.items) := by
  set its := (heads (A.run H)).flatMap S.items with hits
  set LA := (A.runLog H).2 with hLA
  set LV := ((C.chainOC its).runLog H).2 with hLV
  set k := LA.length with hk
  set g := gpos (C.posErr S e εmax A heads) ((C.stepRun S heads A).runLog H).2 with hg
  set g' := gpos (posErrS C S e εmax s ℓ A heads) ((C.stepRun S heads A).runLog H).2 with hg'
  have hL : ((C.stepRun S heads A).runLog H).2 = LA ++ LV := by
    rw [ChainEnc.stepRun, OC.runLog_bind]
  have hlenV : LV.length = its.length + 1 := C.chainOC_runLog_length H its
  have hitsℓ : its.length ≤ ℓ := hℓ _
  -- every position is charged at most `εmax`
  have hgle : ∀ t, g t ≤ εmax := by
    intro t
    simp only [hg, gpos]
    split
    · exact C.posErr_le S e εmax he A heads _ _
    · exact zero_le
  -- the sharper charge is at most the old one
  have hg'g : ∀ t, g' t ≤ g t := by
    intro t
    simp only [hg, hg', gpos]
    split
    · exact posErrS_le_posErr C S e εmax s ℓ A heads _ _
    · exact le_rfl
  -- a prover position outside `T` is charged nothing
  have hpre : ∀ t, t < k → g' t ≤ if t ∈ T then εmax else 0 := by
    intro t ht
    split_ifs with hm
    · exact (hg'g t).trans (hgle t)
    · have hget : ((C.stepRun S heads A).runLog H).2[t]? = LA[t]? := by
        rw [hL, List.getElem?_append_left ht]
      have htake : ((C.stepRun S heads A).runLog H).2.take t = LA.take t := by
        rw [hL, List.take_append_of_le_length ht.le]
      have hen : LA[t]? = some LA[t] := List.getElem?_eq_getElem ht
      simp only [hg', gpos, hget, hen, htake]
      unfold posErrS
      split_ifs with hc
      · exact absurd (hTl t ⟨LA[t], hen, hc.1, hc.2⟩) hm
      · exact le_rfl

  -- a verifier's position
  have hgV : ∀ t, g (k + t) = match LV[t]? with
      | some en => (match C.ldec en.1 with
          | none => 0
          | some p => e (ChainEnc.vChainOf its (LV.take t)) p.2)
      | none => 0 := by
    intro t
    have hrep : A.replay (LA ++ LV.take t) = some (A.run H, k) := OC.replay_runLog_append H A _
    have htake : (LA ++ LV).take (k + t) = LA ++ LV.take t := by
      rw [List.take_append, List.take_of_length_le (by omega), show k + t - LA.length = t by omega]
    have hget : (LA ++ LV)[k + t]? = LV[t]? := by
      rw [List.getElem?_append_right (by omega), show k + t - LA.length = t by omega]
    have hdrop : (LA ++ LV.take t).drop k = LV.take t := List.drop_left' rfl
    simp only [hg, gpos, hL, hget, htake]
    rcases LV[t]? with _ | en
    · rfl
    · simp only [ChainEnc.posErr, hrep, hdrop]
      rfl
  -- the start query is charged nothing
  have hg0 : g (k + 0) = 0 := by
    rw [hgV 0]
    have h0 : (LV[0]?).map Prod.fst = some C.start := C.chainOC_runLog_zero H its
    rcases hv : LV[0]? with _ | en
    · rfl
    · rw [hv, Option.map_some, Option.some.injEq] at h0
      simp only [h0, C.ldec_start]
  -- the verifier's position `m + 1` is charged its item `m` at its own chain
  have hgS : ∀ m, g (k + (m + 1)) = C.vPos e H [] its m := by
    intro m
    rw [hgV (m + 1)]
    unfold ChainEnc.vPos
    by_cases hm : m < its.length
    · have h1 := C.chainOC_runLog_succ H its m hm
      rw [← hLV] at h1
      obtain ⟨en, hen, hen1⟩ := Option.map_eq_some_iff.mp h1
      rw [hen, List.getElem?_eq_getElem hm]
      simp only [hen1, C.ldec_link]
      rw [hLV, C.vChainOf_take H its m hm.le]
    · have hnone : LV[m + 1]? = none := List.getElem?_eq_none (by omega)
      rw [hnone, List.getElem?_eq_none (by omega)]
  have hverif : ∑ t ∈ range (q + ℓ + 1), g (k + t) = C.vSumFrom e H [] its := by
    rw [show q + ℓ + 1 = (q + ℓ) + 1 from rfl, Finset.sum_range_succ', hg0, add_zero]
    rw [← C.vSumFrom_eq_sum e H [] its (q + ℓ) (by omega)]
    exact sum_congr rfl (fun m _ => hgS m)
  calc ∑ t ∈ range (q + ℓ + 1), g' t
      ≤ ∑ t ∈ range (k + (q + ℓ + 1)), g' t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range k, g' t + ∑ t ∈ range (q + ℓ + 1), g' (k + t) := Finset.sum_range_add _ _ _
    _ ≤ (q' : ℝ≥0∞) * εmax + ∑ t ∈ range (q + ℓ + 1), g (k + t) := by
        refine add_le_add ?_ (sum_le_sum fun t _ => hg'g (k + t))
        calc ∑ t ∈ range k, g' t ≤ ∑ t ∈ range k, (if t ∈ T then εmax else 0) :=
              sum_le_sum fun t ht => hpre t (mem_range.mp ht)
          _ = ∑ t ∈ (range k).filter (· ∈ T), εmax := (Finset.sum_filter _ _).symm
          _ = (((range k).filter (· ∈ T)).card : ℝ≥0∞) * εmax := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (q' : ℝ≥0∞) * εmax :=
              mul_le_mul' (by exact_mod_cast (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans hT) le_rfl
    _ = (q' : ℝ≥0∞) * εmax + C.vSumFrom e H [] its := by rw [hverif]

/-! ## 3. The sharper chain theorem -/

/-- **Fiat–Shamir soundness on the code's chain, the sharper count** (`chain_sound_wide_seq_step` with the prover
charged only at its long positions): when, for every oracle, the prover log's long positions (`LongAt`: a link whose
traced-back chain reaches the window start `s`, against a collision-free log) lie in a set of at most `q'` positions,
the probability that the chain of the first `s` heads is doomed while the whole chain is not is at most
`q'·εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D` (the collision terms keep the total budget `q`). -/
theorem chain_sound_wide_seq_sharp (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P τ ↔ St P' τ) ∧ ∀ (it : It) (ds : List D), (St P (τ ++ S.ents it ds) ↔ St P' (τ ++ S.ents it ds)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), C.vSumFrom e H [] ((heads o).flatMap S.items) ≤ B)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ H : Q → D, ∃ Tq : Finset ℕ, Tq.card ≤ q' ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (q' : ℝ≥0∞) * εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  classical
  set T := q + ℓ + 1 with hT
  set Cm := C.stepRun S heads A with hCmdef
  have hCm : Cm.Bounded T :=
    (hA.bind (fun o => (C.chainOC_bounded ((heads o).flatMap S.items)).mono
      (show ((heads o).flatMap S.items).length + 1 ≤ ℓ + 1 by have := hℓ o; omega))).mono (by omega)
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdQ S) (C.nxQ S) (C.widePts_injective S)
    (posBadS C S St s ℓ A heads) (posErrS C S e εmax s ℓ A heads)
    (fun P y => posBadS_prob_le C S St s ℓ e εmax he hround A heads P y) ((q' : ℝ≥0∞) * εmax + B)
    (fun H => by
      obtain ⟨Tq, hTc, hTl⟩ := hlong H
      exact (posErrS_sum_le C S e εmax he heads s ℓ hℓ q A H q' Tq hTc hTl).trans
        (add_le_add le_rfl (hB H _)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.chainTargets (fun t => t + 1) (fun P y => C.chainTargets_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdQ S) (C.nxQ S) (posBadS C S St s ℓ A heads) H (Cm.runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
        ∪ {H | FreshHitQ C.chainTargets (Cm.runLog H).2} := by
    rintro H ⟨hns, hs⟩
    by_cases hg : FreshHitQ C.chainTargets (Cm.runLog H).2
    · exact Or.inr hg
    by_cases hc : ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b
    · exact Or.inl (Or.inr hc)
    refine Or.inl (Or.inl ?_)
    have hnc : ∀ a ∈ OC.queries H Cm, ∀ b ∈ OC.queries H Cm, a ≠ b → H a ≠ H b := by
      intro a ha b hb hab hH
      exact hc ⟨a, ha, b, hb, hab, hH⟩
    set L := (Cm.runLog H).2 with hLdef
    have hL : ∀ e ∈ L, e.2 = H e.1 := OC.runLog_answer H Cm
    set hds := heads (A.run H) with hhds
    set its := hds.flatMap S.items with hits
    -- the verifier's queries are logged
    have hqV : ∀ y ∈ OC.queries H (C.chainOC its), y ∈ L.map Prod.fst := by
      intro y hy
      show y ∈ OC.queries H Cm
      rw [hCmdef, ChainEnc.stepRun, OC.queries_bind]
      exact List.mem_append_right _ hy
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
        = C.chainFrom H (C.chainFrom H [] ((hds.take s).flatMap S.items)) ((hds.drop s).flatMap S.items) := by
      rw [← C.chainFrom_append, ← List.flatMap_append, List.take_append_drop]
    rw [hfull] at hs
    obtain ⟨pre, it, post, hpre, hns', hs'⟩ := C.chain_flip_steps S H (St L) (hds.drop s) _ hns hs
    set τ' := C.chainFrom H (C.chainFrom H [] ((hds.take s).flatMap S.items)) (pre.flatMap S.items) with hτ'
    have hτ'0 : τ' = C.chainFrom H [] ((hds.take s ++ pre).flatMap S.items) := by
      rw [hτ', List.flatMap_append, C.chainFrom_append]
    have hits_split : its = (hds.take s ++ pre).flatMap S.items ++ (S.items it ++ post.flatMap S.items) := by
      rw [hits]
      conv_lhs => rw [← List.take_append_drop s hds, hpre]
      simp [List.flatMap_append, List.append_assoc]
    have hτ'len : τ'.length = ((hds.take s ++ pre).flatMap S.items).length := by
      rw [hτ'0, C.chainFrom_length, List.length_nil, zero_add]
    have hs_le : s ≤ τ'.length := by
      rw [hτ'len]
      refine le_trans ?_ (S.length_le_flatMap _)
      rw [List.length_append, hlen_hd]
      omega
    have hτ'ℓ : τ'.length + S.wd it ≤ ℓ := by
      have h1 := hℓ (A.run H)
      rw [← hhds, ← hits, hits_split, List.length_append, List.length_append, S.items_length] at h1
      omega
    -- the chain `τ'` and its queries
    have hc' := C.chain_chainFrom H ((hds.take s ++ pre).flatMap S.items) [] [C.start] ChainEnc.Chain.nil
    rw [← hτ'0] at hc'
    set qs' := [C.start] ++ OC.queries H (C.chainOCFrom (H C.start) [] ((hds.take s ++ pre).flatMap S.items))
      with hqs'
    have hqsplit : OC.queries H (C.chainOC its) = C.start ::
        (OC.queries H (C.chainOCFrom (H C.start) [] ((hds.take s ++ pre).flatMap S.items))
          ++ (OC.queries H (C.chainOCFrom (H C.start) τ' (S.items it))
            ++ OC.queries H (C.chainOCFrom (H C.start) (C.chainFrom H τ' (S.items it)) (post.flatMap S.items)))) := by
      rw [ChainEnc.chainOC, OC.queries_ask, hits_split, C.chainOCFrom_queries_append,
        C.chainOCFrom_queries_append, ← hτ'0]
    have hq'L : ∀ z ∈ qs', z ∈ L.map Prod.fst := by
      intro z hz
      refine hqV z ?_
      rw [hqsplit]
      rcases List.mem_append.mp hz with hz | hz
      · rw [List.mem_singleton] at hz
        rw [hz]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have hstepL : ∀ z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (S.items it)), z ∈ L.map Prod.fst := by
      intro z hz
      refine hqV z ?_
      rw [hqsplit]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hz))
    -- the step's first query and its first occurrence
    set y := C.link (C.lastD H τ') it with hy
    obtain ⟨rest, hrest⟩ := S.items_cons it
    have hyq : y ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (S.items it)) := by
      rw [hrest, ChainEnc.chainOCFrom, OC.queries_ask]
      exact List.mem_cons_self
    obtain ⟨t, ⟨e1, e2⟩, ht, he, hfirst⟩ := exists_first (hstepL y hyq)
    simp only at he
    subst he
    have hPL : ∀ e ∈ L.take t, e.2 = H e.1 := fun e he => hL e (List.mem_of_mem_take he)
    have hPnc : ∀ a ∈ (L.take t).map Prod.fst, ∀ b ∈ (L.take t).map Prod.fst, a ≠ b → H a ≠ H b := by
      intro a ha b hb
      exact hnc a (mem_of_mem_take_map ha) b (mem_of_mem_take_map hb)
    have hord : ∀ z ∈ qs', z ∈ (L.take t).map Prod.fst := C.chain_ordered H hL hg hc' hq'L it ht rfl
    have hwd : C.wdQ S y = S.wd it := C.wdQ_link S _ it
    have hnx : C.nxQ S y = C.stepNx S it := C.nxQ_link S _ it
    have htb := C.traceBack_chain H hPL hPnc hc' hord (ℓ - τ'.length)
    rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
    refine ⟨t, (y, e2), ht, hfirst, ?_, ⟨?_, ?_⟩, ?_⟩
    · -- the later queries of the run were not asked before its first one
      intro j
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        rw [widePts_zero]
        exact hfirst
      | succ i =>
        have hi : i + 1 < S.wd it := hwd ▸ hj
        rw [widePts_succ]
        simp only [wideVals]
        rw [hnx]
        intro hmem
        obtain ⟨e', he'mem, he'1⟩ := List.mem_map.mp hmem
        obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.mp he'mem
        rw [List.getElem?_take] at ht'
        split_ifs at ht' with htt'
        set f := stepItem S.cont it with hf
        have hc'' := C.chain_chainFrom H ((List.range (i + 1)).map f) τ' qs' hc'
        have hpre_items : S.items it = (List.range (i + 1)).map f
            ++ (List.range (S.wd it - (i + 1))).map (fun j => f (i + 1 + j)) := by
          rw [Steps.items, ← hf]
          conv_lhs => rw [show S.wd it = (i + 1) + (S.wd it - (i + 1)) by omega]
          rw [List.range_add, List.map_append, List.map_map]
          rfl
        have hpq : ∀ z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' ((List.range (i + 1)).map f)),
            z ∈ OC.queries H (C.chainOCFrom (H C.start) τ' (S.items it)) := by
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
            = wideValsN H y (C.stepNx S it) i := by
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
    · -- the run's digests are named by the log before it
      have hst1 := (hstab H (L.take t) L τ' qs' hc' hs_le hord (List.take_prefix t L) hL).1
      have hvals : List.ofFn (wideVals H y (C.nxQ S y) (C.wdQ S y))
          = (List.range (S.wd it)).map (wideValsN H y (C.stepNx S it)) := by
        rw [ofFn_wideVals, hwd, hnx]
      have hst2 := (hstab H (L.take t) L τ' qs' hc' hs_le hord (List.take_prefix t L) hL).2 it
        (List.ofFn (wideVals H y (C.nxQ S y) (C.wdQ S y)))
      rw [C.chainFrom_step] at hs'
      refine ⟨C.lastD H τ', it, τ', C.ldec_link _ _, htb, hs_le, ⟨hds.take s ++ pre, ?_⟩,
        fun h => hns' (hst1.mp h), hst2.mpr ?_⟩
      · rw [hτ'0, C.chainFrom_nil_map_fst]
      · rw [hvals]
        exact hs'
    · -- at a verifier's position, the traced-back chain is the verifier's own
      intro r hr d' it' τ'' hy' htb'
      rw [C.ldec_link, Option.some.injEq, Prod.mk.injEq] at hy'
      obtain ⟨rfl, rfl⟩ := hy'
      rw [htb, Option.some.injEq] at htb'
      subst htb'
      set LA := (A.runLog H).2 with hLA
      set LV := ((C.chainOC its).runLog H).2 with hLV
      have hLsplit : L = LA ++ LV := by
        rw [hLdef, hCmdef, ChainEnc.stepRun, OC.runLog_bind]
      -- the replay ends where the prover's log does
      have hrfull : A.replay L = some r := by
        have h := OC.replay_append_of_some A (L.take t) (L.drop t) r hr
        rwa [List.take_append_drop] at h
      have hrr : r = (A.run H, LA.length) := by
        rw [hLsplit, OC.replay_runLog_append] at hrfull
        exact (Option.some.inj hrfull).symm
      subst hrr
      have hkt : LA.length ≤ t := by
        have h := ZK60.OC.replay_le_length A (L.take t) _ hr
        rw [List.length_take] at h
        exact le_trans h (min_le_left _ _)
      -- the query at `t` is the verifier's, at its own position `t - |LA|`
      have hget : LV[t - LA.length]? = some (y, e2) := by
        rw [← List.getElem?_append_right hkt, ← hLsplit]
        exact ht
      have htlt : t - LA.length < LV.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlenV : LV.length = its.length + 1 := C.chainOC_runLog_length H its
      obtain ⟨m, hm⟩ : ∃ m, t - LA.length = m + 1 := by
        rcases hj : t - LA.length with _ | m
        · exfalso
          have h0 : (LV[0]?).map Prod.fst = some C.start := C.chainOC_runLog_zero H its
          rw [← hj, hget, Option.map_some, Option.some.injEq] at h0
          exact C.link_ne_start _ _ h0
        · exact ⟨m, rfl⟩
      have hmlt : m < its.length := by omega
      -- the verifier's chain of its first `m` items
      set ρ := C.chainFrom H [] (its.take m) with hρ
      have hq := C.chainOC_runLog_succ H its m hmlt
      rw [← hLV, ← hm, hget, Option.map_some, Option.some.injEq] at hq
      have hq' : y = C.link (C.lastD H ρ) its[m] := by simpa using hq
      have hdig : C.lastD H τ' = C.lastD H ρ := by
        have h := C.ldec_link (C.lastD H τ') it
        rw [← hy, hq', C.ldec_link, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1.symm
      have hcρ := C.chain_chainFrom H (its.take m) [] [C.start] ChainEnc.Chain.nil
      have hρq : ∀ z ∈ [C.start] ++ OC.queries H (C.chainOCFrom (H C.start) [] (its.take m)),
          z ∈ (L.take t).map Prod.fst := by
        intro z hz
        have h1 : z ∈ ((LV.take (m + 1)).map Prod.fst) := by
          rw [C.chainOC_runLog_take_fst H its m hmlt]
          simpa using hz
        have htake : L.take t = LA ++ LV.take (m + 1) := by
          rw [hLsplit, List.take_append, List.take_of_length_le (by omega), ← hm]
        rw [htake, List.map_append]
        exact List.mem_append_right _ h1
      have hρlen : ρ.length = m := by
        rw [hρ, C.chainFrom_length, List.length_nil, zero_add, List.length_take, min_eq_left hmlt.le]
      have htbρ := C.traceBack_chain H hPL hPnc hcρ hρq (ℓ - ρ.length)
      have hitsℓ : its.length ≤ ℓ := hℓ (A.run H)
      rw [show ρ.length + 1 + (ℓ - ρ.length) = ℓ + 1 by omega, ← hdig, htb,
        Option.some.injEq] at htbρ
      rw [htbρ]
      have hdrop : (L.take t).drop LA.length = LV.take (m + 1) := by
        rw [hLsplit, List.take_append, List.take_of_length_le (by omega), ← hm, List.drop_left' rfl]
      rw [hdrop, hLV, C.vChainOf_take H its m hmlt.le]
    · -- no two logged questions before it share an answer
      intro a ha b hb hab
      rw [hPL a ha, hPL b hb]
      exact hPnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
  calc prH (fun H => ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdQ S) (C.nxQ S) (posBadS C S St s ℓ A heads) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.chainTargets (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdQ S) (C.nxQ S) (posBadS C S St s ℓ A heads) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.chainTargets (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs


omit [Fintype Q] [Fintype D] [Nonempty D] in
/-- **`hlong` is implied by the budget**: a `q'`-query prover's long positions lie in `range q'`. -/
theorem hlong_of_bounded (C : ChainEnc It Q D) (s ℓ : ℕ) {α : Type} (A : OC Q D α) (q' : ℕ) (hA : A.Bounded q')
    (H : Q → D) : ∃ Tq : Finset ℕ, Tq.card ≤ q' ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq := by
  refine ⟨range q', by rw [card_range], fun t ⟨en, hen, _⟩ => mem_range.mpr ?_⟩
  exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hen).1 (OC.runLog_length_le H A q' hA)

/-- **The sharper count from the strong stability premise** (`chain_sound_wide_seq`'s form, which
`CountW16Chain.fs_code_chain_ever_log_pos` uses). -/
theorem chain_sound_wide_seq_sharpS (C : ChainEnc It Q D) (S : Steps It)
    (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (e : List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (he : ∀ τ it, e τ it ≤ εmax)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
        ≤ e τ it)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q) (ext : List (It × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (St P (τ ++ ext) ↔ St P' (τ ++ ext)))
    {α : Type} (heads : α → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), C.vSumFrom e H [] ((heads o).flatMap S.items) ≤ B)
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ H : Q → D, ∃ Tq : Finset ℕ, Tq.card ≤ q' ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq) :
    prH (fun H => ¬ St ((C.stepRun S heads A).runLog H).2
          (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads A).runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (q' : ℝ≥0∞) * εmax + B + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D :=
  chain_sound_wide_seq_sharp C S St s e εmax he hround
    (fun H P P' τ qs hc hs hq hpre hans =>
      ⟨by simpa using hstab H P P' τ qs [] hc hs hq hpre hans, fun _ _ => hstab H P P' τ qs _ hc hs hq hpre hans⟩)
    heads ℓ hℓ B hB q A hA q' hlong

end Sum

/-! ## 4. Non-vacuity and sharpness fixtures -/

section Fix

open ZK60.Lib.FSChain

/-- The verifier's charge on `smallChain`: at most one link at `1/8`. -/
theorem jsf_hB (H : Option (Fin 8 × Bool) → Fin 8) (o : List Bool) :
    smallChain.vSumFrom (fun _ _ => smallErr) H [] ((smallHeads o).flatMap (oneSteps Bool).items) ≤ smallErr := by
  refine (vSumFrom_const_le smallChain smallErr H [] _).trans ?_
  calc (((smallHeads o).flatMap (oneSteps Bool).items).length : ℝ≥0∞) * smallErr
      ≤ ((1 : ℕ) : ℝ≥0∞) * smallErr := mul_le_mul' (by exact_mod_cast smallIts_length o) le_rfl
    _ = smallErr := by rw [Nat.cast_one, one_mul]

/-- The zero-query prover has no long position: `hlong` at `q' = 0`. -/
theorem jsf_hlong (H : Option (Fin 8 × Bool) → Fin 8) :
    ∃ T : Finset ℕ, T.card ≤ 0 ∧ ∀ t, LongAt smallChain 0 1 (zeroProver.runLog H).2 t → t ∈ T := by
  refine ⟨∅, le_rfl, fun t ⟨en, hen, _⟩ => ?_⟩
  have hlog : (zeroProver.runLog H).2 = [] := rfl
  rw [hlog] at hen
  simp at hen

/-- **`chain_sound_wide_seq_sharp` on the false claim**: the zero-query prover outputs `[true]`, `s = 0`, `ℓ = 1`,
`q = q' = 0`; every premise discharged. -/
theorem jsfFixture :
    prH (fun H => ¬ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog H).2
          (smallChain.chainFrom H [] (((smallHeads (zeroProver.run H)).take 0).flatMap (oneSteps Bool).items))
        ∧ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog H).2
          (smallChain.chainFrom H [] ((smallHeads (zeroProver.run H)).flatMap (oneSteps Bool).items)))
      ≤ ((0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 1 + 1) (Fin 8)
        + collBound (0 + 1 + 1 + 1) (Fin 8) :=
  chain_sound_wide_seq_sharp smallChain (oneSteps Bool) smallSt 0 (fun _ _ => smallErr) smallErr
    (fun _ _ => le_rfl) (fun P τ it _ _ hns => small_round P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) smallHeads 1 smallIts_length smallErr jsf_hB
    0 zeroProver trivial 0 jsf_hlong

/-- **The event has a member**: at the oracle `0` the empty prefix is doomed and the chain of `[true]` is alive. -/
theorem jsf_event :
    ¬ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog zeroOracle).2
          (smallChain.chainFrom zeroOracle []
            (((smallHeads (zeroProver.run zeroOracle)).take 0).flatMap (oneSteps Bool).items))
      ∧ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog zeroOracle).2
          (smallChain.chainFrom zeroOracle [] ((smallHeads (zeroProver.run zeroOracle)).flatMap (oneSteps Bool).items)) := by
  refine ⟨?_, ⟨(true, 0), ?_, rfl⟩⟩
  · rintro ⟨e, he, -⟩
    cases he
  · exact List.mem_singleton.mpr rfl

/-- **The evaluated bound is below `1`**: `0 + 1/8 + 1/8 + 3/8 = 5/8`. -/
theorem jsf_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 1 + 1) (Fin 8) + collBound (0 + 1 + 1 + 1) (Fin 8)
      < 1 := by
  have h1 : collBound (0 + 1 + 1) (Fin 8) = ((1 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) := by rw [collBound_fin8]
  have h2 : collBound (0 + 1 + 1 + 1) (Fin 8) = ((3 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) := by rw [collBound_fin8]
  rw [h1, h2, Nat.cast_zero, zero_mul, zero_add, smallErr, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
    ← Nat.cast_add, ← Nat.cast_add]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact_mod_cast (by norm_num : 1 + 1 + 3 < 8)

/-- A prover asking only the start query, then claiming `[true]` (one query). -/
def jsfOneQ : OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) := .ask none fun _ => .ret [true]

theorem jsfOneQ_bounded : jsfOneQ.Bounded 1 := fun _ => trivial

theorem jsfOneQ_not_bounded0 : ¬ jsfOneQ.Bounded 0 := fun h => h

/-- **Sharpness**: the one-query prover's only query is no link, so `hlong` holds at `q' = 0 < 1 = q`. -/
theorem jsfOneQ_hlong (H : Option (Fin 8 × Bool) → Fin 8) :
    ∃ T : Finset ℕ, T.card ≤ 0 ∧ ∀ t, LongAt smallChain 0 1 (jsfOneQ.runLog H).2 t → t ∈ T := by
  refine ⟨∅, le_rfl, fun t ⟨en, hen, _, d, it, τ, h1, _⟩ => ?_⟩
  have hlog : (jsfOneQ.runLog H).2 = [(none, H none)] := rfl
  rw [hlog] at hen
  rcases t with _ | t
  · rw [List.getElem?_cons_zero, Option.some.injEq] at hen
    subst hen
    simp [smallChain] at h1
  · simp at hen

/-- A prover asking the start query, then the link `(H(start), true)`. -/
def jsfTwoQ : OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) :=
  .ask none fun d => .ask (some (d, true)) fun _ => .ret [true]

/-- **`hlong` is not vacuous**: the two-query prover's second position is long at `s = 0` (its link from `H(start)`
traces back to the empty chain). -/
theorem jsfTwoQ_long (H : Option (Fin 8 × Bool) → Fin 8) : LongAt smallChain 0 1 (jsfTwoQ.runLog H).2 1 := by
  have hlog : (jsfTwoQ.runLog H).2 = [(none, H none), (some (H none, true), H (some (H none, true)))] := rfl
  rw [hlog]
  refine ⟨(some (H none, true), H (some (H none, true))), rfl, ?_, H none, true, [], rfl, ?_, le_rfl⟩
  · intro a ha b hb hab
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at ha hb
    subst ha
    subst hb
    exact absurd rfl hab
  · simp [ChainEnc.traceBack, findPre, smallChain]

/-- **Failure fixture for `hlong`**: at `q' = 0` it fails for the two-query prover. -/
theorem jsfTwoQ_not_hlong :
    ¬ ∀ H : Option (Fin 8 × Bool) → Fin 8,
      ∃ T : Finset ℕ, T.card ≤ 0 ∧ ∀ t, LongAt smallChain 0 1 (jsfTwoQ.runLog H).2 t → t ∈ T := by
  intro h
  obtain ⟨T, hc, hT⟩ := h zeroOracle
  have h1 := hT 1 (jsfTwoQ_long zeroOracle)
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at h1
  simp at h1

/-- The component's non-vacuity (gate convention): at the oracle `0`, `hlong` holds at `q' = 0` for the zero-query
prover and is not vacuous (the two-query prover's position `1` is long); the event of `jsfFixture` holds and its
evaluated bound is `5/8 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises H := (∃ T : Finset ℕ, T.card ≤ 0 ∧ ∀ t, LongAt smallChain 0 1 (zeroProver.runLog H).2 t → t ∈ T)
    ∧ LongAt smallChain 0 1 (jsfTwoQ.runLog H).2 1
  honestAccepts H := (¬ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog H).2
          (smallChain.chainFrom H [] (((smallHeads (zeroProver.run H)).take 0).flatMap (oneSteps Bool).items))
        ∧ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads zeroProver).runLog H).2
          (smallChain.chainFrom H [] ((smallHeads (zeroProver.run H)).flatMap (oneSteps Bool).items)))
    ∧ ((0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 1 + 1) (Fin 8) + collBound (0 + 1 + 1 + 1) (Fin 8) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, ⟨jsf_hlong zeroOracle, jsfTwoQ_long zeroOracle⟩, jsf_event, jsf_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS
