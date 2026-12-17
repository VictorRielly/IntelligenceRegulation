/-
D102 step 7, J7b lane, ruling (a) on FINDING J7b-anc1 (the coordinator's ruling: a run-level theorem that charges
`εmax` only to the prover's queries, with a NO-STEP premise for the replay's queries): **`ChgJ.run_chain_sound_FR` with
the replay's free positions widened from non-links to uncharged positions** (`ChgJ.lean` untouched).

`ChgJ.chgV_le` frees a replay position whose query is a non-link (`C.ldec = none`). At the census the replay `Rb` (the
verifier's pass to the joint anchor) asks many keyed transcript steps; under the census forest every keyed step is a
link (`Ks_J` admits every key), but a step whose trace-back does not reach a window root inside a window is charged
`0` (`chgF = 0`). Here:

* **`chgV_le0`**, **`chgF_sum_le_rep0`**, **`run_chain_sound_FR0`**: `ChgJ`'s three with the first disjunct of `hpos`
  read `chgF C Wd ℓ (log before t) y = 0` (in place of `C.ldec y = none`); proofs verbatim, the one use of
  `chgF_of_ldec_none` replaced by the premise itself;
* `hpos0_of_ldec`: the old disjunct implies the new (`chgF_of_ldec_none`), so `run_chain_sound_FR0` subsumes `FR`;
* **`chgF_zero_of_trace`** (the no-step lemma's generic core): a position is uncharged when its query was already
  logged, the log has a collision, the query is not a link, its link's trace-back fails, or the traced chain is in no
  window (`eF = 0`).

No premise carries a conclusion: `hpos` is the replay's no-step property, proved per run (at S: the reduction lane's
`NoTraceC` pattern). Bound unchanged from `run_chain_sound_FR`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ChgJ`'s (`run_chain_sound_FR` at `RunFS.tf`, `V := ret`, every premise
discharged, an event member, the evaluated bound `19/64 < 1`); every `FR` instance is an `FR0` instance through
`hpos0_of_ldec`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRz

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ
open ZK60.Lib (oneSteps oneSteps_ents flatMap_oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. The replay's charge with uncharged free positions -/

section Rep

variable {W ι It Q D α : Type} [Fintype W] [DecidableEq Q] [DecidableEq D]

/-- **The components' log is charged at most `|X|·εmax` plus the replay's charge**: each replayed step charged once. -/
theorem chgV_le0 (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) (H : Q → D) (LA LV : List (Q × D)) (hLA : ∀ e ∈ LA, e.2 = H e.1)
    (hLV : ∀ e ∈ LV, e.2 = H e.1) (rep : List (ι × List It)) (hℓ : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ)
    (X : Finset ℕ)
    (hpos : ∀ t e, LV[t]? = some e → chgF C Wd ℓ (LA ++ LV.take t) e.1 = 0 ∨ t ∈ X
      ∨ RepAt C S H rep (LA ++ LV.take t) e.1) :
    ∑ t ∈ range LV.length, gpos (fun P y => chgF C Wd ℓ (LA ++ P) y) LV t
      ≤ (X.card : ℝ≥0∞) * εmax + vTotF C S Wd H [] rep := by
  classical
  set g := gpos (fun P y => chgF C Wd ℓ (LA ++ P) y) LV with hg
  rw [← Finset.sum_filter_add_sum_filter_not (range LV.length) (fun t => t ∈ X)]
  refine add_le_add ?_ ?_
  · calc ∑ t ∈ (range LV.length).filter (fun t => t ∈ X), g t
        ≤ ∑ _t ∈ (range LV.length).filter (fun t => t ∈ X), εmax := sum_le_sum (fun t _ => by
          rw [hg]
          unfold gpos
          split
          · exact chgF_le C Wd ℓ εmax hF _ _
          · exact zero_le)
      _ = (((range LV.length).filter (fun t => t ∈ X)).card : ℝ≥0∞) * εmax := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ≥0∞) * εmax :=
          mul_le_mul' (by exact_mod_cast card_le_card (fun t ht => (mem_filter.mp ht).2)) le_rfl
  · set R := (range LV.length).filter (fun t => ¬ t ∈ X) with hR
    rw [← Finset.sum_filter_ne_zero]
    set R' := R.filter (fun t => g t ≠ 0) with hR'
    -- at a charged position: its entry, its query's first occurrence, its step
    have hent : ∀ t ∈ R', ∃ e, LV[t]? = some e ∧ g t = chgF C Wd ℓ (LA ++ LV.take t) e.1 := by
      intro t ht
      have htl : t < LV.length := mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
      refine ⟨LV[t], List.getElem?_eq_getElem htl, ?_⟩
      rw [hg]
      unfold gpos
      rw [List.getElem?_eq_getElem htl]
    have key : ∀ t ∈ R', ∃ q ∈ range rep.length ×ˢ range ℓ, g t ≤ gR C S Wd H [] rep q.1 q.2
        ∧ ∃ e, LV[t]? = some e ∧ repStepQ C S H rep q = some e.1 := by
      intro t ht
      obtain ⟨e, he, hge⟩ := hent t ht
      have htX : ¬ t ∈ X := (mem_filter.mp (mem_filter.mp ht).1).2
      have hne : chgF C Wd ℓ (LA ++ LV.take t) e.1 ≠ 0 := by rw [← hge]; exact (mem_filter.mp ht).2
      have hP : ∀ e' ∈ LA ++ LV.take t, e'.2 = H e'.1 := by
        intro e' he'
        rcases List.mem_append.mp he' with h | h
        · exact hLA e' h
        · exact hLV e' (List.mem_of_mem_take h)
      rcases hpos t e he with h0 | hX | hR0
      · exact absurd h0 hne
      · exact absurd hX htX
      · obtain ⟨q, hqU, hqle, hqs⟩ := chg_rep_le C S Wd ℓ H rep hℓ _ hP e.1 hR0 hne
        exact ⟨q, hqU, hge ▸ hqle, e, he, hqs⟩
    choose! φ hφU hφle hφq using key
    have hfirst : ∀ t ∈ R', ∀ e, LV[t]? = some e → e.1 ∉ (LA ++ LV.take t).map Prod.fst := by
      intro t ht e he hm
      obtain ⟨e', he', hge⟩ := hent t ht
      rw [he] at he'
      cases he'
      exact (mem_filter.mp ht).2 (by rw [hge]; exact chgF_of_mem C Wd ℓ hm)
    have hinj : Set.InjOn φ R' := by
      intro t ht t' ht' hφ
      obtain ⟨e, he, hs⟩ := hφq t ht
      obtain ⟨e', he', hs'⟩ := hφq t' ht'
      have hy : e'.1 = e.1 := by
        have h2 : (some e'.1 : Option Q) = some e.1 := by rw [← hs', ← hs, hφ]
        exact Option.some.inj h2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · apply hfirst t' ht' e' he'
        rw [hy, List.map_append]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [List.mem_iff_getElem?]
        exact ⟨t, by rw [List.getElem?_take_of_lt hlt]; exact he⟩
      · apply hfirst t ht e he
        rw [← hy, List.map_append]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [List.mem_iff_getElem?]
        exact ⟨t', by rw [List.getElem?_take_of_lt hlt]; exact he'⟩
    calc ∑ t ∈ R', g t ≤ ∑ t ∈ R', gR C S Wd H [] rep (φ t).1 (φ t).2 := sum_le_sum (fun t ht => hφle t ht)
      _ = ∑ q ∈ R'.image φ, gR C S Wd H [] rep q.1 q.2 := (Finset.sum_image (f := fun q => gR C S Wd H [] rep q.1 q.2) hinj).symm
      _ ≤ ∑ q ∈ range rep.length ×ˢ range ℓ, gR C S Wd H [] rep q.1 q.2 :=
          sum_le_sum_of_subset (image_subset_iff.mpr hφU)
      _ = vTotF C S Wd H [] rep := by rw [vTotF_eq_sum C S Wd H ℓ [] rep hℓ, sum_product]

/-- **The run's charge with a replaying component**: the adversary's positions at `εmax`, the component's counted
positions `X` at `εmax`, every replayed or listed step once (`vTotF [] (rep ++ chs o)`). -/
theorem chgF_sum_le_rep0 (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) {β : Type} (A : OC Q D β) (V : β → OC Q D α)
    (chs : α → List (ι × List It)) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ) (qa n : ℕ)
    (hA : A.Bounded qa) (H : Q → D) (rep : List (ι × List It))
    (hℓr : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ) (X : Finset ℕ)
    (hpos : ∀ t e, ((V (A.run H)).runLog H).2[t]? = some e
      → chgF C Wd ℓ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1 = 0 ∨ t ∈ X
      ∨ RepAt C S H rep ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ q ∈ rep, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst) :
    ∑ t ∈ range n, gpos (chgF C Wd ℓ) ((runF C S (A.bind V) chs).runLog H).2 t
      ≤ (qa : ℝ≥0∞) * εmax + (X.card : ℝ≥0∞) * εmax + vTotF C S Wd H [] (rep ++ chs ((A.bind V).run H)) := by
  set LA := (A.runLog H).2 with hLA
  set LV := ((V (A.run H)).runLog H).2 with hLV
  set LF := ((forestOC C S (chs ((A.bind V).run H))).runLog H).2 with hLF
  have hL : ((runF C S (A.bind V) chs).runLog H).2 = LA ++ (LV ++ LF) := by
    rw [runF, OC.runLog_bind, OC.runLog_bind, List.append_assoc]
  have hkq : LA.length ≤ qa := OC.runLog_length_le H A qa hA
  have hAans : ∀ e ∈ LA, e.2 = H e.1 := OC.runLog_answer H A
  have hVans : ∀ e ∈ LV, e.2 = H e.1 := OC.runLog_answer H _
  rw [hL, vTotF_append, List.nil_append]
  set f := chgF C Wd ℓ with hf
  have hsplit : ∑ t ∈ range n, gpos f (LA ++ (LV ++ LF)) t
      ≤ ∑ t ∈ range LA.length, gpos f (LA ++ (LV ++ LF)) t
        + (∑ t ∈ range LV.length, gpos (fun P y => f (LA ++ P) y) LV t
          + ∑ t ∈ range n, gpos (fun P y => f ((LA ++ LV) ++ P) y) LF t) := by
    calc ∑ t ∈ range n, gpos f (LA ++ (LV ++ LF)) t
        ≤ ∑ t ∈ range (LA.length + (LV.length + n)), gpos f (LA ++ (LV ++ LF)) t :=
          Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ = ∑ t ∈ range LA.length, gpos f (LA ++ (LV ++ LF)) t
          + ∑ t ∈ range (LV.length + n), gpos (fun P y => f (LA ++ P) y) (LV ++ LF) t := by
          rw [Finset.sum_range_add]
          congr 1
          exact sum_congr rfl (fun t _ => gpos_append_shift _ _ _ t)
      _ = _ := by
          congr 1
          rw [Finset.sum_range_add]
          congr 1
          · exact sum_congr rfl (fun t ht => gpos_append_left _ _ _ t (mem_range.mp ht))
          · refine sum_congr rfl (fun t _ => ?_)
            rw [gpos_append_shift]
            simp only [List.append_assoc]
  refine hsplit.trans ?_
  have hA' : ∑ t ∈ range LA.length, gpos f (LA ++ (LV ++ LF)) t ≤ (qa : ℝ≥0∞) * εmax := by
    calc ∑ t ∈ range LA.length, gpos f (LA ++ (LV ++ LF)) t ≤ ∑ _t ∈ range LA.length, εmax :=
          sum_le_sum (fun t _ => by
            unfold gpos
            split
            · exact chgF_le C Wd ℓ εmax hF _ _
            · exact zero_le)
      _ = (LA.length : ℝ≥0∞) * εmax := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (qa : ℝ≥0∞) * εmax := mul_le_mul' (by exact_mod_cast hkq) le_rfl
  have hV' := chgV_le0 C S Wd ℓ εmax hF H LA LV hAans hVans rep hℓr X hpos
  have hF' := chgF_forest_le C S Wd ℓ H (chs ((A.bind V).run H)) rep (LA ++ LV)
    (fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact hAans e h
      · exact hVans e h) hrep (hℓ _) n
  calc _ ≤ (qa : ℝ≥0∞) * εmax + (((X.card : ℝ≥0∞) * εmax + vTotF C S Wd H [] rep)
        + vTotF C S Wd H rep (chs ((A.bind V).run H))) := add_le_add hA' (add_le_add hV' hF')
    _ = _ := by ring


/-- **The old free disjunct implies the new**: a non-link is uncharged. -/
theorem hpos0_of_ldec (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (H : Q → D)
    (rep : List (ι × List It)) (P : List (Q × D)) (X : Finset ℕ) (t : ℕ) (y : Q)
    (h : C.ldec y = none ∨ t ∈ X ∨ RepAt C S H rep P y) :
    chgF C Wd ℓ P y = 0 ∨ t ∈ X ∨ RepAt C S H rep P y := by
  rcases h with h | h
  · exact Or.inl (chgF_of_ldec_none C Wd ℓ h)
  · exact Or.inr h

/-- **The no-step lemma's generic core**: a position is uncharged when its query was already logged, the log has a
collision, the query is no link, its link's trace-back fails, or the traced chain is in no window. -/
theorem chgF_zero_of_trace (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (P : List (Q × D)) (y : Q)
    (h : y ∈ P.map Prod.fst ∨ ¬ NoCollL P ∨ C.ldec y = none
      ∨ ∃ p, C.ldec y = some p ∧ (C.traceBackF P (ℓ + 1) p.1 = none
        ∨ ∃ r, C.traceBackF P (ℓ + 1) p.1 = some r ∧ eF Wd r.1 r.2 p.2 = 0)) :
    chgF C Wd ℓ P y = 0 := by
  unfold chgF
  by_cases hc : y ∉ P.map Prod.fst ∧ NoCollL P
  · rw [if_pos hc]
    rcases h with h | h | h | ⟨p, hp, h⟩
    · exact absurd h hc.1
    · exact absurd hc.2 h
    · rw [h]
    · rw [hp]
      rcases h with h | ⟨r, hr, he⟩
      · dsimp only
        rw [h]
      · dsimp only
        rw [hr]
        exact he
  · rw [if_neg hc]

end Rep

/-! ## 2. The run-level theorem with a replaying component, uncharged free positions -/

section SoundR

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **RUN-LEVEL FIAT–SHAMIR WITH A REPLAYING COMPONENT, NO-STEP FORM** (`ChgJ.run_chain_sound_FR` with the component's
free positions those charged `0`). Same bound. -/
theorem run_chain_sound_FR0 (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap S.items))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    {β : Type} (qa bV : ℕ) (A : OC Q D β) (hA : A.Bounded qa) (V : β → OC Q D α) (hV : ∀ b, (V b).Bounded bV)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e
      → chgF C Wd ℓ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1 = 0 ∨ t ∈ X H
      ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (B : ℝ≥0∞) (hB : ∀ H : Q → D, vTotF C S Wd H [] (rep H ++ chs ((A.bind V).run H)) ≤ B) :
    prH (fun H => ∃ w, ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H []
            (((Wd.heads w ((A.bind V).run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w ((A.bind V).run H)).flatMap S.items)))
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B + collBound (qa + bV + nV) D
        + collBound (qa + bV + nV + 1) D :=
  run_chain_sound_FK C S Wd hround hstab hcov chs hwin ℓ hℓ nV hnV (qa + bV) (A.bind V) (hA.bind hV)
    ((qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B)
    (fun H => (chgF_sum_le_rep0 C S Wd ℓ εmax hF A V chs hℓ qa (qa + bV + nV) hA H (rep H) (hℓr H) (X H)
      (hpos H) (hrep H)).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul' (by exact_mod_cast hX H) le_rfl)) (hB H)))


end SoundR

/-! ## Non-vacuity -/

/-- `ChgJ`'s non-vacuity (`run_chain_sound_FR` at `RunFS.tf` with the empty replaying component). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRz
