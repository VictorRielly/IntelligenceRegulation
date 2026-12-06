/-
D102 step 7, lane J7 tower soundness (FINDING T11, option T11-b): **log-reading `inW` twin of `RunFS.run_chain_sound`**,
plus the concrete `c_T` parent-root window predicate (`ctInW`) that separates all 26 blocks on the shared `c_T` root
without any protocol change and without the `26×` charge.

`RunFS.Wins` lets `inW` inspect only the chain's items (`List It`). On J's shared `c_T` root
`(some kOpen, startMsg firstOpeningProfile)`, `CtMark.mkT_none_unif` proved no item-only predicate separates the 26
blocks' `c_T` windows. Here `WinsL` allows `inW w P τ` to read the log prefix `P` before the query and the traced
digests in `τ` (never the fresh oracle answer `H y`, so the martingale step `wideHit_prob_le_pos` is untouched):

* §1 `WinsL` (`WinsL.ofWins` embeds `RunFS.Wins`), `eFL`, **`eFL_le`** (at most `εmax` under pairwise disjointness at
  every `(P, τ)`), `chgFL`, `badFL`, **`badFL_prob_le`**;
* §2 `eRL`, `eRB`, `vTotFL` (parameterized by a log-independent step upper bound `eSup` with `eFL ≤ eSup`, so on `c_T`
  the verifier's charge is `1×`, not `26×`, and shared prefixes of forked chains cost `0`), `chgFL_chain_le`,
  `chgFL_forest_le`, **`chgFL_sum_le`**;
* §3 **`run_chain_sound_L`**: off a side event `X`, `prH (¬ X ∧ ∃ w, doomed at s w ∧ alive at end) ≤ qa·εmax + B +
  collBound (qa + nV) D + collBound (qa + nV + 1) D`;
* §4 concrete T11-b instantiation on `c_T`: `parRoot` (follows `parRd`'s digest chain back in `P` to the run chain's
  root `Option ι`), **`ctInW`** (position `0` absorbs a parent digest whose `parRoot` in `P` is `cr`),
  **`ctInW_disj`** (at most one block root `cr` matches at any `(P, τ)`: pairwise disjoint across all 26 blocks on the
  shared `c_T` root), **`ctInW_cov`** (coverage off `FreshHitQ (guessTgtJ ...)` via `FirstCtOrd.chains_in_cut` and
  `ChainEncF.traceBackF_chain`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFS
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtOrd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.RunFSLog

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR trRd ctMsg ctMsg_some)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ chains_in_cut noColl_sub)
open ZK60.Lib (oneSteps oneSteps_ents flatMap_oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. Log-reading windows and per-query charge -/

/-- **Log-reading windows' data**: identical to `RunFS.Wins`, except `inW w P τ` may read the log prefix `P` before the
query and the traced chain's digests `τ` (never the fresh oracle answer). -/
structure WinsL (W ι It Q D α : Type) where
  root : W → ι
  inW : W → List (Q × D) → List (It × D) → Prop
  St : W → List (Q × D) → List (It × D) → Prop
  s : W → ℕ
  heads : W → α → List It
  e : W → List (It × D) → It → ℝ≥0∞

/-- Any item-only `RunFS.Wins` embeds as a log-independent `WinsL`. -/
def WinsL.ofWins {W ι It Q D α : Type} (Wd : Wins W ι It Q D α) : WinsL W ι It Q D α where
  root := Wd.root
  inW w _ τ := Wd.inW w (τ.map Prod.fst)
  St := Wd.St
  s := Wd.s
  heads := Wd.heads
  e := Wd.e

section Charge

variable {W ι It Q D α : Type} [Fintype W]

open Classical in
/-- **The error of a traced step `(c, τ, it)` against log prefix `P`**: summed over windows on root `c` whose
log-reading `inW w P τ` holds; at most one term under `hdisj`. -/
noncomputable def eFL (Wd : WinsL W ι It Q D α) (P : List (Q × D)) (c : ι) (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  ∑ w, if Wd.root w = c ∧ Wd.inW w P τ then Wd.e w τ it else 0

/-- **A traced step is charged at most `εmax`** when windows on the same root are pairwise disjoint at every `(P, τ)`. -/
theorem eFL_le (Wd : WinsL W ι It Q D α) (εmax : ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ εmax)
    (hdisj : ∀ w w', Wd.root w = Wd.root w' → ∀ P τ, Wd.inW w P τ → Wd.inW w' P τ → w = w')
    (P : List (Q × D)) (c : ι) (τ : List (It × D)) (it : It) : eFL Wd P c τ it ≤ εmax := by
  unfold eFL
  by_cases hex : ∃ w, Wd.root w = c ∧ Wd.inW w P τ
  · obtain ⟨w0, h0⟩ := hex
    rw [Finset.sum_eq_single w0]
    · simp only [h0, and_self, ↓reduceIte]
      exact he _ _ _
    · intro w _ hw
      have hne : ¬ (Wd.root w = c ∧ Wd.inW w P τ) := by
        rintro ⟨h1, h2⟩
        exact hw (hdisj w w0 (h1.trans h0.1.symm) P τ h2 h0.2)
      simp only [hne, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro w _
      have hne : ¬ (Wd.root w = c ∧ Wd.inW w P τ) := fun h => hex ⟨w, h⟩
      simp only [hne, ↓reduceIte]

variable [DecidableEq Q] [DecidableEq D]

open Classical in
/-- **The charge at a log position `(P, y)`**: at the first occurrence of `y` against a collision-free log `P`, the
log-reading window error `eFL Wd P r.1 r.2 p.2` of the traced chain `(r.1, r.2)`; else `0`. -/
noncomputable def chgFL (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) (P : List (Q × D)) (y : Q) :
    ℝ≥0∞ :=
  if y ∉ P.map Prod.fst ∧ NoCollL P then
    match C.ldec y with
    | none => 0
    | some p =>
      match C.traceBackF P (ℓ + 1) p.1 with
      | none => 0
      | some r => eFL Wd P r.1 r.2 p.2
  else 0

/-- **The escape set named at `(P, y)`**: at a first occurrence against a collision-free log `P`, the digest lists taking
the traced whole-steps chain out of doom in a window containing `(P, τ)`. -/
def badFL (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) (P : List (Q × D)) (y : Q)
    (ds : List D) : Prop :=
  y ∉ P.map Prod.fst ∧ NoCollL P ∧ ∃ d it c τ, C.ldec y = some (d, it) ∧ C.traceBackF P (ℓ + 1) d = some (c, τ)
    ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
    ∧ ∃ w, Wd.root w = c ∧ Wd.inW w P τ ∧ ¬ Wd.St w P τ ∧ Wd.St w P (τ ++ S.ents it ds)

theorem chgFL_eq (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q} {d : D}
    {it : It} {c : ι} {τ : List (It × D)} (hc : y ∉ P.map Prod.fst ∧ NoCollL P) (hy : C.ldec y = some (d, it))
    (htb : C.traceBackF P (ℓ + 1) d = some (c, τ)) : chgFL C Wd ℓ P y = eFL Wd P c τ it := by
  unfold chgFL
  rw [ite_eq_left hc]
  simp only [hy, htb]

theorem chgFL_of_mem (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q}
    (hm : y ∈ P.map Prod.fst) : chgFL C Wd ℓ P y = 0 := by
  unfold chgFL
  have hnc : ¬ (y ∉ P.map Prod.fst ∧ NoCollL P) := fun h => h.1 hm
  simp only [hnc, ↓reduceIte]

theorem chgFL_of_ldec_none (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q}
    (hy : C.ldec y = none) : chgFL C Wd ℓ P y = 0 := by
  unfold chgFL
  split_ifs
  · simp only [hy]
  · rfl

theorem chgFL_le (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax) (P : List (Q × D)) (y : Q) : chgFL C Wd ℓ P y ≤ εmax := by
  unfold chgFL
  split_ifs
  · split
    · exact zero_le
    · split
      · exact zero_le
      · exact hF _ _ _ _
  · exact zero_le

/-- **The escape set has probability at most the charge `chgFL`**. -/
theorem badFL_prob_le [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (ℓ : ℕ)
    (hround : ∀ w P τ it, Wd.inW w P τ → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (P : List (Q × D)) (y : Q) :
    (PMF.uniformOfFintype (Fin (C.wdF S y) → D)).toOuterMeasure {b | badFL C S Wd ℓ P y (List.ofFn b)}
      ≤ chgFL C Wd ℓ P y := by
  classical
  set μ := (PMF.uniformOfFintype (Fin (C.wdF S y) → D)).toOuterMeasure with hμ
  have hnull : ∀ E : Set (Fin (C.wdF S y) → D), (∀ b, b ∉ E) → ∀ x, μ E ≤ x := by
    intro E hE x
    rw [Set.eq_empty_iff_forall_notMem.mpr hE, MeasureTheory.measure_empty]
    exact zero_le
  by_cases hc : y ∉ P.map Prod.fst ∧ NoCollL P
  swap
  · exact hnull _ (fun b hb => hc ⟨hb.1, hb.2.1⟩) _
  rcases hy : C.ldec y with _ | ⟨d, it⟩
  · exact hnull _ (fun b hb => by
      obtain ⟨-, -, d', it', c', τ', h1, -⟩ := hb
      rw [hy] at h1
      cases h1) _
  rcases htb : C.traceBackF P (ℓ + 1) d with _ | ⟨c, τ⟩
  · exact hnull _ (fun b hb => by
      obtain ⟨-, -, d', it', c', τ', h1, h2, -⟩ := hb
      rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [htb] at h2
      cases h2) _
  rw [chgFL_eq C Wd ℓ hc hy htb]
  have hw : C.wdF S y = S.wd it := by simp [ChainEncF.wdF, hy]
  let E : W → Set (Fin (C.wdF S y) → D) := fun w =>
    {b | Wd.root w = c ∧ Wd.inW w P τ ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
      ∧ ¬ Wd.St w P τ ∧ Wd.St w P (τ ++ S.ents it (List.ofFn b))}
  have hsub : {b : Fin (C.wdF S y) → D | badFL C S Wd ℓ P y (List.ofFn b)} ⊆ ⋃ w ∈ (univ : Finset W), E w := by
    intro b hb
    obtain ⟨-, -, d', it', c', τ', h1, h2, h3, w, h4, h5, h6, h7⟩ := hb
    rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [htb, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [Set.mem_iUnion]
    exact ⟨w, mem_univ _, h4, h5, h3, h6, h7⟩
  have hE : ∀ w, μ (E w) ≤ if Wd.root w = c ∧ Wd.inW w P τ then Wd.e w τ it else 0 := by
    intro w
    by_cases hcw : Wd.root w = c ∧ Wd.inW w P τ ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
        ∧ ¬ Wd.St w P τ
    · have hcw1 : Wd.root w = c ∧ Wd.inW w P τ := ⟨hcw.1, hcw.2.1⟩
      simp only [hcw1, and_self, ↓reduceIte]
      have h1 : E w ⊆ {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))} := fun b hb => hb.2.2.2.2
      refine (MeasureTheory.measure_mono h1).trans ?_
      rw [hμ, prob_ofFn_congr hw (fun ds => Wd.St w P (τ ++ S.ents it ds))]
      exact hround w P τ it hcw.2.1 hcw.2.2.1 hcw.2.2.2
    · exact hnull _ (fun b hb => hcw ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩) _
  calc μ {b | badFL C S Wd ℓ P y (List.ofFn b)}
      ≤ μ (⋃ w ∈ (univ : Finset W), E w) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ w, μ (E w) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ eFL Wd P c τ it := sum_le_sum (fun w _ => hE w)

end Charge

/-! ## 2. The verifier's charge with a log-independent per-step upper bound `eSup` -/

section Verifier

variable {W ι It Q D α : Type} [Fintype W]

open Classical in
/-- **Verifier step bound**: `0` on repeats of earlier listed chains on the same root, else `eSup c τ it`. -/
noncomputable def eRB (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞) (prev : List (ι × List It)) (c : ι)
    (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  if ∃ q ∈ prev, q.1 = c ∧ τ.map Prod.fst ++ [it] <+: q.2.flatMap S.items then 0 else eSup c τ it

/-- **The verifier's total charge** bounded by `eSup` along its listed chains. -/
noncomputable def vTotFL (C : ChainEncF ι It Q D) (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞) (H : Q → D) :
    List (ι × List It) → List (ι × List It) → ℝ≥0∞
  | _, [] => 0
  | prev, p :: rest => (C.toEnc p.1).vSumFrom (eRB S eSup prev p.1) H [] (p.2.flatMap S.items)
      + vTotFL C S eSup H (prev ++ [p]) rest

variable [DecidableEq Q] [DecidableEq D]

/-- **One listed chain's charges** under `chgFL` are at most its `vSumFrom` with `eRB S eSup`. -/
theorem chgFL_chain_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (ℓ : ℕ) (H : Q → D) (Pre : List (Q × D)) (hPre : ∀ en ∈ Pre, en.2 = H en.1) (prev : List (ι × List It))
    (hprev : ∀ q ∈ prev, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)), z ∈ Pre.map Prod.fst)
    (c : ι) (its : List It) (hits : its.length ≤ ℓ) (N : ℕ) :
    ∑ t ∈ range N, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) (((C.toEnc c).chainOC its).runLog H).2 t
      ≤ (C.toEnc c).vSumFrom (eRB S eSup prev c) H [] its := by
  set E := C.toEnc c with hE
  set LV := (E.chainOC its).runLog H |>.2 with hLV
  set g := gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) LV with hg
  have hlen : LV.length = its.length + 1 := E.chainOC_runLog_length H its
  have hLVans : ∀ en ∈ LV, en.2 = H en.1 := OC.runLog_answer H _
  have hg0 : g 0 = 0 := by
    have h0 : (LV[0]?).map Prod.fst = some E.start := E.chainOC_runLog_zero H its
    rcases hv : LV[0]? with _ | en
    · simp [hg, gpos, hv]
    · rw [hv, Option.map_some, Option.some.injEq] at h0
      simp only [hg, gpos, hv]
      rw [h0]
      exact chgFL_of_ldec_none C Wd ℓ (C.ldec_start c)
  have hgS : ∀ m, g (m + 1) ≤ E.vPos (eRB S eSup prev c) H [] its m := by
    intro m
    by_cases hm : m < its.length
    · have h1 := E.chainOC_runLog_succ H its m hm
      rw [← hLV] at h1
      obtain ⟨en, hen, hen1⟩ := Option.map_eq_some_iff.mp h1
      set τm := E.chainFrom H [] (its.take m) with hτm
      have hgv : g (m + 1) = chgFL C Wd ℓ (Pre ++ LV.take (m + 1)) (E.link (E.lastD H τm) its[m]) := by
        simp only [hg, gpos, hen, hen1]
      have hvp : E.vPos (eRB S eSup prev c) H [] its m = eRB S eSup prev c τm its[m] := by
        unfold ChainEnc.vPos
        rw [List.getElem?_eq_getElem hm]
      rw [hgv, hvp]
      have hτmap : τm.map Prod.fst = its.take m := E.chainFrom_nil_map_fst H _
      unfold eRB
      split_ifs with hrep
      · obtain ⟨q, hq, hq1, hqp⟩ := hrep
        refine le_of_eq (chgFL_of_mem C Wd ℓ ?_)
        have htk : its.take m ++ [its[m]] = its.take (m + 1) := (List.take_succ_eq_append_getElem hm).symm
        rw [hτmap, htk] at hqp
        have hm1 : m < (its.take (m + 1)).length := by rw [List.length_take]; omega
        have h2 := E.chainOC_runLog_succ H (its.take (m + 1)) m hm1
        have htt : (its.take (m + 1)).take m = its.take m := by rw [List.take_take]; congr 1; omega
        have hgt : (its.take (m + 1))[m] = its[m] := by rw [List.getElem_take]
        rw [htt, hgt] at h2
        obtain ⟨en2, hen2, hen21⟩ := Option.map_eq_some_iff.mp h2
        have hmem : E.link (E.lastD H τm) its[m] ∈ OC.queries H (E.chainOC (its.take (m + 1))) := by
          rw [← hen21]
          exact List.mem_map_of_mem (List.mem_of_getElem? hen2)
        have hmem2 := chainOC_queries_prefix E H hqp _ hmem
        have hmem3 : E.link (E.lastD H τm) its[m] ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)) := by
          rw [hq1]
          exact hmem2
        have := hprev q hq _ hmem3
        rw [List.map_append]
        exact List.mem_append_left _ this
      · by_cases hc : E.link (E.lastD H τm) its[m] ∉ (Pre ++ LV.take (m + 1)).map Prod.fst
            ∧ NoCollL (Pre ++ LV.take (m + 1))
        · have hPL : ∀ e ∈ Pre ++ LV.take (m + 1), e.2 = H e.1 := by
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact hPre e he
            · exact hLVans e (List.mem_of_mem_take he)
          have hPnc : ∀ a ∈ (Pre ++ LV.take (m + 1)).map Prod.fst, ∀ b ∈ (Pre ++ LV.take (m + 1)).map Prod.fst,
              a ≠ b → H a ≠ H b := by
            intro a ha b hb hab
            obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
            obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
            rw [← hPL ea hea, ← hPL eb heb]
            exact hc.2 ea hea eb heb hab
          have hcm := E.chain_chainFrom H (its.take m) [] [E.start] ChainEnc.Chain.nil
          have hqm : ∀ z ∈ [E.start] ++ OC.queries H (E.chainOCFrom (H E.start) [] (its.take m)),
              z ∈ (Pre ++ LV.take (m + 1)).map Prod.fst := by
            intro z hz
            have h1 : z ∈ (LV.take (m + 1)).map Prod.fst := by
              rw [hLV, E.chainOC_runLog_take_fst H its m hm]
              simpa using hz
            rw [List.map_append]
            exact List.mem_append_right _ h1
          have hτlen : τm.length = m := by
            rw [hτm, E.chainFrom_length, List.length_nil, zero_add, List.length_take, min_eq_left hm.le]
          have htb := C.traceBackF_chain H hPL hPnc c hcm hqm (ℓ - τm.length)
          rw [show τm.length + 1 + (ℓ - τm.length) = ℓ + 1 by omega] at htb
          have hy : C.ldec (E.link (E.lastD H τm) its[m]) = some (E.lastD H τm, its[m]) := C.ldec_link _ _
          rw [chgFL_eq C Wd ℓ hc hy htb]
          exact heSup _ _ _ _
        · unfold chgFL
          simp only [hc, ↓reduceIte]
          exact zero_le
    · have hnone : LV.length ≤ m + 1 := by omega
      rw [hg, gpos_of_length_le _ _ _ hnone]
      exact zero_le
  have hfin : ∑ t ∈ range (its.length + 1), g t ≤ E.vSumFrom (eRB S eSup prev c) H [] its := by
    rw [Finset.sum_range_succ', hg0, add_zero, ← E.vSumFrom_eq_sum (eRB S eSup prev c) H [] its its.length le_rfl]
    exact sum_le_sum (fun m _ => hgS m)
  calc ∑ t ∈ range N, g t ≤ ∑ t ∈ range (its.length + 1 + N), g t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range (its.length + 1), g t + ∑ t ∈ range N, g (its.length + 1 + t) := Finset.sum_range_add _ _ _
    _ = ∑ t ∈ range (its.length + 1), g t := by
        have hz : ∑ t ∈ range N, g (its.length + 1 + t) = 0 :=
          Finset.sum_eq_zero (fun t _ => gpos_of_length_le _ LV (its.length + 1 + t) (by omega))
        rw [hz, add_zero]
    _ ≤ _ := hfin

/-- **The verifier's charges along its log** under `chgFL` are at most `vTotFL`. -/
theorem chgFL_forest_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (ℓ : ℕ) (H : Q → D) :
    ∀ (l prev : List (ι × List It)) (Pre : List (Q × D)), (∀ en ∈ Pre, en.2 = H en.1) →
      (∀ q ∈ prev, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)), z ∈ Pre.map Prod.fst) →
      (∀ p ∈ l, (p.2.flatMap S.items).length ≤ ℓ) → ∀ N : ℕ,
      ∑ t ∈ range N, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) ((forestOC C S l).runLog H).2 t
        ≤ vTotFL C S eSup H prev l
  | [], prev, Pre, _, _, _, N => by
    rw [Finset.sum_eq_zero (fun t _ => gpos_of_length_le _ _ _ (by simp [forestOC, OC.runLog]))]
    exact zero_le
  | p :: rest, prev, Pre, hPre, hprev, hℓ, N => by
    set LP := ((C.toEnc p.1).chainOC (p.2.flatMap S.items)).runLog H |>.2 with hLP
    set LR := (forestOC C S rest).runLog H |>.2 with hLR
    have hL : ((forestOC C S (p :: rest)).runLog H).2 = LP ++ LR := by
      rw [forestOC, OC.runLog_bind]
    rw [hL, vTotFL]
    calc ∑ t ∈ range N, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) (LP ++ LR) t
        ≤ ∑ t ∈ range (LP.length + N), gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) (LP ++ LR) t :=
          Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ = ∑ t ∈ range LP.length, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) (LP ++ LR) t
          + ∑ t ∈ range N, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) (LP ++ LR) (LP.length + t) :=
          Finset.sum_range_add _ _ _
      _ = ∑ t ∈ range LP.length, gpos (fun P y => chgFL C Wd ℓ (Pre ++ P) y) LP t
          + ∑ t ∈ range N, gpos (fun P y => chgFL C Wd ℓ ((Pre ++ LP) ++ P) y) LR t := by
          congr 1
          · exact sum_congr rfl (fun t ht => gpos_append_left _ _ _ t (mem_range.mp ht))
          · refine sum_congr rfl (fun t _ => ?_)
            rw [gpos_append_shift]
            simp only [List.append_assoc]
      _ ≤ _ := by
          refine add_le_add (chgFL_chain_le C S Wd eSup heSup ℓ H Pre hPre prev hprev p.1 _
              (hℓ p List.mem_cons_self) _) ?_
          refine chgFL_forest_le C S Wd eSup heSup ℓ H rest (prev ++ [p]) (Pre ++ LP) ?_ ?_
            (fun q hq => hℓ q (List.mem_cons_of_mem _ hq)) N
          · intro en hen
            rcases List.mem_append.mp hen with h | h
            · exact hPre en h
            · exact OC.runLog_answer H _ en h
          · intro q hq z hz
            rw [List.map_append]
            rcases List.mem_append.mp hq with hq | hq
            · exact List.mem_append_left _ (hprev q hq z hz)
            · rw [List.mem_singleton.mp hq] at hz
              exact List.mem_append_right _ hz

/-- **The charges along the run** under `chgFL` are at most `qa·εmax + vTotFL`. -/
theorem chgFL_sum_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (ℓ : ℕ) (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    {β : Type} (A : OC Q D β) (chs : β → List (ι × List It))
    (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ) (qa n : ℕ) (hA : A.Bounded qa) (H : Q → D) :
    ∑ t ∈ range n, gpos (chgFL C Wd ℓ) ((runF C S A chs).runLog H).2 t
      ≤ (qa : ℝ≥0∞) * εmax + vTotFL C S eSup H [] (chs (A.run H)) := by
  set LA := (A.runLog H).2 with hLA
  set LV := (forestOC C S (chs (A.run H))).runLog H |>.2 with hLV
  have hL : ((runF C S A chs).runLog H).2 = LA ++ LV := by rw [runF, OC.runLog_bind]
  have hkq : LA.length ≤ qa := OC.runLog_length_le H A qa hA
  rw [hL]
  calc ∑ t ∈ range n, gpos (chgFL C Wd ℓ) (LA ++ LV) t
      ≤ ∑ t ∈ range (LA.length + n), gpos (chgFL C Wd ℓ) (LA ++ LV) t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range LA.length, gpos (chgFL C Wd ℓ) (LA ++ LV) t
          + ∑ t ∈ range n, gpos (fun P y => chgFL C Wd ℓ (LA ++ P) y) LV t := by
        rw [Finset.sum_range_add]
        congr 1
        exact sum_congr rfl (fun t _ => gpos_append_shift _ _ _ t)
    _ ≤ (qa : ℝ≥0∞) * εmax + vTotFL C S eSup H [] (chs (A.run H)) := by
        refine add_le_add ?_ (chgFL_forest_le C S Wd eSup heSup ℓ H _ [] LA (OC.runLog_answer H A) (by simp)
          (hℓ _) n)
        calc ∑ t ∈ range LA.length, gpos (chgFL C Wd ℓ) (LA ++ LV) t
            ≤ ∑ _t ∈ range LA.length, εmax := sum_le_sum (fun t _ => by
              unfold gpos
              split
              · exact chgFL_le C Wd ℓ εmax hF _ _
              · exact zero_le)
          _ = (LA.length : ℝ≥0∞) * εmax := by rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ (qa : ℝ≥0∞) * εmax := mul_le_mul' (by exact_mod_cast hkq) le_rfl

end Verifier

/-! ## 3. The log-reading run-level chain theorem -/

section Sound

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **LOG-READING RUN-LEVEL FIAT–SHAMIR OVER A FOREST OF CHAINS WITH WINDOWS** (T11-b).
Identical bound to `RunFS.run_chain_sound`, with `inW w P τ` reading the log prefix `P` before the step and the traced
digests `τ`, and `hcov` allowed to assume `¬ X H` and `NoCollL` on the run's log. Each prover query is charged at most
`εmax` ONCE, even when multiple windows share a root (such as J's 26 blocks on `c_T`). -/
theorem run_chain_sound_L (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (εmax : ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ εmax)
    (hdisj : ∀ w w', Wd.root w = Wd.root w' → ∀ P τ, Wd.inW w P τ → Wd.inW w' P τ → w = w')
    (hround : ∀ w P τ it, Wd.inW w P τ → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w P τ → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), vTotFL C S eSup H [] (chs o) ≤ B)
    (qa : ℕ) (A : OC Q D α) (hA : A.Bounded qa)
    (X : (Q → D) → Prop)
    (hcov : ∀ w (H : Q → D) (P : List (Q × D)) (τ : List (It × D)) (qs : List Q) (pre : List It) (it : It)
        (post : List It),
      ¬ X H → NoCollL ((runF C S A chs).runLog H).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (A.run H) = pre ++ it :: post → Wd.s w ≤ pre.length →
      τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: ((runF C S A chs).runLog H).2 →
      Wd.inW w P τ) :
    prH (fun H => ¬ X H ∧ ∃ w, ¬ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items)))
      ≤ (qa : ℝ≥0∞) * εmax + B + collBound (qa + nV) D + collBound (qa + nV + 1) D := by
  classical
  set T := qa + nV with hT
  set Cm := runF C S A chs with hCmdef
  have hCm : Cm.Bounded T := hA.bind (fun o => (forestOC_bounded C S (chs o)).mono (hnV o))
  have hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax := eFL_le Wd εmax he hdisj
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdF S) (C.nxF S) (C.widePtsF_injective S)
    (badFL C S Wd ℓ) (chgFL C Wd ℓ)
    (fun P y => badFL_prob_le C S Wd ℓ hround P y) ((qa : ℝ≥0∞) * εmax + B)
    (fun H => (chgFL_sum_le C S Wd eSup heSup ℓ εmax hF A chs hℓ qa T hA H).trans (add_le_add le_rfl (hB H _)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.tgtF (fun t => t + 1) (fun P y => C.tgtF_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ¬ X H ∧ ∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
        ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2} := by
    rintro H ⟨hX, w, hns, hs⟩
    by_cases hg : FreshHitQ C.tgtF (Cm.runLog H).2
    · exact Or.inr hg
    by_cases hc : ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b
    · exact Or.inl (Or.inr hc)
    refine Or.inl (Or.inl ?_)
    have hnc : ∀ a ∈ OC.queries H Cm, ∀ b ∈ OC.queries H Cm, a ≠ b → H a ≠ H b := by
      intro a ha b hb hab hH
      exact hc ⟨a, ha, b, hb, hab, hH⟩
    set E := C.toEnc (Wd.root w) with hEdef
    have hg' : ¬ FreshHitQ E.chainTargets (Cm.runLog H).2 := by rw [hEdef, C.tgtF_eq]; exact hg
    set L := (Cm.runLog H).2 with hLdef
    have hL : ∀ e ∈ L, e.2 = H e.1 := OC.runLog_answer H Cm
    have hncL : NoCollL L := by
      intro a ha b hb hab
      rw [hL a ha, hL b hb]
      exact hnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
    set hds := Wd.heads w (A.run H) with hhds
    set its := hds.flatMap S.items with hits
    set s := Wd.s w with hsdef
    obtain ⟨hd, hdmem, hdpre⟩ := hwin w (A.run H)
    have hitspre : its <+: hd.flatMap S.items := by
      obtain ⟨r, hr⟩ := hdpre
      exact ⟨r.flatMap S.items, by rw [hits, ← List.flatMap_append, hr]⟩
    have hqV : ∀ y ∈ OC.queries H (E.chainOC its), y ∈ L.map Prod.fst := by
      intro y hy
      have h1 := chainOC_queries_prefix E H hitspre y hy
      have h2 := chainOC_queries_sub_forest C S H (chs (A.run H)) (Wd.root w, hd) hdmem y h1
      show y ∈ OC.queries H Cm
      rw [hCmdef, runF, OC.queries_bind]
      exact List.mem_append_right _ h2
    have hitsℓ : its.length ≤ ℓ := hitspre.length_le.trans (hℓ _ _ hdmem)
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
    have hfull : E.chainFrom H [] its
        = E.chainFrom H (E.chainFrom H [] ((hds.take s).flatMap S.items)) ((hds.drop s).flatMap S.items) := by
      rw [← E.chainFrom_append, ← List.flatMap_append, List.take_append_drop]
    rw [hfull] at hs
    obtain ⟨pre, it, post, hpre, hns', hs'⟩ := E.chain_flip_steps S H (Wd.St w L) (hds.drop s) _ hns hs
    set τ' := E.chainFrom H (E.chainFrom H [] ((hds.take s).flatMap S.items)) (pre.flatMap S.items) with hτ'
    have hτ'0 : τ' = E.chainFrom H [] ((hds.take s ++ pre).flatMap S.items) := by
      rw [hτ', List.flatMap_append, E.chainFrom_append]
    have hhds_split : hds = (hds.take s ++ pre) ++ it :: post := by
      conv_lhs => rw [← List.take_append_drop s hds, hpre]
      simp [List.append_assoc]
    have hits_split : its = (hds.take s ++ pre).flatMap S.items ++ (S.items it ++ post.flatMap S.items) := by
      rw [hits]
      conv_lhs => rw [← List.take_append_drop s hds, hpre]
      simp [List.flatMap_append, List.append_assoc]
    have hτ'len : τ'.length = ((hds.take s ++ pre).flatMap S.items).length := by
      rw [hτ'0, E.chainFrom_length, List.length_nil, zero_add]
    have hτ'ℓ : τ'.length + S.wd it ≤ ℓ := by
      have h1 := hitsℓ
      rw [hits_split, List.length_append, List.length_append, S.items_length] at h1
      omega
    have hc' := E.chain_chainFrom H ((hds.take s ++ pre).flatMap S.items) [] [E.start] ChainEnc.Chain.nil
    rw [← hτ'0] at hc'
    set qs' := [E.start] ++ OC.queries H (E.chainOCFrom (H E.start) [] ((hds.take s ++ pre).flatMap S.items))
      with hqs'
    have hqsplit : OC.queries H (E.chainOC its) = E.start ::
        (OC.queries H (E.chainOCFrom (H E.start) [] ((hds.take s ++ pre).flatMap S.items))
          ++ (OC.queries H (E.chainOCFrom (H E.start) τ' (S.items it))
            ++ OC.queries H (E.chainOCFrom (H E.start) (E.chainFrom H τ' (S.items it)) (post.flatMap S.items)))) := by
      rw [ChainEnc.chainOC, OC.queries_ask, hits_split, E.chainOCFrom_queries_append,
        E.chainOCFrom_queries_append, ← hτ'0]
    have hq'L : ∀ z ∈ qs', z ∈ L.map Prod.fst := by
      intro z hz
      refine hqV z ?_
      rw [hqsplit]
      rcases List.mem_append.mp hz with hz | hz
      · rw [List.mem_singleton] at hz
        rw [hz]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have hstepL : ∀ z ∈ OC.queries H (E.chainOCFrom (H E.start) τ' (S.items it)), z ∈ L.map Prod.fst := by
      intro z hz
      refine hqV z ?_
      rw [hqsplit]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hz))
    set y := E.link (E.lastD H τ') it with hy
    obtain ⟨rest, hrest⟩ := S.items_cons it
    have hyq : y ∈ OC.queries H (E.chainOCFrom (H E.start) τ' (S.items it)) := by
      rw [hrest, ChainEnc.chainOCFrom, OC.queries_ask]
      exact List.mem_cons_self
    obtain ⟨t, ⟨e1, e2⟩, ht, he1, hfirst⟩ := exists_first (hstepL y hyq)
    simp only at he1
    subst he1
    have hPL : ∀ e ∈ L.take t, e.2 = H e.1 := fun e he => hL e (List.mem_of_mem_take he)
    have hPnc : ∀ a ∈ (L.take t).map Prod.fst, ∀ b ∈ (L.take t).map Prod.fst, a ≠ b → H a ≠ H b := by
      intro a ha b hb
      exact hnc a (mem_of_mem_take_map ha) b (mem_of_mem_take_map hb)
    have hord : ∀ z ∈ qs', z ∈ (L.take t).map Prod.fst := E.chain_ordered H hL hg' hc' hq'L it ht rfl
    have hinW : Wd.inW w (L.take t) τ' :=
      hcov w H (L.take t) τ' qs' (hds.take s ++ pre) it post hX hncL hc' hhds_split
        (by rw [List.length_append, hlen_hd]; omega) hτ'0 hord (List.take_prefix t L)
    have hwd : C.wdF S y = S.wd it := C.wdF_link S _ it
    have hnx : C.nxF S y = E.stepNx S it := C.nxF_link S (Wd.root w) _ it
    have htb := C.traceBackF_chain H hPL hPnc (Wd.root w) hc' hord (ℓ - τ'.length)
    rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
    refine ⟨t, (y, e2), ht, hfirst, ?_, hfirst, ?_, ?_⟩
    · intro j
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
        have hc'' := E.chain_chainFrom H ((List.range (i + 1)).map f) τ' qs' hc'
        have hpre_items : S.items it = (List.range (i + 1)).map f
            ++ (List.range (S.wd it - (i + 1))).map (fun j => f (i + 1 + j)) := by
          rw [Steps.items, ← hf]
          conv_lhs => rw [show S.wd it = (i + 1) + (S.wd it - (i + 1)) by omega]
          rw [List.range_add, List.map_append, List.map_map]
          rfl
        have hpq : ∀ z ∈ OC.queries H (E.chainOCFrom (H E.start) τ' ((List.range (i + 1)).map f)),
            z ∈ OC.queries H (E.chainOCFrom (H E.start) τ' (S.items it)) := by
          intro z hz
          rw [hpre_items, E.chainOCFrom_queries_append]
          exact List.mem_append_left _ hz
        have hq''L : ∀ z ∈ qs' ++ OC.queries H (E.chainOCFrom (H E.start) τ' ((List.range (i + 1)).map f)),
            z ∈ L.map Prod.fst := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hq'L z hz
          · exact hstepL z (hpq z hz)
        have hlast : E.lastD H (E.chainFrom H τ' ((List.range (i + 1)).map f))
            = wideValsN H y (E.stepNx S it) i := by
          rw [E.chainFrom_stepPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, Steps.ents,
            zipItems_snoc, ← List.append_assoc, ChainEnc.lastD_snoc]
        have hpt : e'.1 = E.link (E.lastD H (E.chainFrom H τ' ((List.range (i + 1)).map f))) (f (i + 1)) := by
          rw [he'1, hlast]
          rfl
        have hyq' : y ∈ qs' ++ OC.queries H (E.chainOCFrom (H E.start) τ' ((List.range (i + 1)).map f)) := by
          refine List.mem_append_right _ ?_
          rw [List.range_succ_eq_map, List.map_cons, ChainEnc.chainOCFrom, OC.queries_ask]
          exact List.mem_cons_self
        have hy' := E.chain_ordered H hL hg' hc'' hq''L (f (i + 1)) ht' hpt y hyq'
        exact hfirst (mem_take_mono hy' htt'.le)
    · intro a ha b hb hab
      rw [hPL a ha, hPL b hb]
      exact hPnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
    · have hst := hstab w H (L.take t) L τ' qs' hc' hinW hord (List.take_prefix t L) hL
      have hvals : List.ofFn (wideVals H y (C.nxF S y) (C.wdF S y))
          = (List.range (S.wd it)).map (wideValsN H y (E.stepNx S it)) := by
        rw [ofFn_wideVals, hwd, hnx]
      rw [E.chainFrom_step] at hs'
      refine ⟨E.lastD H τ', it, Wd.root w, τ', C.ldec_link _ _, htb, ⟨hds.take s ++ pre, ?_⟩, w, rfl, hinW,
        fun h => hns' (hst.1.mp h), (hst.2 it _).mpr ?_⟩
      · rw [hτ'0, E.chainFrom_nil_map_fst]
      · rw [hvals]
        exact hs'
  calc prH (fun H => ¬ X H ∧ ∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.tgtF (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end Sound

/-! ## 4. Concrete T11-b `c_T` window predicate (`ctInW`): pairwise disjoint across all 26 blocks -/

section CtInW

variable {L : ℕ} {ι It : Type}

/-- **The run chain's root behind a parent digest**: follows `r` → plan chain (`iP`) → anchor chain (`iA`) → run chain
through `C.traceBackF` in log `P`, returning the run chain's root `Option ι`. -/
def parRoot (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (P : List (QB L × Dig)) (r : Dig) :
    Option ι :=
  (trRd C toT P f r).bind fun Lp => (absAtR Lp iP).bind fun a =>
    (trRd C toT P f a).bind fun La => (absAtR La iA).bind fun b =>
      (C.traceBackF P f b).map Prod.fst

/-- **T11-b log-reading `inW` on the shared `c_T` root for block root `cr`**: position `0` of `τ` absorbs a parent
digest `r` under `lbl` whose `parRoot` in log prefix `P` is `cr`. -/
def ctInW (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (lbl : List UInt8) (cr : ι)
    (P : List (QB L × Dig)) (τ : List (It × Dig)) : Prop :=
  ∃ m r, ctMsg lbl (τ.map (toTE toT)) = some m ∧ digOf? m = some r ∧ parRoot C toT iP iA f P r = some cr

/-- **PAIRWISE DISJOINTNESS ON THE SHARED `c_T` ROOT (T11-b)**: at every `(P, τ)`, `ctInW` holds for AT MOST ONE
block root `cr`. Eliminates the `26×` factor with zero protocol change. -/
theorem ctInW_disj (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (lbl : List UInt8)
    {cr₁ cr₂ : ι} {P : List (QB L × Dig)} {τ : List (It × Dig)}
    (h1 : ctInW C toT iP iA f lbl cr₁ P τ) (h2 : ctInW C toT iP iA f lbl cr₂ P τ) : cr₁ = cr₂ := by
  obtain ⟨m₁, r₁, hm₁, hr₁, hp₁⟩ := h1
  obtain ⟨m₂, r₂, hm₂, hr₂, hp₂⟩ := h2
  rw [hm₁] at hm₂
  cases hm₂
  rw [hr₁] at hr₂
  cases hr₂
  rw [hp₁] at hp₂
  exact Option.some.inj hp₂

/-- If a prefix `P` of `Lg` already contains an entry matching `p`, then `cutAt` (which stops before the FIRST match)
is a prefix of `P`. -/
theorem cutAt_prefix_of_mem {Q D β : Type} [DecidableEq β] (absOf : Q → Option β) (r : β)
    {P Lg : List (Q × D)} (hpre : P <+: Lg) (hex : ∃ e ∈ P, absOf e.1 = some r) :
    cutAt absOf r Lg <+: P := by
  obtain ⟨R, rfl⟩ := hpre
  have hlt : ∀ (P : List (Q × D)), (∃ e ∈ P, absOf e.1 = some r) → (P ++ R).findIdx (isAbsAt absOf r) < P.length := by
    intro P0 h0
    induction P0 with
    | nil =>
      obtain ⟨e, he, -⟩ := h0
      cases he
    | cons a t ih =>
      simp only [List.cons_append, List.findIdx_cons, List.length_cons]
      by_cases ha : isAbsAt absOf r a = true
      · simp only [ha, ↓reduceIte]
        exact Nat.zero_lt_succ _
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e, he, hea⟩ := h0
        rcases List.mem_cons.mp he with rfl | ht
        · exact absurd (by simp [isAbsAt, hea]) ha
        · exact Nat.succ_lt_succ (ih ⟨e, ht, hea⟩)
  unfold cutAt
  rw [List.take_append_of_le_length (hlt P hex).le]
  exact List.take_prefix _ P

/-- **COVERAGE FOR `ctInW` ON J'S FOREST (T11-b)**: off `guessTgtJ` and collisions on `Lg`, for any chain `τ` whose
queries `qs` lie in `P <+: Lg` and whose position `0` absorbs the plan's digest under `lbl`, `ctInW` identifies the
block's run root `cr` in `P`. -/
theorem ctInW_cov (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (iP iA f : ℕ) (lbl : List UInt8) (H : QB L → Dig) {P Lg : List (QB L × Dig)}
    (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) Lg) (hnc : NoCollL Lg)
    (hpre : P <+: Lg)
    (cT : ι) {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}
    (hτ : ((forestJ R Ks L st hinj hst).toEnc cT).Chain H τ qs) (hqs : ∀ z ∈ qs, z ∈ P.map Prod.fst)
    (m : List UInt8) (hm0 : ctMsg lbl (τ.map (toTE (toTFK R Ks L off))) = some m)
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ Lg.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ Lg.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ Lg.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f) :
    ctInW (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl cr P τ := by
  set C := forestJ R Ks L st hinj hst with hC
  set rP := (C.toEnc cp).lastD H τp with hrP
  obtain ⟨d0, hd0⟩ := ctMsg_some hm0
  have hmem0 : (TItem.absorb lbl m, d0) ∈ τ.map (toTE (toTFK R Ks L off)) := List.mem_of_getElem? hd0
  obtain ⟨y0, hy0, hy0a⟩ := lc_absorb_logged R Ks L off st hinj hst H cT lbl m rP hm hτ d0 hmem0
  obtain ⟨e0, he0P, he0fst⟩ := List.mem_map.mp (hqs y0 hy0)
  have hcutP : cutAt (absK lbl) rP Lg <+: P :=
    cutAt_prefix_of_mem (absK lbl) rP hpre ⟨e0, he0P, by rw [he0fst]; exact hy0a⟩
  obtain ⟨hqpC, hqaC, hqrC⟩ := chains_in_cut R Ks off st hinj hst H hLg hng lbl iP iA cp ca cr hp ha hr hqp hqa hqr
    hiP hiA
  have hsubC : ∀ y ∈ (cutAt (absK lbl) rP Lg).map Prod.fst, y ∈ P.map Prod.fst := by
    obtain ⟨S, hS⟩ := hcutP
    intro y hy
    rw [← hS, List.map_append]
    exact List.mem_append_left _ hy
  have hPL : ∀ e ∈ P, e.2 = H e.1 := fun e he => hLg e (hpre.subset he)
  have hPnc : ∀ a ∈ P.map Prod.fst, ∀ b ∈ P.map Prod.fst, a ≠ b → H a ≠ H b := by
    intro a ha b hb hab
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    rw [← hPL ea hea, ← hPL eb heb]
    exact noColl_sub (fun e he => hpre.subset he) hnc ea hea eb heb hab
  have htp := C.traceBackF_chain H hPL hPnc cp hp (fun y hy => hsubC y (hqpC y hy)) (f - (τp.length + 1))
  rw [show τp.length + 1 + (f - (τp.length + 1)) = f by omega] at htp
  have hta := C.traceBackF_chain H hPL hPnc ca ha (fun y hy => hsubC y (hqaC y hy)) (f - (τa.length + 1))
  rw [show τa.length + 1 + (f - (τa.length + 1)) = f by omega] at hta
  have htr := C.traceBackF_chain H hPL hPnc cr hr (fun y hy => hsubC y (hqrC y hy)) (f - (τr.length + 1))
  rw [show τr.length + 1 + (f - (τr.length + 1)) = f by omega] at htr
  refine ⟨m, rP, hm0, hm, ?_⟩
  unfold parRoot trRd
  rw [htp]
  simp only [Option.map_some, Option.bind_some, hiP]
  rw [hta]
  simp only [Option.map_some, Option.bind_some, hiA]
  rw [htr]
  rfl

end CtInW

/-! ## 5. Fixtures and non-vacuity -/

section NonVac

/-- Two windows on the SAME root (`false`) of `RunFS.tf`, separated ONLY by a log-reading predicate (`P = []` vs
`P ≠ []`), impossible for an item-only `inW`. -/
noncomputable def tflW : WinsL Bool Bool Bool (Bool ⊕ (Fin 64 × Bool)) (Fin 64) Unit where
  root _ := false
  inW b P _ := if b then P ≠ [] else P = []
  St b _ τ := if b then τ.any (fun p => p.2 = 0) else False
  s _ := 0
  heads _ _ := [true]
  e _ _ _ := (1 : ℝ≥0∞) / 64

/-- **Witness**: the two log-reading windows on the same root are pairwise disjoint at every `(P, τ)`. -/
theorem tflDisj : ∀ w w', tflW.root w = tflW.root w' → ∀ P τ, tflW.inW w P τ → tflW.inW w' P τ → w = w' := by
  intro w w' _ P τ h1 h2
  cases w <;> cases w' <;> simp [tflW] at h1 h2 ⊢
  · exact absurd h1 h2
  · exact absurd h2 h1

/-- **Witness**: a link query on the shared root is charged ONCE (`≤ 1/64`, not `2/64`). -/
theorem tflOnce (P : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) (τ : List (Bool × Fin 64)) (it : Bool) :
    eFL tflW P false τ it ≤ (1 : ℝ≥0∞) / 64 :=
  eFL_le tflW ((1 : ℝ≥0∞) / 64) (fun _ _ _ => le_rfl) tflDisj P false τ it

/-- **Failure fixture**: `ctInW` cannot hold for two distinct block roots on the same `(P, τ)`. -/
theorem tflCtDisj_fail {L : ℕ} (C : ChainEncF Bool Bool (QB L) Dig) (toT : Bool → TItem) (iP iA f : ℕ)
    (lbl : List UInt8) (P : List (QB L × Dig)) (τ : List (Bool × Dig)) :
    ¬ (ctInW C toT iP iA f lbl false P τ ∧ ctInW C toT iP iA f lbl true P τ) := by
  rintro ⟨h1, h2⟩
  exact Bool.false_ne_true (ctInW_disj C toT iP iA f lbl h1 h2)

/-- The component's non-vacuity (gate convention): two log-reading windows sharing a root are disjoint (`tflDisj`),
charged at most once (`tflOnce`), and `ctInW` cannot match two distinct roots (`tflCtDisj_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ P τ it, eFL tflW P false τ it ≤ (1 : ℝ≥0∞) / 64
  honestAccepts _ := ¬ (∃ (P : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) (τ : List (Bool × Fin 64)),
    tflW.inW false P τ ∧ tflW.inW true P τ)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), tflOnce, by rintro ⟨P, τ, h1, h2⟩; exact Bool.false_ne_true (tflDisj false true rfl P τ h1 h2)⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.RunFSLog
