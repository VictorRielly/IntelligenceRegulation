/-
D102 step 7, lane J7 closure, session 17 (ruling (B), Neon 2026-12-05T06:01:00Z; the forest-of-chains refinement
06:21:00Z; this design approved 06:45:00Z): **run-level Fiat–Shamir over a FOREST of hash chains, with windows.**

J's run hashes several transcripts (several domains, and forks such as the bind after `M`). All of them use the SAME
link format (`link(state digest, item)`); only the start message differs per domain, and a fork shares its parent's
prefix. So the run is ONE link encoding with SEVERAL start queries (`ChainEncF`): `start c` for every root `c`, and
the trace-back (`traceBackF`) ends at ANY start and returns the root with the chain. Every sub-protocol of the run is
a WINDOW: a root, a predicate `inW` on the item list of a chain prefix (its range of positions, and for a fork the
items after the fork point), its own state `St` (alive / doomed), its start (`s` heads) and its per-step errors `e`.
Windows are pairwise disjoint on the same root (`hdisj`), so a prover query, traced back to ONE (root, chain), names
the escape set of AT MOST ONE window: each prover query is charged at most `εmax` ONCE, whatever the number of
windows.

* §1 `ChainEncF` (roots `ι`), `toEnc c` (the chain of root `c`, an `FSChain.ChainEnc`, so every one-chain lemma
  applies), `traceBackF`, `traceBackF_of_traceBack` (the forest trace-back agrees with root `c`'s),
  `traceBackF_chain`; the single-start special case `ofEnc` (`ofEnc_toEnc`, `traceBackF_ofEnc`); `tgtF` (the guess
  targets, shared by every root: `tgtF_eq`), `wdF`/`nxF` (step width and next queries, shared), `widePtsF_injective`.
* §2 the window-family charge: `Wins` (the windows' data), `eF` (the error of the unique window containing a traced
  step; `eF_le`: at most `εmax` under `hdisj`), `chgF` (the charge at a position: a FIRST occurrence against a
  collision-free log, of a link whose digest traces back), `badF` (the escape set of the window containing the traced
  step), `badF_prob_le` (the set has probability at most the charge).
* §3 the verifier: `forestOC` (it recomputes a list of chains from their roots), `eR` / `vTotF` (its charge: a step
  already hashed by an earlier chain of the list is charged nothing, so a fork's shared prefix costs nothing);
  `chgF_sum_le`: the charges along the whole run are at most `qa·εmax + vTotF`.
* §4 **`run_chain_sound`**: for a prover making at most `qa` queries and windows covered by the verifier's chains,
  `Pr[some window starts doomed and ends alive] ≤ qa·εmax + B + collBound (qa + nV) D + collBound (qa + nV + 1) D`,
  `B` any bound on the verifier's charge `vTotF` (with `e w := 0` outside window `w`, `B` is the sum of the windows'
  own verifier terms), `nV` the verifier's query budget.
* §5 fixtures (`nonVacuitySpec`, `nonVacuity`): a two-root forest on `Fin 64` digests (`tf`), two windows; one link
  query traced into the first window is charged ONCE (`tfOnce`: `eF = 1/64`, not `2/64`, though both windows
  share the root); the theorem applied to a one-query prover (`tfFixture`), its event has a member at an explicit
  oracle (`tf_event`) and the evaluated bound is `19/64 < 1` (`tf_bound_lt_one`).

Limitation (stated, not hidden): one `Steps` structure for the whole forest (a step's width is a function of its first
item); J's transcripts use the same squeeze items for vector challenges.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib (oneSteps oneSteps_ents flatMap_oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. The forest encoding -/

/-- **A forest of hash chains**: one link encoding (`link`, injective with left inverse `ldec`) and one start query
per root `c : ι` (`start`, recognised by `startOf`); no start decodes as a link. -/
structure ChainEncF (ι It Q D : Type) where
  start : ι → Q
  startOf : Q → Option ι
  link : D → It → Q
  ldec : Q → Option (D × It)
  ldec_link : ∀ d it, ldec (link d it) = some (d, it)
  ldec_start : ∀ c, ldec (start c) = none
  startOf_start : ∀ c, startOf (start c) = some c
  start_of_startOf : ∀ y c, startOf y = some c → start c = y

namespace ChainEncF

variable {ι It Q D : Type} (C : ChainEncF ι It Q D)

/-- **The chain of root `c`**: the shared link encoding with `c`'s start query. -/
def toEnc (c : ι) : ChainEnc It Q D where
  start := C.start c
  link := C.link
  ldec := C.ldec
  ldec_link := C.ldec_link
  ldec_start := C.ldec_start c

/-- Different roots have different start queries. -/
theorem start_injective : Function.Injective C.start := by
  intro a b h
  have h1 := C.startOf_start a
  rw [h, C.startOf_start b] at h1
  exact (Option.some.inj h1).symm

/-- The width of the step a query starts (`ChainEnc.wdQ`, the same for every root). -/
def wdF (S : Steps It) (y : Q) : ℕ := (C.ldec y).elim 1 (fun p => S.wd p.2)

/-- The next queries of the step a query starts (`ChainEnc.nxQ`, the same for every root). -/
def nxF (S : Steps It) (y : Q) : ℕ → D → Q := fun j d => (C.ldec y).elim y (fun p => C.link d (S.cont p.2 j))

theorem wdF_link (S : Steps It) (d : D) (it : It) : C.wdF S (C.link d it) = S.wd it := by
  simp [wdF, C.ldec_link]

theorem nxF_link (S : Steps It) (c : ι) (d : D) (it : It) :
    C.nxF S (C.link d it) = (C.toEnc c).stepNx S it := by
  funext j d'
  simp [nxF, ChainEnc.stepNx, toEnc, C.ldec_link]

/-- The queries of a step are distinct (`ChainEnc.widePts_injective` for the forest). -/
theorem widePtsF_injective (S : Steps It) (y : Q) (b : Fin (C.wdF S y) → D) :
    Function.Injective (widePts y (C.nxF S y) b) := by
  rcases hy : C.ldec y with _ | ⟨d, it⟩
  · have hw : C.wdF S y = 1 := by simp [wdF, hy]
    intro i j _
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · have hw : C.wdF S y = S.wd it := by simp [wdF, hy]
    have hn : ∀ j d', C.nxF S y j d' = C.link d' (S.cont it j) := by
      intro j d'
      simp [nxF, hy]
    have hdec : ∀ j : Fin (C.wdF S y),
        (C.ldec (widePts y (C.nxF S y) b j)).map Prod.snd = some (stepItem S.cont it j) := by
      intro j
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        rw [widePts_zero]
        simp [hy, stepItem]
      | succ i =>
        rw [widePts_succ, hn, C.ldec_link]
        simp [stepItem]
    intro i j hij
    have h1 := hdec i
    have h2 := hdec j
    rw [hij] at h1
    rw [h1] at h2
    exact Fin.ext (S.distinct it i j (hw ▸ i.isLt) (hw ▸ j.isLt) (Option.some.inj h2))

variable [DecidableEq Q] [DecidableEq D]

/-- **The forest trace-back** of a digest `d` through a log `P`: the first logged question answered `d`; if it is a
start, its root and the empty chain; otherwise decode it as `link(d', it)` and trace back `d'` (fuel `f`). -/
def traceBackF (P : List (Q × D)) : ℕ → D → Option (ι × List (It × D))
  | 0, _ => none
  | f + 1, d =>
    match findPre P d with
    | none => none
    | some y =>
      match C.startOf y with
      | some c => some (c, [])
      | none =>
        match C.ldec y with
        | none => none
        | some p => (traceBackF P f p.1).map (fun r => (r.1, r.2 ++ [(p.2, d)]))

/-- **The forest trace-back agrees with each root's**: a chain root `c`'s trace-back returns is returned with `c`. -/
theorem traceBackF_of_traceBack (P : List (Q × D)) (c : ι) : ∀ (f : ℕ) (d : D) (τ : List (It × D)),
    (C.toEnc c).traceBack P f d = some τ → C.traceBackF P f d = some (c, τ)
  | 0, _, _, h => by simp [ChainEnc.traceBack] at h
  | f + 1, d, τ, h => by
    rcases hf : findPre P d with _ | y
    · simp [ChainEnc.traceBack, hf] at h
    · by_cases hy : y = C.start c
      · subst hy
        have hτ : τ = [] := by
          simp only [ChainEnc.traceBack, hf] at h
          simpa [toEnc] using h.symm
        subst hτ
        simp [traceBackF, hf, C.startOf_start]
      · have hs : C.startOf y = none := by
          rcases hso : C.startOf y with _ | c'
          · rfl
          · exfalso
            have hy' := C.start_of_startOf y c' hso
            have hl : C.ldec y = none := by rw [← hy']; exact C.ldec_start c'
            simp only [ChainEnc.traceBack, hf] at h
            rw [if_neg (by simpa [toEnc] using hy)] at h
            simp [toEnc, hl] at h
        rcases hd : C.ldec y with _ | ⟨d', it⟩
        · simp only [ChainEnc.traceBack, hf] at h
          rw [if_neg (by simpa [toEnc] using hy)] at h
          simp [toEnc, hd] at h
        · simp only [ChainEnc.traceBack, hf] at h
          rw [if_neg (by simpa [toEnc] using hy)] at h
          simp only [toEnc, hd] at h
          obtain ⟨τ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
          have ih := traceBackF_of_traceBack P c f d' τ0 h0
          simp [traceBackF, hf, hs, hd, ih]

/-- **The trace-back recovers a chain of the forest** (`ChainEnc.traceBack_chain` at root `c`). -/
theorem traceBackF_chain (H : Q → D) {P : List (Q × D)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : ∀ a ∈ P.map Prod.fst, ∀ b ∈ P.map Prod.fst, a ≠ b → H a ≠ H b) (c : ι)
    {τ : List (It × D)} {qs : List Q} (hc : (C.toEnc c).Chain H τ qs) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst)
    (x : ℕ) : C.traceBackF P (τ.length + 1 + x) ((C.toEnc c).lastD H τ) = some (c, τ) :=
  C.traceBackF_of_traceBack P c _ _ _ ((C.toEnc c).traceBack_chain H hP hnc hc hq x)

/-- **The guess targets** (`ChainEnc.chainTargets`, read off `ldec` alone: the same for every root). -/
def tgtF (P : List (Q × D)) (y : Q) : Finset D :=
  (P.map Prod.fst).toFinset.biUnion (fun y' => ((C.ldec y').map Prod.fst).toFinset) ∪ ((C.ldec y).map Prod.fst).toFinset

theorem tgtF_eq (c : ι) : (C.toEnc c).chainTargets = C.tgtF := rfl

theorem tgtF_card (P : List (Q × D)) (y : Q) : (C.tgtF P y).card ≤ P.length + 1 := by
  unfold tgtF
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    calc ∑ y' ∈ (P.map Prod.fst).toFinset, ((C.ldec y').map Prod.fst).toFinset.card
        ≤ ∑ _y' ∈ (P.map Prod.fst).toFinset, 1 :=
          sum_le_sum (fun y' _ => ChainEnc.option_card_toFinset_le _)
      _ = (P.map Prod.fst).toFinset.card := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ P.length := (List.toFinset_card_le _).trans (by simp)
  · exact ChainEnc.option_card_toFinset_le _

end ChainEncF

/-- **The single-start special case**: a chain encoding is a forest with one root. -/
def ofEnc {It Q D : Type} [DecidableEq Q] (C : ChainEnc It Q D) : ChainEncF Unit It Q D where
  start _ := C.start
  startOf y := if y = C.start then some () else none
  link := C.link
  ldec := C.ldec
  ldec_link := C.ldec_link
  ldec_start _ := C.ldec_start
  startOf_start _ := if_pos rfl
  start_of_startOf y _ h := by
    split_ifs at h with hy
    exact hy.symm

theorem ofEnc_toEnc {It Q D : Type} [DecidableEq Q] (C : ChainEnc It Q D) : (ofEnc C).toEnc () = C := by
  cases C
  rfl

/-- The single-root forest trace-back is the chain trace-back, tagged with the one root. -/
theorem traceBackF_ofEnc {It Q D : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEnc It Q D)
    (P : List (Q × D)) : ∀ (f : ℕ) (d : D), (ofEnc C).traceBackF P f d = (C.traceBack P f d).map (fun τ => ((), τ))
  | 0, _ => rfl
  | f + 1, d => by
    rcases hf : findPre P d with _ | y
    · simp [ChainEncF.traceBackF, ChainEnc.traceBack, hf]
    · by_cases hy : y = C.start
      · simp [ChainEncF.traceBackF, ChainEnc.traceBack, hf, hy, ofEnc]
      · rcases hd : C.ldec y with _ | ⟨d', it⟩
        · simp [ChainEncF.traceBackF, ChainEnc.traceBack, hf, hy, ofEnc, hd]
        · have ih := traceBackF_ofEnc C P f d'
          have hs : (ofEnc C).startOf y = none := by simp [ofEnc, hy]
          have hd' : (ofEnc C).ldec y = some (d', it) := hd
          simp only [ChainEncF.traceBackF, ChainEnc.traceBack, hf, if_neg hy, hs, hd', hd, ih]
          simp [Option.map_map, Function.comp_def]

/-! ## 2. The window-family charge -/

/-- **The windows' data** (all oracle-independent): for each window `w`, its root, its predicate on a chain prefix's
items (`inW`: its range of positions, for a fork the items after the fork point), its state (`St`, read with the
run's log; `¬ St` is doomed), its start (`s` heads of its chain), its chain's heads as the verifier reads them from
the prover's output, and its per-step errors `e`. -/
structure Wins (W ι It Q D α : Type) where
  root : W → ι
  inW : W → List It → Prop
  St : W → List (Q × D) → List (It × D) → Prop
  s : W → ℕ
  heads : W → α → List It
  e : W → List (It × D) → It → ℝ≥0∞

section Charge

variable {W ι It Q D α : Type} [Fintype W]

open Classical in
/-- **The error of a traced step** `(c, τ, it)`: the error of the window (on root `c`, containing `τ`) it lies in;
with disjoint windows a sum of at most one term. -/
noncomputable def eF (Wd : Wins W ι It Q D α) (c : ι) (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  ∑ w, if Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0

/-- **A traced step is charged at most `εmax`**: the windows on one root are disjoint, so at most one term. -/
theorem eF_le (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ εmax)
    (hdisj : ∀ w w', Wd.root w = Wd.root w' → ∀ its, Wd.inW w its → Wd.inW w' its → w = w')
    (c : ι) (τ : List (It × D)) (it : It) : eF Wd c τ it ≤ εmax := by
  unfold eF
  by_cases hex : ∃ w, Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst)
  · obtain ⟨w0, h0⟩ := hex
    rw [Finset.sum_eq_single w0]
    · rw [if_pos h0]
      exact he _ _ _
    · intro w _ hw
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hw (hdisj w w0 (h1.trans h0.1.symm) _ h2 h0.2)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro w _
      rw [if_neg]
      exact fun h => hex ⟨w, h⟩

variable [DecidableEq Q] [DecidableEq D]

open Classical in
/-- **The charge at a position** (log `P` before it, query `y`): at the FIRST occurrence of `y` against a
collision-free log, the error of the step `y` starts, from the chain its digest traces back to; else `0`. -/
noncomputable def chgF (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (P : List (Q × D)) (y : Q) :
    ℝ≥0∞ :=
  if y ∉ P.map Prod.fst ∧ NoCollL P then
    match C.ldec y with
    | none => 0
    | some p =>
      match C.traceBackF P (ℓ + 1) p.1 with
      | none => 0
      | some r => eF Wd r.1 r.2 p.2
  else 0

/-- **The set named at a position**: at a first occurrence against a collision-free log, the digest lists that take
the traced chain (whole steps) out of doom in the window containing it. -/
def badF (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (P : List (Q × D)) (y : Q)
    (ds : List D) : Prop :=
  y ∉ P.map Prod.fst ∧ NoCollL P ∧ ∃ d it c τ, C.ldec y = some (d, it) ∧ C.traceBackF P (ℓ + 1) d = some (c, τ)
    ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
    ∧ ∃ w, Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) ∧ ¬ Wd.St w P τ ∧ Wd.St w P (τ ++ S.ents it ds)

theorem chgF_eq (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q} {d : D}
    {it : It} {c : ι} {τ : List (It × D)} (hc : y ∉ P.map Prod.fst ∧ NoCollL P) (hy : C.ldec y = some (d, it))
    (htb : C.traceBackF P (ℓ + 1) d = some (c, τ)) : chgF C Wd ℓ P y = eF Wd c τ it := by
  unfold chgF
  rw [if_pos hc]
  simp only [hy, htb]

theorem chgF_of_mem (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q}
    (hm : y ∈ P.map Prod.fst) : chgF C Wd ℓ P y = 0 := by
  unfold chgF
  rw [if_neg (fun h => h.1 hm)]

theorem chgF_of_ldec_none (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) {P : List (Q × D)} {y : Q}
    (hy : C.ldec y = none) : chgF C Wd ℓ P y = 0 := by
  unfold chgF
  split_ifs
  · simp only [hy]
  · rfl

/-- The charge is at most the traced step's error when the trace-back succeeds, and `0` otherwise. -/
theorem chgF_le (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) (P : List (Q × D)) (y : Q) : chgF C Wd ℓ P y ≤ εmax := by
  unfold chgF
  split_ifs
  · split
    · exact zero_le
    · split
      · exact zero_le
      · exact hF _ _ _
  · exact zero_le

/-- **The named set has probability at most the charge.** The escape sets of the windows containing the traced step
are summed; there is at most one by `hdisj`, but the bound does not need it. -/
theorem badF_prob_le [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α)
    (ℓ : ℕ)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (P : List (Q × D)) (y : Q) :
    (PMF.uniformOfFintype (Fin (C.wdF S y) → D)).toOuterMeasure {b | badF C S Wd ℓ P y (List.ofFn b)}
      ≤ chgF C Wd ℓ P y := by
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
  rw [chgF_eq C Wd ℓ hc hy htb]
  have hw : C.wdF S y = S.wd it := by simp [ChainEncF.wdF, hy]
  let E : W → Set (Fin (C.wdF S y) → D) := fun w =>
    {b | Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
      ∧ ¬ Wd.St w P τ ∧ Wd.St w P (τ ++ S.ents it (List.ofFn b))}
  have hsub : {b : Fin (C.wdF S y) → D | badF C S Wd ℓ P y (List.ofFn b)} ⊆ ⋃ w ∈ (univ : Finset W), E w := by
    intro b hb
    obtain ⟨-, -, d', it', c', τ', h1, h2, h3, w, h4, h5, h6, h7⟩ := hb
    rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [htb, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [Set.mem_iUnion]
    exact ⟨w, mem_univ _, h4, h5, h3, h6, h7⟩
  have hE : ∀ w, μ (E w) ≤ if Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0 := by
    intro w
    by_cases hcw : Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst) ∧ (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items)
        ∧ ¬ Wd.St w P τ
    · rw [if_pos ⟨hcw.1, hcw.2.1⟩]
      have h1 : E w ⊆ {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))} := fun b hb => hb.2.2.2.2
      refine (MeasureTheory.measure_mono h1).trans ?_
      rw [hμ, prob_ofFn_congr hw (fun ds => Wd.St w P (τ ++ S.ents it ds))]
      exact hround w P τ it hcw.2.1 hcw.2.2.1 hcw.2.2.2
    · exact hnull _ (fun b hb => hcw ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩) _
  calc μ {b | badF C S Wd ℓ P y (List.ofFn b)}
      ≤ μ (⋃ w ∈ (univ : Finset W), E w) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ w, μ (E w) := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ eF Wd c τ it := sum_le_sum (fun w _ => hE w)

end Charge

/-! ## 3. The verifier and the sum of the charges -/

section Verifier

variable {ι It Q D : Type}

/-- **The verifier's hashing of the forest**: it recomputes each listed chain `(root, heads)` from its root. -/
def forestOC (C : ChainEncF ι It Q D) (S : Steps It) : List (ι × List It) → OC Q D Unit
  | [] => .ret ()
  | p :: rest => ((C.toEnc p.1).chainOC (p.2.flatMap S.items)).bind (fun _ => forestOC C S rest)

/-- The verifier's query count: one start query and one link per item, per chain. -/
def fLen (S : Steps It) (l : List (ι × List It)) : ℕ := (l.map (fun p => (p.2.flatMap S.items).length + 1)).sum

theorem forestOC_bounded (C : ChainEncF ι It Q D) (S : Steps It) :
    ∀ l : List (ι × List It), (forestOC C S l).Bounded (fLen S l)
  | [] => trivial
  | p :: rest => by
    have h := ((C.toEnc p.1).chainOC_bounded (p.2.flatMap S.items)).bind (fun _ => forestOC_bounded C S rest)
    simpa [fLen, forestOC] using h

/-- Every listed chain's queries are among the verifier's. -/
theorem chainOC_queries_sub_forest (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D) :
    ∀ l : List (ι × List It), ∀ p ∈ l, ∀ y ∈ OC.queries H ((C.toEnc p.1).chainOC (p.2.flatMap S.items)),
      y ∈ OC.queries H (forestOC C S l)
  | [], p, hp => absurd hp (by simp)
  | q :: rest, p, hp => by
    intro y hy
    rw [forestOC, OC.queries_bind]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (chainOC_queries_sub_forest C S H rest p hp y hy)

/-- The queries of a chain's prefix are among the chain's. -/
theorem chainOC_queries_prefix (E : ChainEnc It Q D) (H : Q → D) {its₁ its₂ : List It} (h : its₁ <+: its₂) :
    ∀ y ∈ OC.queries H (E.chainOC its₁), y ∈ OC.queries H (E.chainOC its₂) := by
  obtain ⟨r, rfl⟩ := h
  intro y hy
  rw [ChainEnc.chainOC, OC.queries_ask] at hy ⊢
  rw [E.chainOCFrom_queries_append]
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

variable {W α : Type} [Fintype W]

open Classical in
/-- **The verifier's charge of a step of a listed chain**: `0` if an EARLIER listed chain on the same root already
hashed the same items (the step's query is then a repeat: a fork's shared prefix), else the traced step's error. -/
noncomputable def eR (S : Steps It) (Wd : Wins W ι It Q D α) (prev : List (ι × List It)) (c : ι)
    (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  if ∃ q ∈ prev, q.1 = c ∧ τ.map Prod.fst ++ [it] <+: q.2.flatMap S.items then 0 else eF Wd c τ it

/-- **The verifier's total charge** along its listed chains (`prev` the chains listed before). -/
noncomputable def vTotF (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) :
    List (ι × List It) → List (ι × List It) → ℝ≥0∞
  | _, [] => 0
  | prev, p :: rest => (C.toEnc p.1).vSumFrom (eR S Wd prev p.1) H [] (p.2.flatMap S.items)
      + vTotF C S Wd H (prev ++ [p]) rest

/-- A charge read on a log `Pre ++ L` at position `|Pre| + t` is the charge with `Pre` prepended, at `t` of `L`. -/
theorem gpos_append_shift (f : List (Q × D) → Q → ℝ≥0∞) (Pre L : List (Q × D)) (t : ℕ) :
    gpos f (Pre ++ L) (Pre.length + t) = gpos (fun P y => f (Pre ++ P) y) L t := by
  unfold gpos
  rw [List.getElem?_append_right (by omega), show Pre.length + t - Pre.length = t by omega,
    List.take_append, List.take_of_length_le (by omega), show Pre.length + t - Pre.length = t by omega]

/-- A charge read before the end of `L` does not see what follows `L`. -/
theorem gpos_append_left (f : List (Q × D) → Q → ℝ≥0∞) (L R : List (Q × D)) (t : ℕ) (ht : t < L.length) :
    gpos f (L ++ R) t = gpos f L t := by
  unfold gpos
  rw [List.getElem?_append_left ht, List.take_append_of_le_length ht.le]

/-- Past the end of the log, the charge is `0`. -/
theorem gpos_of_length_le (f : List (Q × D) → Q → ℝ≥0∞) (L : List (Q × D)) (t : ℕ) (ht : L.length ≤ t) :
    gpos f L t = 0 := by
  unfold gpos
  rw [List.getElem?_eq_none ht]

variable [DecidableEq Q] [DecidableEq D]

/-- **One listed chain's charges** (its log read after `Pre`, the chains `prev` hashed in `Pre`) are at most its
`vSumFrom` with `eR`. -/
theorem chgF_chain_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (H : Q → D)
    (Pre : List (Q × D)) (hPre : ∀ en ∈ Pre, en.2 = H en.1) (prev : List (ι × List It))
    (hprev : ∀ q ∈ prev, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)), z ∈ Pre.map Prod.fst)
    (c : ι) (its : List It) (hits : its.length ≤ ℓ) (N : ℕ) :
    ∑ t ∈ range N, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) (((C.toEnc c).chainOC its).runLog H).2 t
      ≤ (C.toEnc c).vSumFrom (eR S Wd prev c) H [] its := by
  set E := C.toEnc c with hE
  set LV := (E.chainOC its).runLog H |>.2 with hLV
  set g := gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) LV with hg
  have hlen : LV.length = its.length + 1 := E.chainOC_runLog_length H its
  have hLVans : ∀ en ∈ LV, en.2 = H en.1 := OC.runLog_answer H _
  -- the start query is charged nothing
  have hg0 : g 0 = 0 := by
    have h0 : (LV[0]?).map Prod.fst = some E.start := E.chainOC_runLog_zero H its
    rcases hv : LV[0]? with _ | en
    · simp [hg, gpos, hv]
    · rw [hv, Option.map_some, Option.some.injEq] at h0
      simp only [hg, gpos, hv]
      rw [h0]
      exact chgF_of_ldec_none C Wd ℓ (C.ldec_start c)
  -- the link of item `m` is charged at most `eR` at the chain of the first `m` items
  have hgS : ∀ m, g (m + 1) ≤ E.vPos (eR S Wd prev c) H [] its m := by
    intro m
    by_cases hm : m < its.length
    · have h1 := E.chainOC_runLog_succ H its m hm
      rw [← hLV] at h1
      obtain ⟨en, hen, hen1⟩ := Option.map_eq_some_iff.mp h1
      set τm := E.chainFrom H [] (its.take m) with hτm
      have hgv : g (m + 1) = chgF C Wd ℓ (Pre ++ LV.take (m + 1)) (E.link (E.lastD H τm) its[m]) := by
        simp only [hg, gpos, hen, hen1]
      have hvp : E.vPos (eR S Wd prev c) H [] its m = eR S Wd prev c τm its[m] := by
        unfold ChainEnc.vPos
        rw [List.getElem?_eq_getElem hm]
      rw [hgv, hvp]
      have hτmap : τm.map Prod.fst = its.take m := E.chainFrom_nil_map_fst H _
      unfold eR
      split_ifs with hrep
      · -- a repeat of an earlier chain's step: the query is in `Pre`
        obtain ⟨q, hq, hq1, hqp⟩ := hrep
        refine le_of_eq (chgF_of_mem C Wd ℓ ?_)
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
      · -- otherwise the traced chain is the chain of the first `m` items
        by_cases hc : E.link (E.lastD H τm) its[m] ∉ (Pre ++ LV.take (m + 1)).map Prod.fst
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
          rw [chgF_eq C Wd ℓ hc hy htb]
        · unfold chgF
          rw [if_neg hc]
          exact zero_le
    · have hnone : LV.length ≤ m + 1 := by omega
      rw [hg, gpos_of_length_le _ _ _ hnone]
      exact zero_le
  have hfin : ∑ t ∈ range (its.length + 1), g t ≤ E.vSumFrom (eR S Wd prev c) H [] its := by
    rw [Finset.sum_range_succ', hg0, add_zero, ← E.vSumFrom_eq_sum (eR S Wd prev c) H [] its its.length le_rfl]
    exact sum_le_sum (fun m _ => hgS m)
  calc ∑ t ∈ range N, g t ≤ ∑ t ∈ range (its.length + 1 + N), g t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range (its.length + 1), g t + ∑ t ∈ range N, g (its.length + 1 + t) := Finset.sum_range_add _ _ _
    _ = ∑ t ∈ range (its.length + 1), g t := by
        have hz : ∑ t ∈ range N, g (its.length + 1 + t) = 0 :=
          Finset.sum_eq_zero (fun t _ => gpos_of_length_le _ LV (its.length + 1 + t) (by omega))
        rw [hz, add_zero]
    _ ≤ _ := hfin

/-- **The verifier's charges along its log** (read after `Pre`) are at most `vTotF`. -/
theorem chgF_forest_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (H : Q → D) :
    ∀ (l prev : List (ι × List It)) (Pre : List (Q × D)), (∀ en ∈ Pre, en.2 = H en.1) →
      (∀ q ∈ prev, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)), z ∈ Pre.map Prod.fst) →
      (∀ p ∈ l, (p.2.flatMap S.items).length ≤ ℓ) → ∀ N : ℕ,
      ∑ t ∈ range N, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) ((forestOC C S l).runLog H).2 t
        ≤ vTotF C S Wd H prev l
  | [], prev, Pre, _, _, _, N => by
    rw [Finset.sum_eq_zero (fun t _ => gpos_of_length_le _ _ _ (by simp [forestOC, OC.runLog]))]
    exact zero_le
  | p :: rest, prev, Pre, hPre, hprev, hℓ, N => by
    set LP := ((C.toEnc p.1).chainOC (p.2.flatMap S.items)).runLog H |>.2 with hLP
    set LR := (forestOC C S rest).runLog H |>.2 with hLR
    have hL : ((forestOC C S (p :: rest)).runLog H).2 = LP ++ LR := by
      rw [forestOC, OC.runLog_bind]
    rw [hL, vTotF]
    calc ∑ t ∈ range N, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) (LP ++ LR) t
        ≤ ∑ t ∈ range (LP.length + N), gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) (LP ++ LR) t :=
          Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ = ∑ t ∈ range LP.length, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) (LP ++ LR) t
          + ∑ t ∈ range N, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) (LP ++ LR) (LP.length + t) :=
          Finset.sum_range_add _ _ _
      _ = ∑ t ∈ range LP.length, gpos (fun P y => chgF C Wd ℓ (Pre ++ P) y) LP t
          + ∑ t ∈ range N, gpos (fun P y => chgF C Wd ℓ ((Pre ++ LP) ++ P) y) LR t := by
          congr 1
          · exact sum_congr rfl (fun t ht => gpos_append_left _ _ _ t (mem_range.mp ht))
          · refine sum_congr rfl (fun t _ => ?_)
            rw [gpos_append_shift]
            simp only [List.append_assoc]
      _ ≤ _ := by
          refine add_le_add (chgF_chain_le C S Wd ℓ H Pre hPre prev hprev p.1 _ (hℓ p List.mem_cons_self) _) ?_
          refine chgF_forest_le C S Wd ℓ H rest (prev ++ [p]) (Pre ++ LP) ?_ ?_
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

/-- The run: the prover, then the verifier hashing the listed chains of its output. -/
def runF (C : ChainEncF ι It Q D) (S : Steps It) {β : Type} (A : OC Q D β) (chs : β → List (ι × List It)) :
    OC Q D Unit :=
  A.bind (fun o => forestOC C S (chs o))

/-- **The charges along the run** are at most `qa·εmax` (the prover's positions, each at most `εmax`) plus the
verifier's charge `vTotF`. -/
theorem chgF_sum_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) {β : Type} (A : OC Q D β) (chs : β → List (ι × List It))
    (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ) (qa n : ℕ) (hA : A.Bounded qa) (H : Q → D) :
    ∑ t ∈ range n, gpos (chgF C Wd ℓ) ((runF C S A chs).runLog H).2 t
      ≤ (qa : ℝ≥0∞) * εmax + vTotF C S Wd H [] (chs (A.run H)) := by
  set LA := (A.runLog H).2 with hLA
  set LV := (forestOC C S (chs (A.run H))).runLog H |>.2 with hLV
  have hL : ((runF C S A chs).runLog H).2 = LA ++ LV := by rw [runF, OC.runLog_bind]
  have hkq : LA.length ≤ qa := OC.runLog_length_le H A qa hA
  rw [hL]
  calc ∑ t ∈ range n, gpos (chgF C Wd ℓ) (LA ++ LV) t
      ≤ ∑ t ∈ range (LA.length + n), gpos (chgF C Wd ℓ) (LA ++ LV) t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range LA.length, gpos (chgF C Wd ℓ) (LA ++ LV) t
          + ∑ t ∈ range n, gpos (fun P y => chgF C Wd ℓ (LA ++ P) y) LV t := by
        rw [Finset.sum_range_add]
        congr 1
        exact sum_congr rfl (fun t _ => gpos_append_shift _ _ _ t)
    _ ≤ (qa : ℝ≥0∞) * εmax + vTotF C S Wd H [] (chs (A.run H)) := by
        refine add_le_add ?_ (chgF_forest_le C S Wd ℓ H _ [] LA (OC.runLog_answer H A) (by simp) (hℓ _) n)
        calc ∑ t ∈ range LA.length, gpos (chgF C Wd ℓ) (LA ++ LV) t
            ≤ ∑ _t ∈ range LA.length, εmax := sum_le_sum (fun t _ => by
              unfold gpos
              split
              · exact chgF_le C Wd ℓ εmax hF _ _
              · exact zero_le)
          _ = (LA.length : ℝ≥0∞) * εmax := by rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ (qa : ℝ≥0∞) * εmax := mul_le_mul' (by exact_mod_cast hkq) le_rfl

end Verifier

/-! ## 4. The run-level chain theorem -/

section Sound

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **RUN-LEVEL FIAT–SHAMIR OVER A FOREST OF CHAINS WITH WINDOWS** (ruling (B)). A prover making at most `qa` hash
queries outputs `o`; the verifier recomputes the listed chains `chs o` (at most `nV` queries, every chain at most `ℓ`
items). Each window `w` is a prefix of a listed chain on its root (`hwin`); after its first `s w` heads every step of
it lies in the window (`hcov`); its state escapes doom at a step in the window with probability at most `e w τ it`
(`hround`) and is fixed once the chain is logged (`hstab`, step-local); windows on one root are disjoint (`hdisj`).
Then the probability that SOME window starts doomed and ends alive is at most
`qa·εmax + B + collBound (qa + nV) D + collBound (qa + nV + 1) D`, `B` any bound on the verifier's charge `vTotF`.
Each prover query is charged at most `εmax` ONCE (`eF_le`), not once per window. -/
theorem run_chain_sound (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ εmax)
    (hdisj : ∀ w w', Wd.root w = Wd.root w' → ∀ its, Wd.inW w its → Wd.inW w' its → w = w')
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
    (B : ℝ≥0∞) (hB : ∀ (H : Q → D) (o : α), vTotF C S Wd H [] (chs o) ≤ B)
    (qa : ℕ) (A : OC Q D α) (hA : A.Bounded qa) :
    prH (fun H => ∃ w, ¬ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items)))
      ≤ (qa : ℝ≥0∞) * εmax + B + collBound (qa + nV) D + collBound (qa + nV + 1) D := by
  classical
  set T := qa + nV with hT
  set Cm := runF C S A chs with hCmdef
  have hCm : Cm.Bounded T := hA.bind (fun o => (forestOC_bounded C S (chs o)).mono (hnV o))
  have hF : ∀ c τ it, eF Wd c τ it ≤ εmax := eF_le Wd εmax he hdisj
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdF S) (C.nxF S) (C.widePtsF_injective S)
    (badF C S Wd ℓ) (chgF C Wd ℓ)
    (fun P y => badF_prob_le C S Wd ℓ hround P y) ((qa : ℝ≥0∞) * εmax + B)
    (fun H => (chgF_sum_le C S Wd ℓ εmax hF A chs hℓ qa T hA H).trans (add_le_add le_rfl (hB H _)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.tgtF (fun t => t + 1) (fun P y => C.tgtF_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdF S) (C.nxF S) (badF C S Wd ℓ) H (Cm.runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
        ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2} := by
    rintro H ⟨w, hns, hs⟩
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
    set hds := Wd.heads w (A.run H) with hhds
    set its := hds.flatMap S.items with hits
    set s := Wd.s w with hsdef
    -- window `w`'s chain is a prefix of a listed chain: its queries are logged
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
    -- the escaping step lies in window `w`
    have hinW : Wd.inW w (τ'.map Prod.fst) := by
      rw [hτ'0, E.chainFrom_nil_map_fst]
      exact hcov w (A.run H) (hds.take s ++ pre) it post hhds_split (by rw [List.length_append, hlen_hd]; omega)
    -- the chain `τ'` and its queries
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
    -- the step's first query and its first occurrence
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
    have hwd : C.wdF S y = S.wd it := C.wdF_link S _ it
    have hnx : C.nxF S y = E.stepNx S it := C.nxF_link S (Wd.root w) _ it
    have htb := C.traceBackF_chain H hPL hPnc (Wd.root w) hc' hord (ℓ - τ'.length)
    rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
    refine ⟨t, (y, e2), ht, hfirst, ?_, hfirst, ?_, ?_⟩
    · -- the later queries of the step were not asked before its first one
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
    · -- no two logged questions before it share an answer
      intro a ha b hb hab
      rw [hPL a ha, hPL b hb]
      exact hPnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
    · -- the step's digests are named by the log before it, in window `w`
      have hst := hstab w H (L.take t) L τ' qs' hc' hinW hord (List.take_prefix t L) hL
      have hvals : List.ofFn (wideVals H y (C.nxF S y) (C.wdF S y))
          = (List.range (S.wd it)).map (wideValsN H y (E.stepNx S it)) := by
        rw [ofFn_wideVals, hwd, hnx]
      rw [E.chainFrom_step] at hs'
      refine ⟨E.lastD H τ', it, Wd.root w, τ', C.ldec_link _ _, htb, ⟨hds.take s ++ pre, ?_⟩, w, rfl, hinW,
        fun h => hns' (hst.1.mp h), (hst.2 it _).mpr ?_⟩
      · rw [hτ'0, E.chainFrom_nil_map_fst]
      · rw [hvals]
        exact hs'
  calc prH (fun H => ∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdF S) (C.nxF S) (badF C S Wd ℓ) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdF S) (C.nxF S) (badF C S Wd ℓ) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.tgtF (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end Sound

/-! ## 5. Fixtures: two windows on one root, one query charged once -/

section Fix

/-- A charge at most `ε` per item sums to at most `|its|·ε` along a chain. -/
theorem vSumFrom_le_of_le {It Q D : Type} (E : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (ε : ℝ≥0∞)
    (he : ∀ τ it, e τ it ≤ ε) (H : Q → D) :
    ∀ (τ : List (It × D)) (its : List It), E.vSumFrom e H τ its ≤ (its.length : ℝ≥0∞) * ε
  | _, [] => by simp [ChainEnc.vSumFrom]
  | τ, it :: its => by
    rw [ChainEnc.vSumFrom, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (e τ it)]
    exact add_le_add (vSumFrom_le_of_le E e ε he H _ its) (he τ it)

/-- **A two-root forest**: items `Bool`, digests `Fin 64`, queries `Bool ⊕ (Fin 64 × Bool)` (`inl c` is root `c`'s
start, `inr (d, it)` the link of `d` with `it`). -/
def tf : ChainEncF Bool Bool (Bool ⊕ (Fin 64 × Bool)) (Fin 64) where
  start c := Sum.inl c
  startOf y := match y with
    | .inl c => some c
    | .inr _ => none
  link d it := Sum.inr (d, it)
  ldec y := match y with
    | .inl _ => none
    | .inr p => some p
  ldec_link _ _ := rfl
  ldec_start _ := rfl
  startOf_start _ := rfl
  start_of_startOf y c h := by
    cases y with
    | inl c' =>
      simp only [Option.some.injEq] at h
      rw [h]
    | inr p => cases h

/-- The step error, `1/64`. -/
noncomputable def tfE : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) / ((64 : ℕ) : ℝ≥0∞)

/-- **Two windows on the SAME root `false`**: window `false` is the first step (`s = 0`, one head), window `true` the
second step (`s = 1`, two heads); state "some digest is `0`"; error `1/64` each. -/
noncomputable def tfW : Wins Bool Bool Bool (Bool ⊕ (Fin 64 × Bool)) (Fin 64) (List Bool) where
  root _ := false
  inW w its := its.length = if w then 1 else 0
  St _ _ τ := ∃ e ∈ τ, e.2 = 0
  s w := if w then 1 else 0
  heads w o := o.take (if w then 2 else 1)
  e _ _ _ := tfE

/-- The verifier's one chain: root `false`, the output's first two items. -/
def tfChs : List Bool → List (Bool × List Bool) := fun o => [(false, o.take 2)]

/-- The one-query prover: it asks root `false`'s start query and outputs `[true, true]`. -/
def tfA : OC (Bool ⊕ (Fin 64 × Bool)) (Fin 64) (List Bool) := .ask (.inl false) fun _ => .ret [true, true]

theorem tfA_bounded : tfA.Bounded 1 := fun _ => trivial

/-- An oracle under which the second window escapes: `H(start) = 5`, `H(link(5, ·)) = 1`, `H(link(1, ·)) = 0`. -/
def tfH : Bool ⊕ (Fin 64 × Bool) → Fin 64
  | .inl _ => 5
  | .inr (d, _) => if d = 1 then 0 else 1

theorem tfW_disj : ∀ w w', tfW.root w = tfW.root w' → ∀ its, tfW.inW w its → tfW.inW w' its → w = w' := by
  intro w w' _ its h1 h2
  cases w <;> cases w' <;> simp_all [tfW]

theorem tf_ofFn_one (b : Fin 1 → Fin 64) : List.ofFn b = [b 0] := by simp [List.ofFn_succ]

/-- **The step bound**: from a doomed chain, one fresh digest revives it with probability `1/64`. -/
theorem tf_round (w : Bool) (P : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) (τ : List (Bool × Fin 64)) (it : Bool)
    (hns : ¬ tfW.St w P τ) :
    (PMF.uniformOfFintype (Fin ((oneSteps Bool).wd it) → Fin 64)).toOuterMeasure
      {b | tfW.St w P (τ ++ (oneSteps Bool).ents it (List.ofFn b))} ≤ tfW.e w τ it := by
  classical
  show (PMF.uniformOfFintype (Fin 1 → Fin 64)).toOuterMeasure
      {b | ∃ e ∈ τ ++ (oneSteps Bool).ents it (List.ofFn b), e.2 = 0} ≤ tfE
  have hset : {b : Fin 1 → Fin 64 | ∃ e ∈ τ ++ (oneSteps Bool).ents it (List.ofFn b), e.2 = 0}
      ⊆ {b | b 0 = 0} := by
    intro b hb
    obtain ⟨e, he, he0⟩ := hb
    rw [tf_ofFn_one, oneSteps_ents] at he
    rcases List.mem_append.mp he with h | h
    · exact absurd ⟨e, h, he0⟩ hns
    · rw [List.mem_singleton] at h
      rw [h] at he0
      exact he0
  refine (MeasureTheory.measure_mono hset).trans ?_
  rw [prob_uniform_eq_card (fun b : Fin 1 → Fin 64 => b 0 = 0)]
  have hc : (univ.filter (fun b : Fin 1 → Fin 64 => b 0 = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext b
    simp [funext_iff, Fin.forall_fin_one]
  rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
  exact le_rfl

theorem tf_hcov : ∀ w o pre it post, tfW.heads w o = pre ++ it :: post → tfW.s w ≤ pre.length →
    tfW.inW w (pre.flatMap (oneSteps Bool).items) := by
  intro w o pre it post h hs
  have hl := congrArg List.length h
  rw [flatMap_oneSteps]
  cases w
  · simp only [tfW, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_append, List.length_cons] at hl hs ⊢
    omega
  · simp only [tfW, ↓reduceIte, List.length_take, List.length_append, List.length_cons] at hl hs ⊢
    omega

theorem tf_hwin : ∀ w o, ∃ hd, (tfW.root w, hd) ∈ tfChs o ∧ tfW.heads w o <+: hd := by
  intro w o
  refine ⟨o.take 2, List.mem_singleton_self _, ?_⟩
  cases w
  · exact List.take_prefix_take_left (by decide)
  · exact List.prefix_refl _

theorem tf_hℓ : ∀ o, ∀ p ∈ tfChs o, (p.2.flatMap (oneSteps Bool).items).length ≤ 2 := by
  intro o p hp
  rw [List.mem_singleton.mp hp, flatMap_oneSteps, List.length_take]
  omega

theorem tf_hnV : ∀ o, fLen (oneSteps Bool) (tfChs o) ≤ 3 := by
  intro o
  simp only [fLen, tfChs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flatMap_oneSteps,
    List.length_take]
  omega

theorem tf_hB (H : Bool ⊕ (Fin 64 × Bool) → Fin 64) (o : List Bool) :
    vTotF tf (oneSteps Bool) tfW H [] (tfChs o) ≤ tfE + tfE := by
  simp only [tfChs, vTotF, add_zero]
  refine (vSumFrom_le_of_le _ _ tfE (fun τ it => ?_) H [] _).trans ?_
  · unfold eR
    split_ifs
    · exact zero_le
    · exact eF_le tfW tfE (fun _ _ _ => le_rfl) tfW_disj _ _ _
  · rw [flatMap_oneSteps, List.length_take]
    calc ((min 2 o.length : ℕ) : ℝ≥0∞) * tfE ≤ ((2 : ℕ) : ℝ≥0∞) * tfE :=
          mul_le_mul' (by exact_mod_cast min_le_left _ _) le_rfl
      _ = tfE + tfE := by rw [Nat.cast_ofNat, two_mul]

/-- **`run_chain_sound` on the two windows**: the one-query prover (`qa = 1`), the verifier's one chain (`ℓ = 2`,
`nV = 3`), `B = 2/64`; every premise discharged. -/
theorem tfFixture :
    prH (fun H => ∃ w, ¬ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (tfW.root w)).chainFrom H [] (((tfW.heads w (tfA.run H)).take (tfW.s w)).flatMap
            (oneSteps Bool).items))
        ∧ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (tfW.root w)).chainFrom H [] ((tfW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64) :=
  run_chain_sound tf (oneSteps Bool) tfW tfE (fun _ _ _ => le_rfl) tfW_disj
    (fun w P τ it _ _ hns => tf_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) tf_hcov tfChs tf_hwin 2 tf_hℓ 3 tf_hnV
    (tfE + tfE) tf_hB 1 tfA tfA_bounded

/-- **The event has a member**: at `tfH`, the second window's chain is doomed after its first head (digest `1`) and
alive after its second (digest `0`). -/
theorem tf_event : ∃ w, ¬ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog tfH).2
      ((tf.toEnc (tfW.root w)).chainFrom tfH [] (((tfW.heads w (tfA.run tfH)).take (tfW.s w)).flatMap
        (oneSteps Bool).items))
    ∧ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog tfH).2
      ((tf.toEnc (tfW.root w)).chainFrom tfH [] ((tfW.heads w (tfA.run tfH)).flatMap (oneSteps Bool).items)) := by
  refine ⟨true, ?_, ?_⟩ <;> simp only [tfW] <;> decide

/-- **The evaluated bound is below `1`**: `1/64 + 2/64 + 6/64 + 10/64 = 19/64`. -/
theorem tf_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64) < 1 := by
  rw [collBound, collBound, Fintype.card_fin, Nat.cast_one, one_mul, tfE, ENNReal.div_add_div_same,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add,
    ← Nat.cast_add, ← Nat.cast_add]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact Nat.cast_lt.mpr (by decide)

/-- **One query charged once across two windows on the same root**: the link `link(5, true)` after the start query
(answer `5`) traces back to root `false`'s empty chain; it lies in window `false` only, so it is charged `1/64`,
while the two windows' errors together are `2/64`. -/
theorem tfOnce :
    chgF tf tfW 2 [(.inl false, 5)] (.inr (5, true)) = tfE ∧ tfE < tfW.e false [] true + tfW.e true [] true := by
  refine ⟨?_, ?_⟩
  · have hc : (Sum.inr (5, true) : Bool ⊕ (Fin 64 × Bool)) ∉ ([(.inl false, 5)] : List ((Bool ⊕ (Fin 64 × Bool))
        × Fin 64)).map Prod.fst ∧ NoCollL ([(.inl false, 5)] : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) := by
      refine ⟨by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at ha hb
      subst ha
      subst hb
      exact absurd rfl hab
    have htb : tf.traceBackF [(.inl false, 5)] (2 + 1) 5 = some (false, []) := by decide
    rw [chgF_eq tf tfW 2 hc rfl htb]
    simp [eF, tfW]
  · show tfE < tfE + tfE
    have h0 : tfE ≠ 0 := by simp [tfE]
    have ht : tfE ≠ ⊤ := by simp [tfE]
    exact ENNReal.lt_add_right ht h0

/-- The component's non-vacuity (gate convention): at the oracle `tfH`, one query is charged once across the two
windows (`tfOnce`), the event of `tfFixture` holds (`tf_event`) and its evaluated bound is `19/64 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := chgF tf tfW 2 [(.inl false, 5)] (.inr (5, true)) = tfE ∧ tfE < tfW.e false [] true + tfW.e true [] true
  honestAccepts H := (∃ w, ¬ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (tfW.root w)).chainFrom H [] (((tfW.heads w (tfA.run H)).take (tfW.s w)).flatMap
        (oneSteps Bool).items))
    ∧ tfW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (tfW.root w)).chainFrom H [] ((tfW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, tfOnce, tf_event, tf_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
