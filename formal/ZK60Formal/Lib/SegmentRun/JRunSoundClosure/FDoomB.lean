/-
Profile J v2 (D109), D105's own-query route (3), option (A) of the reduction lane's FINDING 27: **the first-doom count
at a stage prover `A.bind R` with the prover's `εmax` charged only on the adversary's queries**.

`ZoneCodeWide.chain_sound_wide_seq_L` charges every query of the prover `εmax`. The stage provers run the adversary `A`
and then a replay `R` of the run verifier's transcript; here the computation is `C.stepRun S heads (A.bind R)` (the
heads read off the WHOLE output, the state `St` read at the whole log), and a query after `A` is charged the
PROBABILITY that its step escapes doom (`escP`), only when it is asked fresh with no collision before it. At an
on-chain query (the realized chain's link of item `m`, its chain logged before it: every replayed transcript query and
every verifier query) the weak stability `hstabW` moves that probability to the whole log, so each item is charged at
most once over replay and verifier together (a question is asked fresh once), at most the verifier's escape
probabilities along its chain (`hB`). Queries that are no link (`C.ldec y = none`: Merkle, tag-keyed, block-key and
start queries) cost nothing; off-chain link queries after `A` cost `εmax` each and are counted (`nX`).

* `Whole`, `escP`, `posErrB` (the charge), `posBadB` (the named set: `stepBad`, and after `A` a fresh query with no
  collision before it), **`posBadB_prob_le`**;
* `OnChain`, `OffAt`, `ReplayChain` (every post-adversary link query of `A.bind R` is on the chain), `offFin_of_rc`;
* **`posErrB_sum_le`**: the charges along the run are at most `(qa + nX)·εmax` plus the verifier's escape
  probabilities along its chain read at the whole log;
* **`chain_sound_wide_seq_B`**: `chain_sound_wide_seq_L` at the prover `A.bind R`, bound
  `(qa + nX)·εmax + B + collBound T D + collBound (T + 1) D`, `T = qa + qR + ℓ + 1`: the replay's queries enter only
  the collision terms.

Named premises: `hround` (the step bound `≤ εmax`), `hstabW` (`chain_sound_wide_seq_L`'s weak stability), `hB` (the
verifier's escape probabilities along its chain), `hoff` (at most `nX` off-chain link queries after the adversary; at
`nX = 0` from `ReplayChain`, `offFin_of_rc`). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `FSChain.smallChain` the zero-query adversary of the false claim
`[true]` followed by the empty replay: every premise at `qa = qR = nX = 0`, the event has a member at the oracle `0`,
and the bound evaluates to `5/8 < 1`; failure control: a replay asking an off-chain link breaks `ReplayChain`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ZoneCodeFirst
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB

open ZK60 ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open scoped ENNReal
open Finset

/-! ## 1. The charge and the named set -/

section Charge

variable {It Q D : Type} (C : ChainEnc It Q D)

/-- A chain of whole steps. -/
def Whole (S : Steps It) (τ : List (It × D)) : Prop := ∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items

open Classical in
/-- **The escape probability of a step**: from a doomed chain of whole steps past the header, the probability that
the step `it` takes it out of doom (`0` otherwise). -/
noncomputable def escP [Fintype D] [Nonempty D] (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s : ℕ)
    (P : List (Q × D)) (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  if s ≤ τ.length ∧ Whole S τ ∧ ¬ St P τ then
    (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))}
  else 0

variable [DecidableEq Q] [DecidableEq D]

open Classical in
/-- **The charge at a position**: `εmax` at the adversary's; after it, at a fresh query with no collision before it,
the escape probability of the step it starts at the traced-back chain (`0` otherwise). -/
noncomputable def posErrB [Fintype D] [Nonempty D] (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s ℓ : ℕ) (εmax : ℝ≥0∞) {α : Type} (A : OC Q D α) (P : List (Q × D)) (y : Q) : ℝ≥0∞ :=
  match A.replay P with
  | none => εmax
  | some _ =>
    if y ∈ P.map Prod.fst ∨ ¬ NoCollL P then 0 else
      match C.ldec y with
      | none => 0
      | some p =>
        match C.traceBack P (ℓ + 1) p.1 with
        | none => 0
        | some τ => escP S St s P τ p.2

/-- **The named set**: the step escapes doom; after the adversary, at a fresh query with no collision before it. -/
def posBadB (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) {α : Type} (A : OC Q D α)
    (P : List (Q × D)) (y : Q) (ds : List D) : Prop :=
  C.stepBad S St s ℓ P y ds ∧ (A.replay P ≠ none → y ∉ P.map Prod.fst ∧ NoCollL P)

/-- **The named set has probability at most the charge.** -/
theorem posBadB_prob_le [Fintype D] [Nonempty D] (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s ℓ : ℕ) (εmax : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ εmax)
    {α : Type} (A : OC Q D α) (P : List (Q × D)) (y : Q) :
    (PMF.uniformOfFintype (Fin (C.wdQ S y) → D)).toOuterMeasure {b | posBadB C S St s ℓ A P y (List.ofFn b)}
      ≤ posErrB C S St s ℓ εmax A P y := by
  classical
  have hzero : ∀ (X : ℝ≥0∞) (E : Set (Fin (C.wdQ S y) → D)), (∀ b, b ∉ E) →
      (PMF.uniformOfFintype (Fin (C.wdQ S y) → D)).toOuterMeasure E ≤ X := by
    intro X E hE
    rw [Set.eq_empty_iff_forall_notMem.mpr hE, MeasureTheory.measure_empty]
    exact zero_le
  rcases hr : A.replay P with _ | r
  · have hv : posErrB C S St s ℓ εmax A P y = εmax := by simp [posErrB, hr]
    rw [hv]
    exact (MeasureTheory.measure_mono (fun b hb => hb.1)).trans (C.stepBad_prob_le S St s ℓ εmax hround P y)
  have hrn : A.replay P ≠ none := by rw [hr]; exact Option.some_ne_none r
  by_cases hfc : y ∈ P.map Prod.fst ∨ ¬ NoCollL P
  · refine hzero _ _ (fun b hb => ?_)
    obtain ⟨hf, hn⟩ := hb.2 hrn
    rcases hfc with h | h
    · exact hf h
    · exact h hn
  rcases hy : C.ldec y with _ | ⟨d, it⟩
  · refine hzero _ _ (fun b hb => ?_)
    obtain ⟨⟨d', it', τ', h1, -⟩, -⟩ := hb
    rw [hy] at h1
    cases h1
  rcases htb : C.traceBack P (ℓ + 1) d with _ | τ
  · refine hzero _ _ (fun b hb => ?_)
    obtain ⟨⟨d', it', τ', h1, h2, -⟩, -⟩ := hb
    rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [htb] at h2
    cases h2
  have hv : posErrB C S St s ℓ εmax A P y = escP S St s P τ it := by
    unfold posErrB
    rw [hr]
    dsimp only
    rw [if_neg hfc, hy]
    dsimp only
    rw [htb]
  rw [hv]
  by_cases hc : s ≤ τ.length ∧ Whole S τ ∧ ¬ St P τ
  · have hw : C.wdQ S y = S.wd it := by simp [ChainEnc.wdQ, hy]
    have hsub : {b : Fin (C.wdQ S y) → D | posBadB C S St s ℓ A P y (List.ofFn b)}
        ⊆ {b | St P (τ ++ S.ents it (List.ofFn b))} := by
      rintro b ⟨⟨d', it', τ', h1, h2, -, -, -, h6⟩, -⟩
      rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [htb, Option.some.injEq] at h2
      subst h2
      exact h6
    rw [escP, if_pos hc]
    exact (MeasureTheory.measure_mono hsub).trans
      (le_of_eq (prob_ofFn_congr hw (fun ds => St P (τ ++ S.ents it ds))))
  · refine hzero _ _ (fun b hb => hc ?_)
    obtain ⟨⟨d', it', τ', h1, h2, h3, h4, h5, -⟩, -⟩ := hb
    rw [hy, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [htb, Option.some.injEq] at h2
    subst h2
    exact ⟨h3, h4, h5⟩

end Charge

/-! ## 2. On-chain and off-chain queries after the adversary -/

section Rep

variable {It Q D : Type} (C : ChainEnc It Q D)

/-- **An on-chain link**: the link of item `m` of the realized items `its` at the chain of the first `m` items, that
chain's queries logged in `P`. -/
def OnChain (H : Q → D) (its : List It) (P : List (Q × D)) (y : Q) : Prop :=
  ∃ m it, its[m]? = some it ∧ y = C.link (C.lastD H (C.chainFrom H [] (its.take m))) it
    ∧ ∀ z ∈ [C.start] ++ OC.queries H (C.chainOCFrom (H C.start) [] (its.take m)), z ∈ P.map Prod.fst

/-- **An off-chain link query after the adversary**: position `t` of `A.bind R`'s log, after `A`'s, asks fresh, with
no collision before it, a query decoding as a link that is not an on-chain link of the realized items. -/
def OffAt (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β) (H : Q → D)
    (t : ℕ) : Prop :=
  (A.runLog H).2.length ≤ t ∧ ∃ (y : Q) (e2 : D) (p : D × It), ((A.bind R).runLog H).2[t]? = some (y, e2)
    ∧ y ∉ ((((A.bind R).runLog H).2).take t).map Prod.fst ∧ NoCollL ((((A.bind R).runLog H).2).take t)
    ∧ C.ldec y = some p
    ∧ ¬ OnChain C H ((heads ((A.bind R).run H)).flatMap S.items) ((((A.bind R).runLog H).2).take t) y

/-- **The replay is the chain**: after the adversary, every fresh collision-free link query of `A.bind R` is an
on-chain link (the replay asks the run's transcript links in order). -/
def ReplayChain (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β) : Prop :=
  ∀ H t, ¬ OffAt C S heads A R H t

/-- Under `ReplayChain` no position is off-chain: `hoff` at `nX = 0`. -/
theorem offFin_of_rc (S : Steps It) {α β : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β)
    (h : ReplayChain C S heads A R) (H : Q → D) :
    ∃ F : Finset ℕ, F.card ≤ 0 ∧ ∀ t, OffAt C S heads A R H t → t ∈ F :=
  ⟨∅, le_rfl, fun t ht => absurd ht (h H t)⟩

end Rep

/-! ## 3. The charges along the run -/

section Sum

variable {It Q D : Type} (C : ChainEnc It Q D) [DecidableEq Q] [DecidableEq D] [Fintype D] [Nonempty D]

/-- At most one position of a log asks a given question fresh. -/
theorem fresh_unique (L : List (Q × D)) (y : Q) :
    ∀ t₁ t₂, (∃ e, L[t₁]? = some e ∧ e.1 = y ∧ y ∉ (L.take t₁).map Prod.fst) →
      (∃ e, L[t₂]? = some e ∧ e.1 = y ∧ y ∉ (L.take t₂).map Prod.fst) → t₁ = t₂ := by
  intro t₁ t₂ ⟨e₁, h₁, he₁, hf₁⟩ ⟨e₂, h₂, he₂, hf₂⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply hf₂
    rw [← he₁]
    refine List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨t₁, ?_⟩)
    rw [List.getElem?_take, if_pos hlt, h₁]
  · apply hf₁
    rw [← he₂]
    refine List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨t₂, ?_⟩)
    rw [List.getElem?_take, if_pos hlt, h₂]

/-- **The escape probability is at most `εmax`** under the step bound. -/
theorem escP_le (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s : ℕ) (εmax : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ εmax)
    (P : List (Q × D)) (τ : List (It × D)) (it : It) : escP S St s P τ it ≤ εmax := by
  classical
  unfold escP
  split_ifs with hc
  · exact hround P τ it hc.1 hc.2.1 hc.2.2
  · exact zero_le

/-- **The charge is at most `εmax`** under the step bound. -/
theorem posErrB_le (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) (εmax : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ εmax)
    {α : Type} (A : OC Q D α) (P : List (Q × D)) (y : Q) : posErrB C S St s ℓ εmax A P y ≤ εmax := by
  classical
  unfold posErrB
  rcases A.replay P with _ | r
  · exact le_rfl
  · dsimp only
    split_ifs
    · exact zero_le
    · rcases C.ldec y with _ | p
      · exact zero_le
      · dsimp only
        rcases C.traceBack P (ℓ + 1) p.1 with _ | τ
        · exact zero_le
        · exact escP_le S St s εmax hround P τ p.2

/-- **Two logs agreeing on a chain and its step give the same escape probability.** -/
theorem escP_congr (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s : ℕ) (P P' : List (Q × D))
    (τ : List (It × D)) (it : It) (h1 : St P τ ↔ St P' τ)
    (h2 : ∀ ds : List D, St P (τ ++ S.ents it ds) ↔ St P' (τ ++ S.ents it ds)) :
    escP S St s P τ it = escP S St s P' τ it := by
  classical
  unfold escP
  have hs : {b : Fin (S.wd it) → D | St P (τ ++ S.ents it (List.ofFn b))}
      = {b | St P' (τ ++ S.ents it (List.ofFn b))} := Set.ext (fun b => h2 _)
  rw [hs]
  by_cases hc : s ≤ τ.length ∧ Whole S τ ∧ ¬ St P τ
  · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, fun h => hc.2.2 (h1.mpr h)⟩]
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1, fun h' => h.2.2 (h1.mp h')⟩)]

/-- **The charges along the run** are at most `(qa + nX)·εmax` plus the verifier's escape probabilities along its
chain read at the whole log: `A`'s positions at most `εmax` each; after `A`, an on-chain query of item `m` is charged
item `m`'s escape probability at the whole log (`hstabW`), each item at most once (`fresh_unique`); an off-chain query
at most `εmax`, at most `nX` of them. -/
theorem posErrB_sum_le (S : Steps It) (St : List (Q × D) → List (It × D) → Prop) (s ℓ : ℕ) (εmax : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ εmax)
    (hstabW : ∀ (H : Q → D) (L : List (Q × D)) (t : ℕ) (τ : List (It × D)) (qs : List Q) (it : It) (e2 : D),
      C.Chain H τ qs → s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      (∀ z ∈ qs, z ∈ (L.take t).map Prod.fst) → (∀ e ∈ L, e.2 = H e.1) →
      L[t]? = some (C.link (C.lastD H τ) it, e2) → C.link (C.lastD H τ) it ∉ (L.take t).map Prod.fst →
        (St (L.take t) τ ↔ St L τ) ∧ ∀ ds : List D, (St (L.take t) (τ ++ S.ents it ds) ↔ St L (τ ++ S.ents it ds)))
    {α β : Type} (heads : β → List It) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (A : OC Q D α) (R : α → OC Q D β) (qa : ℕ) (hA : A.Bounded qa) (nX : ℕ) (H : Q → D)
    (hoff : ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt C S heads A R H t → t ∈ F) (T : ℕ) :
    ∑ t ∈ range T, gpos (posErrB C S St s ℓ εmax A) ((C.stepRun S heads (A.bind R)).runLog H).2 t
      ≤ ((qa + nX : ℕ) : ℝ≥0∞) * εmax
        + C.vSumFrom (escP S St s ((C.stepRun S heads (A.bind R)).runLog H).2) H []
          ((heads ((A.bind R).run H)).flatMap S.items) := by
  classical
  obtain ⟨F, hFc, hF⟩ := hoff
  set its := (heads ((A.bind R).run H)).flatMap S.items with hits
  set LA := (A.runLog H).2 with hLA
  set LAR := ((A.bind R).runLog H).2 with hLAR
  set LV := ((C.chainOC its).runLog H).2 with hLV
  set L := ((C.stepRun S heads (A.bind R)).runLog H).2 with hLdef
  set k := LA.length with hk
  set g := gpos (posErrB C S St s ℓ εmax A) L with hg
  have hL : L = LAR ++ LV := by
    rw [hLdef, ChainEnc.stepRun, OC.runLog_bind]
  have hLAR' : LAR = LA ++ ((R (A.run H)).runLog H).2 := by
    rw [hLAR, OC.runLog_bind]
  have hLH : ∀ x ∈ L, x.2 = H x.1 := OC.runLog_answer H _
  have hkq : k ≤ qa := OC.runLog_length_le H A qa hA
  have hkAR : k ≤ LAR.length := by rw [hLAR', List.length_append]; omega
  have hgle : ∀ t, g t ≤ εmax := by
    intro t
    simp only [hg, gpos]
    split
    · exact posErrB_le C S St s ℓ εmax hround A _ _
    · exact zero_le
  -- the adversary's positions
  have hrp : ∀ t, k ≤ t → A.replay (L.take t) = some (A.run H, k) := by
    intro t ht
    have htk : L.take t = LA ++ (L.drop k).take (t - k) := by
      rw [hL, hLAR', List.append_assoc, List.take_append, List.take_of_length_le (by omega), List.drop_left' rfl]
    rw [htk]
    exact OC.replay_runLog_append H A _
  -- the verifier's escape probabilities
  set v : ℕ → ℝ≥0∞ := fun m => C.vPos (escP S St s L) H [] its m with hv
  set Y : ℕ → It → Q := fun m it => C.link (C.lastD H (C.chainFrom H [] (its.take m))) it with hY
  set Fr : ℕ → ℕ → Prop := fun t m =>
    ∃ en, L[t]? = some en ∧ (∃ it, its[m]? = some it ∧ en.1 = Y m it) ∧ en.1 ∉ (L.take t).map Prod.fst with hFr
  -- an on-chain query after the adversary is charged its item's escape probability at the whole log
  have hon : ∀ t en, k ≤ t → L[t]? = some en → en.1 ∉ (L.take t).map Prod.fst → NoCollL (L.take t) →
      OnChain C H its (L.take t) en.1 → g t ≤ ∑ m ∈ range its.length, if Fr t m then v m else 0 := by
    intro t en ht hen hfr hnc hoc
    obtain ⟨m, it, hit, hyl, hq⟩ := hoc
    have hmlt : m < its.length := (List.getElem?_eq_some_iff.mp hit).1
    have hPH : ∀ x ∈ L.take t, x.2 = H x.1 := fun x hx => hLH x (List.mem_of_mem_take hx)
    have hPnc : ∀ a ∈ (L.take t).map Prod.fst, ∀ b ∈ (L.take t).map Prod.fst, a ≠ b → H a ≠ H b := by
      intro a ha b hb hab
      obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
      obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
      rw [← hPH ea hea, ← hPH eb heb]
      exact hnc ea hea eb heb hab
    set ρ := C.chainFrom H [] (its.take m) with hρ
    have hcρ := C.chain_chainFrom H (its.take m) [] [C.start] ChainEnc.Chain.nil
    rw [← hρ] at hcρ
    have hρlen : ρ.length = m := by
      rw [hρ, C.chainFrom_length, List.length_nil, zero_add, List.length_take, min_eq_left hmlt.le]
    have hitsℓ : its.length ≤ ℓ := hℓ _
    have htb := C.traceBack_chain H hPH hPnc hcρ hq (ℓ - ρ.length)
    rw [show ρ.length + 1 + (ℓ - ρ.length) = ℓ + 1 by omega] at htb
    have hcharge : g t = escP S St s (L.take t) ρ it := by
      simp only [hg, gpos, hen]
      unfold posErrB
      rw [hrp t ht]
      dsimp only
      rw [if_neg (by rintro (h | h); exacts [hfr h, h hnc]), hyl, C.ldec_link]
      dsimp only
      rw [htb]
    rw [hcharge]
    by_cases hcon : s ≤ ρ.length ∧ Whole S ρ
    · have ht' : L[t]? = some (C.link (C.lastD H ρ) it, en.2) := by rw [hen, ← hyl]
      have hst := hstabW H L t ρ _ it en.2 hcρ hcon.1 hcon.2 hq hLH ht' (by rw [← hyl]; exact hfr)
      rw [escP_congr S St s (L.take t) L ρ it hst.1 hst.2]
      have hfm : Fr t m := ⟨en, hen, ⟨it, hit, hyl⟩, hfr⟩
      have hvm : v m = escP S St s L ρ it := by simp [hv, ChainEnc.vPos, hit, hρ]
      rw [← hvm]
      have h1 : (if Fr t m then v m else 0) = v m := if_pos hfm
      rw [← h1]
      exact Finset.single_le_sum (f := fun m => if Fr t m then v m else 0) (fun _ _ => zero_le)
        (mem_range.mpr hmlt)
    · have h0 : escP S St s (L.take t) ρ it = 0 := by
        unfold escP
        rw [if_neg (fun h => hcon ⟨h.1, h.2.1⟩)]
      rw [h0]
      exact zero_le
  -- every position after the adversary
  have hA2 : ∀ t, k ≤ t → g t ≤ (∑ m ∈ range its.length, if Fr t m then v m else 0) + if t ∈ F then εmax else 0 := by
    intro t ht
    rcases Option.eq_none_or_eq_some (L[t]?) with hen | ⟨en, hen⟩
    · have : g t = 0 := by simp only [hg, gpos, hen]
      rw [this]
      exact zero_le
    by_cases hfc : en.1 ∈ (L.take t).map Prod.fst ∨ ¬ NoCollL (L.take t)
    · have : g t = 0 := by
        simp only [hg, gpos, hen]
        unfold posErrB
        rw [hrp t ht]
        dsimp only
        rw [if_pos hfc]
      rw [this]
      exact zero_le
    have hfr : en.1 ∉ (L.take t).map Prod.fst := fun h => hfc (Or.inl h)
    have hnc : NoCollL (L.take t) := by
      by_contra h
      exact hfc (Or.inr h)
    rcases hp : C.ldec en.1 with _ | p
    · have : g t = 0 := by
        simp only [hg, gpos, hen]
        unfold posErrB
        rw [hrp t ht]
        dsimp only
        rw [if_neg hfc, hp]
      rw [this]
      exact zero_le
    by_cases hoc : OnChain C H its (L.take t) en.1
    · exact (hon t en ht hen hfr hnc hoc).trans le_self_add
    · -- off the chain: in the replay (the verifier's queries are on the chain)
      by_cases htR : t < LAR.length
      · have hLt : L.take t = LAR.take t := by
          rw [hL, List.take_append_of_le_length htR.le]
        have hget : LAR[t]? = some en := by
          rw [← hen, hL, List.getElem?_append_left htR]
        have hoffA : OffAt C S heads A R H t := by
          refine ⟨ht, en.1, en.2, p, by rw [hget], ?_, ?_, hp, ?_⟩
          · rw [← hLAR, ← hLt]; exact hfr
          · rw [← hLAR, ← hLt]; exact hnc
          · rw [← hLAR, ← hLt]; exact hoc
        rw [if_pos (hF t hoffA)]
        exact (hgle t).trans le_add_self
      · exfalso
        apply hoc
        have hj : LV[t - LAR.length]? = some en := by
          rw [← hen, hL, List.getElem?_append_right (by omega)]
        have hlenV : LV.length = its.length + 1 := C.chainOC_runLog_length H its
        have hjlt : t - LAR.length < LV.length := (List.getElem?_eq_some_iff.mp hj).1
        obtain ⟨m, hm⟩ : ∃ m, t - LAR.length = m + 1 := by
          rcases hj0 : t - LAR.length with _ | m
          · exfalso
            have h0 : (LV[0]?).map Prod.fst = some C.start := C.chainOC_runLog_zero H its
            rw [← hj0, hj, Option.map_some, Option.some.injEq] at h0
            rw [h0, C.ldec_start] at hp
            cases hp
          · exact ⟨m, rfl⟩
        have hmlt : m < its.length := by omega
        have hq := C.chainOC_runLog_succ H its m hmlt
        rw [← hLV, ← hm, hj, Option.map_some, Option.some.injEq] at hq
        refine ⟨m, its[m], List.getElem?_eq_getElem hmlt, hq, fun z hz => ?_⟩
        have h1 : z ∈ ((LV.take (m + 1)).map Prod.fst) := by
          rw [C.chainOC_runLog_take_fst H its m hmlt]
          simpa using hz
        have htake : L.take t = LAR ++ LV.take (m + 1) := by
          rw [hL, List.take_append, List.take_of_length_le (by omega), ← hm]
        rw [htake, List.map_append]
        exact List.mem_append_right _ h1
  -- the sum
  have hsplit := Finset.sum_filter_add_sum_filter_not (range T) (fun t => t < k) g
  rw [← hsplit]
  have hX : ∑ t ∈ (range T).filter (fun t => ¬ t < k), (if t ∈ F then εmax else 0) ≤ (nX : ℝ≥0∞) * εmax := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    have : (((range T).filter (fun t => ¬ t < k)).filter (fun t => t ∈ F)).card ≤ F.card :=
      Finset.card_le_card (fun t ht => (Finset.mem_filter.mp ht).2)
    exact_mod_cast this.trans hFc
  have hV : ∑ t ∈ (range T).filter (fun t => ¬ t < k), ∑ m ∈ range its.length, (if Fr t m then v m else 0)
      ≤ C.vSumFrom (escP S St s L) H [] its := by
    calc ∑ t ∈ (range T).filter (fun t => ¬ t < k), ∑ m ∈ range its.length, (if Fr t m then v m else 0)
        = ∑ m ∈ range its.length, ∑ t ∈ (range T).filter (fun t => ¬ t < k), (if Fr t m then v m else 0) :=
          Finset.sum_comm
      _ ≤ ∑ m ∈ range its.length, v m := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hc : (((range T).filter (fun t => ¬ t < k)).filter (fun t => Fr t m)).card ≤ 1 := by
            refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
            obtain ⟨ea, hea, ⟨ita, hita, hya⟩, hfa⟩ := (Finset.mem_filter.mp ha).2
            obtain ⟨eb, heb, ⟨itb, hitb, hyb⟩, hfb⟩ := (Finset.mem_filter.mp hb).2
            rw [hita, Option.some.injEq] at hitb
            subst hitb
            exact fresh_unique L (Y m ita) a b ⟨ea, hea, hya, hya ▸ hfa⟩ ⟨eb, heb, hyb, hyb ▸ hfb⟩
          calc ((((range T).filter (fun t => ¬ t < k)).filter (fun t => Fr t m)).card : ℝ≥0∞) * v m
              ≤ 1 * v m := mul_le_mul' (by exact_mod_cast hc) le_rfl
            _ = v m := one_mul _
      _ = C.vSumFrom (escP S St s L) H [] its := C.vSumFrom_eq_sum (escP S St s L) H [] its its.length le_rfl
  calc ∑ t ∈ (range T).filter (fun t => t < k), g t + ∑ t ∈ (range T).filter (fun t => ¬ t < k), g t
      ≤ (qa : ℝ≥0∞) * εmax + ((nX : ℝ≥0∞) * εmax + C.vSumFrom (escP S St s L) H [] its) := by
        refine add_le_add ?_ ?_
        · calc ∑ t ∈ (range T).filter (fun t => t < k), g t
              ≤ ∑ _t ∈ (range T).filter (fun t => t < k), εmax := Finset.sum_le_sum (fun t _ => hgle t)
            _ = (((range T).filter (fun t => t < k)).card : ℝ≥0∞) * εmax := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (qa : ℝ≥0∞) * εmax := by
                refine mul_le_mul' ?_ le_rfl
                have hc : ((range T).filter (fun t => t < k)).card ≤ k := by
                  calc ((range T).filter (fun t => t < k)).card ≤ (range k).card :=
                        Finset.card_le_card (fun t ht => mem_range.mpr (Finset.mem_filter.mp ht).2)
                    _ = k := Finset.card_range k
                exact_mod_cast hc.trans hkq
        · calc ∑ t ∈ (range T).filter (fun t => ¬ t < k), g t
              ≤ ∑ t ∈ (range T).filter (fun t => ¬ t < k),
                  ((∑ m ∈ range its.length, if Fr t m then v m else 0) + if t ∈ F then εmax else 0) :=
                Finset.sum_le_sum (fun t ht => hA2 t (by have := (Finset.mem_filter.mp ht).2; omega))
            _ = (∑ t ∈ (range T).filter (fun t => ¬ t < k), ∑ m ∈ range its.length, if Fr t m then v m else 0)
                + ∑ t ∈ (range T).filter (fun t => ¬ t < k), (if t ∈ F then εmax else 0) :=
                Finset.sum_add_distrib
            _ ≤ C.vSumFrom (escP S St s L) H [] its + (nX : ℝ≥0∞) * εmax := add_le_add hV hX
            _ = (nX : ℝ≥0∞) * εmax + C.vSumFrom (escP S St s L) H [] its := add_comm _ _
    _ = ((qa + nX : ℕ) : ℝ≥0∞) * εmax + C.vSumFrom (escP S St s L) H [] its := by
        rw [Nat.cast_add, add_mul, add_assoc]

end Sum

/-! ## 4. The count -/

section SoundSeqB

variable {It Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness on the code's chain at the prover `A.bind R`, the prover's `εmax` charged on `A`'s queries
only** (`chain_sound_wide_seq_L` with the replay's queries charged as the verifier's). The state `St` reads the log;
from a doomed chain of whole steps past the header a step escapes with probability at most `εmax` (`hround`); the weak
stability `hstabW` of `chain_sound_wide_seq_L`; the verifier's escape probabilities along its chain at the whole log
are at most `B` (`hB`); the adversary makes at most `qa` queries, the replay at most `qR`, the verifier at most `ℓ`
items; at most `nX` off-chain link queries after the adversary (`hoff`). The probability that the chain of the first
`s` heads is doomed while the whole chain is not is at most `(qa + nX)·εmax + B + collBound T D + collBound (T + 1) D`,
`T = qa + qR + ℓ + 1`. -/
theorem chain_sound_wide_seq_B (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
    (s : ℕ) (εmax : ℝ≥0∞)
    (hround : ∀ P τ it, s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) → ¬ St P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | St P (τ ++ S.ents it (List.ofFn b))} ≤ εmax)
    (hstabW : ∀ (H : Q → D) (L : List (Q × D)) (t : ℕ) (τ : List (It × D)) (qs : List Q) (it : It) (e2 : D),
      C.Chain H τ qs → s ≤ τ.length → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      (∀ z ∈ qs, z ∈ (L.take t).map Prod.fst) → (∀ e ∈ L, e.2 = H e.1) →
      L[t]? = some (C.link (C.lastD H τ) it, e2) → C.link (C.lastD H τ) it ∉ (L.take t).map Prod.fst →
        (St (L.take t) τ ↔ St L τ) ∧ ∀ ds : List D, (St (L.take t) (τ ++ S.ents it ds) ↔ St L (τ ++ S.ents it ds)))
    {α β : Type} (heads : β → List It) (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (A : OC Q D α) (R : α → OC Q D β) (B : ℝ≥0∞)
    (hB : ∀ H : Q → D, C.vSumFrom (escP S St s ((C.stepRun S heads (A.bind R)).runLog H).2) H []
      ((heads ((A.bind R).run H)).flatMap S.items) ≤ B)
    (qa : ℕ) (hA : A.Bounded qa) (qR : ℕ) (hRb : ∀ a, (R a).Bounded qR) (nX : ℕ)
    (hoff : ∀ H : Q → D, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt C S heads A R H t → t ∈ F) :
    prH (fun H => ¬ St ((C.stepRun S heads (A.bind R)).runLog H).2
          (C.chainFrom H [] (((heads ((A.bind R).run H)).take s).flatMap S.items))
        ∧ St ((C.stepRun S heads (A.bind R)).runLog H).2
          (C.chainFrom H [] ((heads ((A.bind R).run H)).flatMap S.items)))
      ≤ ((qa + nX : ℕ) : ℝ≥0∞) * εmax + B + collBound (qa + qR + ℓ + 1) D + collBound (qa + qR + ℓ + 1 + 1) D := by
  classical
  set T := qa + qR + ℓ + 1 with hT
  set A' := A.bind R with hA'def
  set Cm := C.stepRun S heads A' with hCmdef
  have hA' : A'.Bounded (qa + qR) := hA.bind hRb
  have hCm : Cm.Bounded T :=
    (hA'.bind (fun o => (C.chainOC_bounded ((heads o).flatMap S.items)).mono
      (show ((heads o).flatMap S.items).length + 1 ≤ ℓ + 1 by have := hℓ o; omega))).mono (by omega)
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdQ S) (C.nxQ S) (C.widePts_injective S)
    (posBadB C S St s ℓ A) (posErrB C S St s ℓ εmax A)
    (fun P y => posBadB_prob_le C S St s ℓ εmax hround A P y) (((qa + nX : ℕ) : ℝ≥0∞) * εmax + B)
    (fun H => (posErrB_sum_le C S St s ℓ εmax hround hstabW heads hℓ A R qa hA nX H (hoff H) T).trans
      (add_le_add le_rfl (hB H)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.chainTargets (fun t => t + 1) (fun P y => C.chainTargets_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A'.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A'.run H)).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdQ S) (C.nxQ S) (posBadB C S St s ℓ A) H (Cm.runLog H).2}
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
    set hds := heads (A'.run H) with hhds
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
      have h1 := hℓ (A'.run H)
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
    have hNC : NoCollL (L.take t) := by
      intro a ha b hb hab
      rw [hPL a ha, hPL b hb]
      exact hPnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
    have hord : ∀ z ∈ qs', z ∈ (L.take t).map Prod.fst := C.chain_ordered H hL hg hc' hq'L it ht rfl
    have hwd : C.wdQ S y = S.wd it := C.wdQ_link S _ it
    have hnx : C.nxQ S y = C.stepNx S it := C.nxQ_link S _ it
    have htb := C.traceBack_chain H hPL hPnc hc' hord (ℓ - τ'.length)
    rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
    refine ⟨t, (y, e2), ht, hfirst, ?_, ⟨?_, fun _ => ⟨hfirst, hNC⟩⟩⟩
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
      have hwh : ∃ hs : List It, τ'.map Prod.fst = hs.flatMap S.items :=
        ⟨hds.take s ++ pre, by rw [hτ'0, C.chainFrom_nil_map_fst]⟩
      have hstW := hstabW H L t τ' qs' it e2 hc' hs_le hwh hord hL ht hfirst
      have hst1 := hstW.1
      have hvals : List.ofFn (wideVals H y (C.nxQ S y) (C.wdQ S y))
          = (List.range (S.wd it)).map (wideValsN H y (C.stepNx S it)) := by
        rw [ofFn_wideVals, hwd, hnx]
      have hst2 := hstW.2 (List.ofFn (wideVals H y (C.nxQ S y) (C.wdQ S y)))
      rw [C.chainFrom_step] at hs'
      refine ⟨C.lastD H τ', it, τ', C.ldec_link _ _, htb, hs_le, hwh, fun h => hns' (hst1.mp h), hst2.mpr ?_⟩
      rw [hvals]
      exact hs'
  calc prH (fun H => ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A'.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A'.run H)).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdQ S) (C.nxQ S) (posBadB C S St s ℓ A) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.chainTargets (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdQ S) (C.nxQ S) (posBadB C S St s ℓ A) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.chainTargets (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end SoundSeqB

/-! ## 5. Non-vacuity -/

section Fix

open ZK60.Lib.FSChain
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (jsf_event jsf_bound_lt_one)

/-- The empty replay: it returns the adversary's output and asks nothing. -/
def fxRep : List Bool → OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) := fun o => .ret o

/-- A replay asking an off-chain link (item `false` at digest `3`) before returning. -/
def fxRBad : List Bool → OC (Option (Fin 8 × Bool)) (Fin 8) (List Bool) := fun o => .ask (some (3, false)) fun _ => .ret o

/-- The empty replay is the chain: no position after the adversary. -/
theorem fx_rc : ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRep := by
  rintro H t ⟨-, y, e2, p, hy, -⟩
  have hlog : ((zeroProver.bind fxRep).runLog H).2 = [] := rfl
  rw [hlog] at hy
  simp at hy

/-- **Failure control**: a replay asking an off-chain link is not the chain. -/
theorem fx_rc_fail : ¬ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRBad := by
  intro h
  apply h zeroOracle 0
  have hlog : ((zeroProver.bind fxRBad).runLog zeroOracle).2 = [(some (3, false), 0)] := rfl
  have hits : (smallHeads ((zeroProver.bind fxRBad).run zeroOracle)).flatMap (oneSteps Bool).items = [true] := rfl
  refine ⟨le_rfl, some (3, false), 0, (3, false), by rw [hlog]; rfl, by rw [hlog]; simp, ?_, rfl, ?_⟩
  · rw [hlog]
    intro a ha
    simp at ha
  · rw [hits]
    rintro ⟨m, it, hit, hy, -⟩
    have hit' : it = false := by
      have := congrArg (fun z => (z.map Prod.snd)) hy
      simpa [smallChain] using this.symm
    subst hit'
    rcases m with _ | m <;> simp at hit

/-- The verifier's escape probabilities on `smallChain`: at most one item at `1/8`. -/
theorem fx_hB (H : Option (Fin 8 × Bool) → Fin 8) :
    smallChain.vSumFrom (escP (oneSteps Bool) smallSt 0
      ((smallChain.stepRun (oneSteps Bool) smallHeads (zeroProver.bind fxRep)).runLog H).2) H []
      ((smallHeads ((zeroProver.bind fxRep).run H)).flatMap (oneSteps Bool).items) ≤ smallErr := by
  refine (ZK60.Exec.vSumFrom_le_along smallChain _ (fun _ _ => smallErr) H [] _
    (fun j _ => escP_le (oneSteps Bool) smallSt 0 smallErr (fun P τ it _ _ hns => small_round P τ it hns)
      _ _ _)).trans ((vSumFrom_const_le smallChain smallErr H [] _).trans ?_)
  calc (((smallHeads ((zeroProver.bind fxRep).run H)).flatMap (oneSteps Bool).items).length : ℝ≥0∞) * smallErr
      ≤ ((1 : ℕ) : ℝ≥0∞) * smallErr := mul_le_mul' (by exact_mod_cast smallIts_length _) le_rfl
    _ = smallErr := by rw [Nat.cast_one, one_mul]

/-- **`chain_sound_wide_seq_B` on the false claim**: the zero-query adversary outputs `[true]`, the empty replay,
`s = 0`, `ℓ = 1`, `qa = qR = nX = 0`; every premise discharged. -/
theorem fxFixture :
    prH (fun H => ¬ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads (zeroProver.bind fxRep)).runLog H).2
          (smallChain.chainFrom H [] (((smallHeads ((zeroProver.bind fxRep).run H)).take 0).flatMap
            (oneSteps Bool).items))
        ∧ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads (zeroProver.bind fxRep)).runLog H).2
          (smallChain.chainFrom H [] ((smallHeads ((zeroProver.bind fxRep).run H)).flatMap (oneSteps Bool).items)))
      ≤ ((0 + 0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 0 + 1 + 1) (Fin 8)
        + collBound (0 + 0 + 1 + 1 + 1) (Fin 8) :=
  chain_sound_wide_seq_B smallChain (oneSteps Bool) smallSt 0 smallErr
    (fun P τ it _ _ hns => small_round P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩) smallHeads 1 smallIts_length
    zeroProver fxRep smallErr fx_hB 0 trivial 0 (fun _ => trivial) 0
    (offFin_of_rc smallChain (oneSteps Bool) smallHeads zeroProver fxRep fx_rc)

/-- The component's non-vacuity (gate convention): at the oracle `0`, the empty replay is the chain (`hoff` at
`nX = 0`) while a replay asking an off-chain link is not (failure control); the event of `fxFixture` holds and its
evaluated bound is `5/8 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises _ := ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRep
    ∧ ¬ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRBad
  honestAccepts H := (¬ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads (zeroProver.bind fxRep)).runLog H).2
          (smallChain.chainFrom H [] (((smallHeads ((zeroProver.bind fxRep).run H)).take 0).flatMap
            (oneSteps Bool).items))
        ∧ smallSt ((smallChain.stepRun (oneSteps Bool) smallHeads (zeroProver.bind fxRep)).runLog H).2
          (smallChain.chainFrom H [] ((smallHeads ((zeroProver.bind fxRep).run H)).flatMap (oneSteps Bool).items)))
    ∧ ((0 + 0 : ℕ) : ℝ≥0∞) * smallErr + smallErr + collBound (0 + 0 + 1 + 1) (Fin 8)
        + collBound (0 + 0 + 1 + 1 + 1) (Fin 8) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, ⟨fx_rc, fx_rc_fail⟩, jsf_event, jsf_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB
