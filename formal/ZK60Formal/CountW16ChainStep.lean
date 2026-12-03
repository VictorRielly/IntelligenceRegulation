/-
D63, ruling D98, the first rung MILESTONE 10, item 3 (step-local stability on the code's chain): `CountW16Chain.lean`'s
log-reading compositions with the per-position count, under the STEP-LOCAL stability premise of
`FSPathWide.lean`'s `chain_sound_wide_seq_step`.

`fs_code_chain_ever_log_pos` and `fs_code_chain_sound_sched_log_pos` ask that once the chain's first `s` entries are
logged, the schedule's states be frozen on EVERY continuation: a sub-protocol may read the log only at points fixed
before every window. Here the premise is asked only of a logged chain `τ` (at least `s` entries) and of one step after
it, on every prefix (`everSt` reads the states at every step's end): a sub-protocol may read the log at a point the
chain itself fixes inside its window (the first rung's W2 message, read at the W2 root's absorption, before the
positions' squeezes).
* `everSt_congr_prefixes`: `everSt` depends on the schedule only through `allSt` on the prefixes.
* **`fs_code_chain_ever_log_pos_step`**, **`fs_code_chain_sound_sched_log_pos_step`**: the bound
  `q·εmax + Σ_c n_c·ε_c + collBound T D + collBound (T + 1) D`, unchanged, under the step-local premise. The proofs are
  the originals' with `chain_sound_wide_seq_step` and the stability read off prefixes.

Generic (D102): any chain encoding, steps, schedule.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CountW16Chain

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Sound
open scoped ENNReal

/-- **`everSt` reads the schedule only through `allSt` on prefixes.** -/
theorem everSt_congr_prefixes {D : Type} (W : UInt64 → ℕ) (cs cs' : List (CSub D)) (L : List (TItem × D))
    (h : ∀ j, allSt W cs (L.take j) ↔ allSt W cs' (L.take j)) : everSt W cs L ↔ everSt W cs' L := by
  unfold everSt
  have hL : allSt W cs L ↔ allSt W cs' L := by
    have := h L.length
    rwa [List.take_length] at this
  rw [hL]
  refine and_congr Iff.rfl (exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact not_congr (h j)

section LogChainPosStep

variable {D It' : Type} [Fintype D] [Nonempty D] [DecidableEq D] {Q : Type} [Fintype Q] [DecidableEq Q]

theorem fs_code_chain_ever_log_pos_step (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D))
    (sk : List CSk) (hsk : ∀ P, (cs P).map CSub.sk = sk)
    (εmax : ℝ≥0∞) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hframe : ∀ (P : List (Q × D)) (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64)
      (ds : List D), (cs P)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h →
      ds.length = ks.length + 1 → ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (cs P)[k']? = some c' ∧ ¬ subSt W c' τ)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (∀ j, allSt W (cs P) ((τ.map (toTE toT)).take j) ↔ allSt W (cs P') ((τ.map (toTE toT)).take j))
        ∧ ∀ (it : It') (ds : List D) (j : ℕ), allSt W (cs P) (((τ ++ S.ents it ds).map (toTE toT)).take j)
          ↔ allSt W (cs P') (((τ ++ S.ents it ds).map (toTE toT)).take j))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => everSt W (cs ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * εmax + (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  have hE : ∀ P, CodeRbrE W (everSt W (cs P)) (chargeC W sk εmax) := fun P => by
    have h := everSt_rbr_pos W (cs P) _ (allSt_rbr_pos W hW (cs P) εmax (hR P) (hε P) (hframe P))
    rwa [hsk P] at h
  have hround : ∀ (P : List (Q × D)) (τ : List (It' × D)) (it : It'), s ≤ τ.length →
      (∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items) → ¬ everSt W (cs P) (τ.map (toTE toT)) →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | everSt W (cs P) ((τ ++ S.ents it (List.ofFn b)).map (toTE toT))}
        ≤ chargeC W sk εmax (τ.map (toTE toT)) (toT it) :=
    fun P τ it _ h2 h3 => codeRbr_step_pos W toT S hS (hE P) τ it h2 h3
  have hstab' : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (everSt W (cs P) (τ.map (toTE toT)) ↔ everSt W (cs P') (τ.map (toTE toT)))
        ∧ ∀ (it : It') (ds : List D),
          (everSt W (cs P) ((τ ++ S.ents it ds).map (toTE toT))
            ↔ everSt W (cs P') ((τ ++ S.ents it ds).map (toTE toT))) := by
    intro H P P' τ qs hc hs hq hpre hans
    obtain ⟨h1, h2⟩ := hstab H P P' τ qs hc hs hq hpre hans
    exact ⟨everSt_congr_prefixes W _ _ _ h1, fun it ds => everSt_congr_prefixes W _ _ _ (h2 it ds)⟩
  have hhe : ∀ (τ : List (It' × D)) (it : It'), chargeC W sk εmax (τ.map (toTE toT)) (toT it) ≤ εmax :=
    fun τ it => chargeC_le_max W sk εmax (τ.map (toTE toT)) (toT it)
  have hB : ∀ (H : Q → D) (o : α), C.vSumFrom (fun τ it => chargeC W sk εmax (τ.map (toTE toT)) (toT it)) H []
      ((heads o).flatMap S.items) ≤ (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum :=
    fun H o => vSumFrom_chargeC_nil_le C toT W sk εmax H _
  have hmain := chain_sound_wide_seq_step C S (fun P τ => everSt W (cs P) (τ.map (toTE toT))) s
    (fun τ it => chargeC W sk εmax (τ.map (toTE toT)) (toT it)) εmax hhe hround hstab' heads ℓ hℓ
    ((sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum) hB q A hA
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  refine ⟨?_, hH⟩
  rintro ⟨-, j, -, -, h2⟩
  apply h2
  intro k c hc
  have hl : ((C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items)).map (toTE toT)).length ≤ s := by
    rw [List.length_map, ChainEnc.chainFrom_length, List.length_nil, zero_add]
    exact hhd _
  have hc' := hwin _ c (List.mem_of_getElem? hc)
  refine Or.inl ?_
  rw [List.length_take]
  omega

/-- **The knowledge version of L8's scheduled composition with the PER-POSITION count** (D63 lane L20; L16-1's fix):
for the schedule at the run's own log, the probability that SOME sub-protocol enters its window with a false claim
(at a step's end, not released) and yet EVERY sub-protocol is alive at the end is at most
`q·εmax + Σ_c n_c·ε_c + collBound T D + collBound (T + 1) D`, `T = q + ℓ + 1`. -/
theorem fs_code_chain_sound_sched_log_pos_step (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D))
    (sk : List CSk) (hsk : ∀ P, (cs P).map CSub.sk = sk)
    (εmax : ℝ≥0∞) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hframe : ∀ (P : List (Q × D)) (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64)
      (ds : List D), (cs P)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h →
      ds.length = ks.length + 1 → ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (cs P)[k']? = some c' ∧ ¬ subSt W c' τ)
    (C : ChainEnc It' Q D) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    {α : Type} (heads : α → List It') (ℓ : ℕ) (hℓ : ∀ o, ((heads o).flatMap S.items).length ≤ ℓ)
    (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (hhd : ∀ o, (((heads o).take s).flatMap S.items).length ≤ s)
    (hstab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), C.Chain H τ qs →
      s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (∀ j, allSt W (cs P) ((τ.map (toTE toT)).take j) ↔ allSt W (cs P') ((τ.map (toTE toT)).take j))
        ∧ ∀ (it : It') (ds : List D) (j : ℕ), allSt W (cs P) (((τ ++ S.ents it ds).map (toTE toT)).take j)
          ↔ allSt W (cs P') (((τ ++ S.ents it ds).map (toTE toT)).take j))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) :
    prH (fun H => (∃ (k : ℕ) (c : CSub D), (cs ((C.stepRun S heads A).runLog H).2)[k]? = some c
          ∧ c.a ≤ (cChain C toT S H (heads (A.run H))).length
          ∧ tRem W ((cChain C toT S H (heads (A.run H))).take c.a) = some 0
          ∧ ¬ c.St ((cChain C toT S H (heads (A.run H))).take c.a) []
          ∧ ¬ c.rel ((cChain C toT S H (heads (A.run H))).take c.a))
        ∧ allSt W (cs ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q : ℝ≥0∞) * εmax + (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (fs_code_chain_ever_log_pos_step W hW cs sk hsk εmax hR hε hframe C toT S hS heads ℓ hℓ s hwin hhd hstab q A hA)
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  obtain ⟨⟨k, c, hc, ha, hal, hst, hrel⟩, hall⟩ := hH
  refine ⟨hall, c.a, ha, hal, fun h' => ?_⟩
  rcases h' k c hc with h1 | ⟨-, h1⟩ | h1
  · rw [List.length_take, min_eq_left ha] at h1
    omega
  · rw [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at h1
    exact hst h1
  · exact hrel h1

end LogChainPosStep

end ZK60.Exec
