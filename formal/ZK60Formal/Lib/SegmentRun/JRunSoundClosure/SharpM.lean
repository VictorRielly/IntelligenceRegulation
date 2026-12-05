/-
D102 step 7, lane J7 closure, session 14 (Neon 05:16:00Z finding 1 option (a), approved 05:38:00Z), item 2: **the
sharp twins of `M`'s chain bound**, from `SharpFS.chain_sound_wide_seq_sharpS` (originals untouched).

* `fs_code_chain_ever_log_posS`, `fs_code_chain_sound_sched_log_posS` (`CountW16Chain`'s per-position composition),
  `mask_knowledge_chain_posS` (`OpenKnowChain`), `evMJ_boundS` (`JBlockM.evMJ_bound` on J's chain), `jM_boundHS`
  (`BridgeH.BlkM.jM_boundH`, the form the endpoint uses): each with the extra `(q' : ℕ)` and `hlong` (the prover log's
  `LongAt` positions, at J's chain encoding, window start `hdrLen + 8` and `2^20` items, lie in a set of at most `q'`
  positions), and `q'` in place of `q` in the prover term; the collision and extraction terms keep `q`.
* `jMEpsS k S q q'`: `jMEps` with `q'·maskEps` as its first term; `jMEpsS_self` (`q' = q` gives `jMEps`), so with
  `SharpFS.hlong_of_bounded` the twins are never weaker than the originals.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 7` the twin's term equals the original's (`jMEpsS_self`) and
`hlong` holds at `q' = q` for every `q`-bounded prover; failure fixture `jsm_fix`: the prover term at `q' = 1` exceeds
the one at `q' = 0` (`maskEps ≥ 2^-107 > 0`, `Budget97.jcMask_lb`), so `q'` is not inert.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpFS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Budget97
import ZK60Formal.OpenKnowChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SharpM

open ZK60.Sound
open ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The per-position composition, sharp -/

section LogChainPosS

variable {D It' : Type} [Fintype D] [Nonempty D] [DecidableEq D] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **`CountW16Chain.fs_code_chain_ever_log_pos` with the sharper count**: the prover charged `q'·εmax` under
`hlong` (`SharpFS.chain_sound_wide_seq_sharpS`). -/
theorem fs_code_chain_ever_log_posS (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D))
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
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D),
          allSt W (cs P) (τ.map (toTE toT) ++ ext) ↔ allSt W (cs P') (τ.map (toTE toT) ++ ext))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ H : Q → D, ∃ Tq : Finset ℕ, Tq.card ≤ q' ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq) :
    prH (fun H => everSt W (cs ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q' : ℝ≥0∞) * εmax + (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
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
  have hstab' : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q) (ext : List (It' × D)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (everSt W (cs P) ((τ ++ ext).map (toTE toT)) ↔ everSt W (cs P') ((τ ++ ext).map (toTE toT))) := by
    intro H P P' τ qs ext hc hs hq hpre hans
    obtain ⟨qs₀, hc₀, hq₀⟩ := chain_take C H hc s hs
    have hl0 : (τ.take s).length = s := by
      rw [List.length_take]
      omega
    have hsplit : (τ ++ ext).map (toTE toT) = (τ.take s).map (toTE toT) ++ ((τ.drop s ++ ext).map (toTE toT)) := by
      rw [← List.map_append, ← List.append_assoc, List.take_append_drop]
    rw [hsplit]
    exact everSt_congr_pre W (cs P) (cs P') s _ (by rw [List.length_map, hl0]) (hwin P) (hwin P')
      (hstab H P P' (τ.take s) qs₀ hc₀ hl0 (fun y hy => hq y (hq₀ y hy)) hpre hans) _
  have hhe : ∀ (τ : List (It' × D)) (it : It'), chargeC W sk εmax (τ.map (toTE toT)) (toT it) ≤ εmax :=
    fun τ it => chargeC_le_max W sk εmax (τ.map (toTE toT)) (toT it)
  have hB : ∀ (H : Q → D) (o : α), C.vSumFrom (fun τ it => chargeC W sk εmax (τ.map (toTE toT)) (toT it)) H []
      ((heads o).flatMap S.items) ≤ (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum :=
    fun H o => vSumFrom_chargeC_nil_le C toT W sk εmax H _
  have hmain := chain_sound_wide_seq_sharpS C S (fun P τ => everSt W (cs P) (τ.map (toTE toT))) s
    (fun τ it => chargeC W sk εmax (τ.map (toTE toT)) (toT it)) εmax hhe hround hstab' heads ℓ hℓ
    ((sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum) hB q A hA q' hlong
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

/-- **`CountW16Chain.fs_code_chain_sound_sched_log_pos` with the sharper count** (`q'·εmax` under `hlong`). -/
theorem fs_code_chain_sound_sched_log_posS (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D))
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
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D),
          allSt W (cs P) (τ.map (toTE toT) ++ ext) ↔ allSt W (cs P') (τ.map (toTE toT) ++ ext))
    (q : ℕ) (A : OC Q D α) (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ H : Q → D, ∃ Tq : Finset ℕ, Tq.card ≤ q' ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq) :
    prH (fun H => (∃ (k : ℕ) (c : CSub D), (cs ((C.stepRun S heads A).runLog H).2)[k]? = some c
          ∧ c.a ≤ (cChain C toT S H (heads (A.run H))).length
          ∧ tRem W ((cChain C toT S H (heads (A.run H))).take c.a) = some 0
          ∧ ¬ c.St ((cChain C toT S H (heads (A.run H))).take c.a) []
          ∧ ¬ c.rel ((cChain C toT S H (heads (A.run H))).take c.a))
        ∧ allSt W (cs ((C.stepRun S heads A).runLog H).2) (cChain C toT S H (heads (A.run H))))
      ≤ (q' : ℝ≥0∞) * εmax + (sk.map (fun k => (k.R.n : ℝ≥0∞) * k.ε)).sum
        + collBound (q + ℓ + 1) D + collBound (q + ℓ + 1 + 1) D := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (fs_code_chain_ever_log_posS W hW cs sk hsk εmax hR hε hframe C toT S hS heads ℓ hℓ s hwin hhd hstab q A hA
      q' hlong)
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


end LogChainPosS

/-! ## 2. `M`'s rounds, sharp -/

section MaskPosS

open Code

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)

/-- **`OpenKnowChain.mask_knowledge_chain_pos` with the sharper count**: `q'·maskEps + 3·maskEps + coll`, the
collision terms at the full budget `q`. -/
theorem mask_knowledge_chain_posS (eF : ZMod gP × ZMod gP ≃ K) (dom : Fin (2 ^ 12) ↪ K) {ω : K}
    (hω : IsPrimitiveRoot ω 512) {σ κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {k : ℕ} (hk : 0 < k) (S : ℕ)
    (a : ℕ) {L : ℕ} (Dm : List (QB L × Dig) → List (TItem × Dig) → MData K (Fin (2 ^ 12)) σ κ k 512)
    (eR : κ ≃ Fin (2 * S + 2)) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) {It' : Type} (C : ChainEnc It' (QB L) Dig)
    (toT : It' → TItem) (St : Steps It') (hS : StepsOK W toT St) {α : Type} (heads : α → List It') (ℓ : ℕ)
    (hℓ : ∀ o, ((heads o).flatMap St.items).length ≤ ℓ) (s : ℕ) (hsa : s < a)
    (hhd : ∀ o, (((heads o).take s).flatMap St.items).length ≤ s) (q : ℕ) (A : OC (QB L) Dig α) (hA : A.Bounded q)
    (q' : ℕ) (hlong : ∀ H : QB L → Dig, ∃ Tq : Finset ℕ, Tq.card ≤ q'
      ∧ ∀ t, LongAt C s ℓ (A.runLog H).2 t → t ∈ Tq)
    (hstab : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It' × Dig)) (qs : List (QB L)),
      C.Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × Dig), Dm (proverLog A P) ((τ.map (toTE toT) ++ ext).take a)
          = Dm (proverLog A P') ((τ.map (toTE toT) ++ ext).take a)) :
    prH (fun H => (a ≤ (cChain C toT St H (heads (A.run H))).length
          ∧ tRem W ((cChain C toT St H (heads (A.run H))).take a) = some 0
          ∧ ¬ MGood dom ω 1 1024 1023
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).wt
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).val
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).Ub
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).u
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).La
              (Dm (A.runLog H).2 ((cChain C toT St H (heads (A.run H))).take a)).Lb)
        ∧ subSt W (maskCSubX U eF dom ω S a (Dm (A.runLog H).2) eR (fun _ => False))
            (cChain C toT St H (heads (A.run H))))
      ≤ (q' : ℝ≥0∞) * maskEps (K := K) k S + 3 * maskEps (K := K) k S + collBound (q + ℓ + 1) Dig
        + collBound (q + ℓ + 1 + 1) Dig := by
  have hfull : ∀ H, proverLog A ((C.stepRun St heads A).runLog H).2 = (A.runLog H).2 := fun H => by
    rw [ChainEnc.stepRun, OC.runLog_bind]
    exact proverLog_runLog A H _
  have hmem : ∀ P c, c ∈ maskCsAt U eF dom ω S a Dm eR A P →
      c = maskCSubX U eF dom ω S a (Dm (proverLog A P)) eR (fun _ => False) := by
    intro P c hc
    exact List.mem_singleton.mp hc
  have hmain := fs_code_chain_sound_sched_log_posS W hW (maskCsAt U eF dom ω S a Dm eR A)
    [(maskCSubX U eF dom ω S a (Dm []) eR (fun _ => False)).sk] (fun _ => rfl) (maskEps (K := K) k S)
    (fun P c hc => by
      rw [hmem P c hc]
      exact maskCSubX_rbr U eF dom hω hk S a _ eR _)
    (fun P c hc => by
      rw [hmem P c hc]
      exact le_rfl)
    (fun P k' c τ h ks ds hc _ _ _ _ hrel => by
      have hc' := hmem P c (List.mem_of_getElem? hc)
      rw [hc'] at hrel
      exact absurd hrel id)
    C toT St hS heads ℓ hℓ s
    (fun P c hc => by
      rw [hmem P c hc]
      exact hsa) hhd
    (fun H P P' τ qs hc hl hq hpre hans ext => by
      rw [maskCsAt, maskCsAt, allSt_singleton, allSt_singleton]
      refine subSt_congr W _ _ _ rfl rfl Iff.rfl ?_
      have he := hstab H P P' τ qs hc hl hq hpre hans ext
      simp only [maskCSubX, toCSub, he]) q A hA q' hlong
  have hcharge : ([(maskCSubX U eF dom ω S a (Dm []) eR (fun _ => False)).sk].map
      (fun k' => (k'.R.n : ℝ≥0∞) * k'.ε)).sum = 3 * maskEps (K := K) k S := by
    simp [CSub.sk, maskCSubX, toCSub, maskRounds]
  rw [hcharge] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro H hH
  rw [Set.mem_ofPred_eq] at hH ⊢
  rw [maskCsAt, hfull H, allSt_singleton]
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hH
  exact ⟨⟨0, _, rfl, h1, h2, h3, id⟩, h4⟩


end MaskPosS

/-! ## 3. `M` on J's chain, sharp -/

section JS

open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`JBlockM.evMJ_bound` with the sharper count**: `q'·maskEps + 3·maskEps + coll` under `hlong` for the prover on
J's chain. -/
theorem evMJ_boundS (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type}
    {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) (hk : 0 < J.P.nFunctionals) (q : ℕ) (A : OC (QB L) Dig JOut)
    (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ G : QB L → Dig, ∃ Tq : Finset ℕ, Tq.card ≤ q'
      ∧ ∀ t, LongAt (chainEncB key domain hs L hL) (pr.hdrLen + 8) (2 ^ 20) (A.runLog G).2 t → t ∈ Tq) :
    prH (EvMJ U hbij pr L h64 key domain hs hL A)
      ≤ (q' : ℝ≥0∞) * maskEps (K := K) J.P.nFunctionals pr.S + 3 * maskEps (K := K) J.P.nFunctionals pr.S
        + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig :=
  mask_knowledge_chain_posS U (Equiv.ofBijective _ hbij) Link.mEtaE Link.mOmega_prim hk pr.S pr.aM
    (DmJ U pr L h64 key domain hs hL) (Equiv.refl _) pr.W pr.W_pos (chainEncB key domain hs L hL)
    (fun it : ItB L => it.1) (stBJ pr L) (stepsB_ok L pr.W pr.W_pos pr.W_le) (headsJ pr L) (2 ^ 20)
    (headsJ_len pr L hL64) (pr.hdrLen + 8) (by unfold JMProf.aM; omega) (headsJ_hd pr L hL64) q A hA q' hlong
    (fun G Pl Pl' τ qs hc hl hq hpre _ ext => by
      unfold DmJ
      rw [colsMJ_stable pr L h64 key domain hs hL G τ qs hc hl Pl Pl' hq hpre A ext pr.aM
        (by unfold JMProf.aM; omega)])

/-- **`M`'s term on J, sharp**: `jMEps` with the prover term `q'·maskEps`; the collision and extraction terms keep
the full budget `q`. -/
noncomputable def jMEpsS (k S q q' : ℕ) : ℝ≥0∞ :=
  (q' : ℝ≥0∞) * maskEps (K := K) k S + 3 * maskEps (K := K) k S
    + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig
    + (collBound (q + 256 * (12 + 2)) Dig
      + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
        / Fintype.card Dig)

/-- At `q' = q` the sharp term is the original. -/
theorem jMEpsS_self (k S q : ℕ) : jMEpsS (K := K) k S q q = jMEps (K := K) k S q := rfl

/-- **`BridgeH.BlkM.jM_boundH` with the sharper count**: `≤ jMEpsS … q q'` under `hlong` for block `k`'s prover on
J's chain (window start `hdrLen + 8`, at most `2^20` items). -/
theorem jM_boundHS (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (hk : 0 < J.P.nFunctionals)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) (q' : ℕ)
    (hlong : ∀ G : QB L → Dig, ∃ Tq : Finset ℕ, Tq.card ≤ q'
      ∧ ∀ t, LongAt (chainEncB key domain hs L hL) (pr.hdrLen + 8) (2 ^ 20) (A.runLog G).2 t → t ∈ Tq)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hdec : ∀ G₀ G : QB L → Dig, JBlockAcc key domain (jcJpH J fH G₀) k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G₀ G : QB L → Dig, JBlockAcc key domain (jcJpH J fH G₀) k pr.hdrLen G (A.run G) →
      Link.sqN (A.run G).1.1 = pr.hdrSq) :
    prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain (jcJpH J fH G) k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs))
      ≤ jMEpsS (K := K) J.P.nFunctionals pr.S q q' := by
  have h64 : 64 ≤ L := by omega
  have hbij := ZK60.Hiding.fp2_bijective hK2 hU seven_not_square
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (evMJ_boundS U hbij pr L h64 key domain hs hL hL64 hk q A hA q' hlong)
      (extract_fail_jm pr.tag L h64 key domain hs hL 256 12 q A hA)))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  exact jm_cover U hU hbij (jcPrH pr fH G) L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM msX hms A
    (fun G' h => hdec G G' h) (fun G' h => hsq G G' h) G hG

end JS

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.J.Blk

/-- **Failure fixture**: the prover term grows with `q'` (`maskEps ≥ 2^-107 > 0` at J's `M` parameters over `GF`). -/
theorem jsm_fix : ((0 : ℕ) : ℝ≥0∞) * maskEps (K := GF) 34 23 < ((1 : ℕ) : ℝ≥0∞) * maskEps (K := GF) 34 23 := by
  rw [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
  exact lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _)
    (Budget97.jcMask_lb (K := GF) 34 23)

/-- The component's non-vacuity (gate convention): at `q = 7` the sharp term at `q' = q` is the original's and
`hlong` holds at `q' = q` for the `q`-bounded one-query prover `SharpFS.jsfOneQ` (budget relaxed to `7`); the prover
term at `q' = 1` exceeds the one at `q' = 0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 7
  honestAccepts q := jMEpsS (K := GF) 34 23 q q = jMEps (K := GF) 34 23 q
    ∧ (∀ H, ∃ Tq : Finset ℕ, Tq.card ≤ q
      ∧ ∀ t, LongAt ZK60.Lib.FSChain.smallChain 0 1 (SharpFS.jsfOneQ.runLog H).2 t → t ∈ Tq)
    ∧ ((0 : ℕ) : ℝ≥0∞) * maskEps (K := GF) 34 23 < ((1 : ℕ) : ℝ≥0∞) * maskEps (K := GF) 34 23

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(7 : ℕ), rfl, jMEpsS_self 34 23 7,
    fun H => hlong_of_bounded _ 0 1 SharpFS.jsfOneQ 7 (SharpFS.jsfOneQ_bounded.mono (by norm_num)) H, jsm_fix⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SharpM
