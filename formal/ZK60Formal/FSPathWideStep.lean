/-
D63, ruling D98, the first rung MILESTONE 9, item (d): **the sharper Fiat–Shamir count with a STEP-LOCAL stability
premise**, for states that read the log at a point the chain itself fixes (the W2 message extracted at the W2 root's
absorption, committed adaptively in the middle of the first rung).

`FSPathWide.lean`'s `chain_sound_wide_seq` asks (`hstab`) that once a chain prefix `τ` (at least `s` items) has its
queries logged, a longer log leaves the state of `τ ++ ext` unchanged for EVERY continuation `ext`. A state that reads
the W2 message from the log cut at the root's absorption (`B6bFirstLog.lean`'s `gYlog`) does not have that property
when the root's absorb is in `ext`, which is not logged. The proof of `chain_sound_wide_seq` uses `hstab` only at
`ext = []` and at `ext` = ONE step of entries (the escaping step). So:
* **`chain_sound_wide_seq_step`**: the same bound, `q·εmax + B + collBound T D + collBound (T + 1) D`, under the weaker
  premise: stability of `St P τ` and of `St P (τ ++ S.ents it ds)` for one step. The proof is `chain_sound_wide_seq`'s,
  with the two uses read off the weaker premise.
For the first rung the root's absorb is a step of its own, BEFORE the positions' squeeze step: when that squeeze step
is the one charged, the absorb is in `τ`, logged, and the W2 reading is frozen (`gYlog_stable_chain`); when the absorb
step itself is charged, the rung's state does not read the pending message. The code-chain versions
(`CountW16Chain.lean`'s `fs_code_chain_ever_log_pos`, `fs_code_chain_sound_sched_log_pos`) still carry the stronger
premise; carrying the step-local one through them is open.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.FSPathWide

set_option autoImplicit false

namespace ZK60.Sound

open scoped ENNReal
open Finset

section SoundSeqStep

variable {It Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **Fiat–Shamir soundness on the code's chain with per-step errors, the stability premise step-local**
(`chain_sound_wide_seq` with `hstab` asked only of a logged chain and of one step after it). -/
theorem chain_sound_wide_seq_step (C : ChainEnc It Q D) (S : Steps It) (St : List (Q × D) → List (It × D) → Prop)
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
  classical
  set T := q + ℓ + 1 with hT
  set Cm := C.stepRun S heads A with hCmdef
  have hCm : Cm.Bounded T :=
    (hA.bind (fun o => (C.chainOC_bounded ((heads o).flatMap S.items)).mono
      (show ((heads o).flatMap S.items).length + 1 ≤ ℓ + 1 by have := hℓ o; omega))).mono (by omega)
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdQ S) (C.nxQ S) (C.widePts_injective S)
    (C.posBad S St s ℓ A heads) (C.posErr S e εmax A heads)
    (fun P y => C.posBad_prob_le S St s ℓ e εmax he hround A heads P y) ((q : ℝ≥0∞) * εmax + B)
    (fun H => (posErr_sum_le C S e εmax he heads ℓ hℓ q A hA H).trans (add_le_add le_rfl (hB H _)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.chainTargets (fun t => t + 1) (fun P y => C.chainTargets_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := by
    intro n
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdQ S) (C.nxQ S) (C.posBad S St s ℓ A heads) H (Cm.runLog H).2}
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
    refine ⟨t, (y, e2), ht, hfirst, ?_, ?_, ?_⟩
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
  calc prH (fun H => ¬ St (Cm.runLog H).2 (C.chainFrom H [] (((heads (A.run H)).take s).flatMap S.items))
        ∧ St (Cm.runLog H).2 (C.chainFrom H [] ((heads (A.run H)).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdQ S) (C.nxQ S) (C.posBad S St s ℓ A heads) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.chainTargets (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdQ S) (C.nxQ S) (C.posBad S St s ℓ A heads) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.chainTargets (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs


end SoundSeqStep

end ZK60.Sound
