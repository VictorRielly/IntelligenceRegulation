/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W1: **the run-level Fiat–Shamir theorem for
OVERLAPPING windows** (`RunFS.lean` untouched).

`RunFS.run_chain_sound` asks the windows on one root to be disjoint (`hdisj`). Its proof uses `hdisj` (with `he`) only
to bound the error of a traced step, `eF Wd c τ it ≤ εmax` (`RunFS.eF_le`). On one of J's block (or stage) roots the
per-sub-protocol windows cannot be disjoint: `hcov` makes each window the whole chain suffix after its start, and the
slot loop interleaves the define draws and the sumcheck rounds slot by slot (`ExecBlockFS.fullOps`). What the charge
needs is weaker: at each traced step, the errors of the windows containing it sum to at most `εmax`.

* **`run_chain_sound_F`**: `run_chain_sound`'s statement with `(he, hdisj)` replaced by
  `hF : ∀ c τ it, eF Wd c τ it ≤ εmax`; the same bound `qa·εmax + B + collBound (qa + nV) D + collBound (qa + nV + 1) D`.
  The proof is `run_chain_sound`'s, verbatim, with `hF` taken as given. `run_chain_sound` is the special case
  (`RunFS.eF_le` gives `hF` from `he` and `hdisj`): `hF` is strictly weaker (fixture below).
* `eF_le_sum`: `eF` is at most the sum of per-window caps (`hF` for windows whose errors are capped separately).
* `eF_le_one`: `eF` is at most `εmax` when, at each traced step, at most one window containing it has a nonzero error
  (round-start disjointness), each error at most `εmax`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on `RunFS.tf` (two-root forest, digests `Fin 64`), two OVERLAPPING
windows on root `false` (`wvW`: window `false` = every chain prefix, window `true` = prefixes with at least one item;
both contain `[true]`, so `hdisj` FAILS: `wv_not_disj`); window `j` is charged `1/64` only at the step after `j`
items and is alive when the chain's digest at index `j` is `0`. `hF` holds at `1/64` (`wv_hF`), every premise of
`run_chain_sound_F` is discharged at `RunFS.tfA` (`wvFixture`), its event has a member at `RunFS.tfH` (`wv_event`:
window `true`), and the evaluated bound is `19/64 < 1` (`RunFS.tf_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib (oneSteps oneSteps_ents flatMap_oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. The traced step's error -/

section Err

variable {W ι It Q D α : Type} [Fintype W]

/-- **`eF` under separate caps**: at most the sum of the windows' caps. -/
theorem eF_le_sum (Wd : Wins W ι It Q D α) (ε : W → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (c : ι)
    (τ : List (It × D)) (it : It) : eF Wd c τ it ≤ ∑ w, ε w := by
  classical
  unfold eF
  refine sum_le_sum (fun w _ => ?_)
  split_ifs
  · exact he _ _ _
  · exact zero_le

/-- **`eF` under round-start disjointness**: at most `εmax` when at each traced step at most one window containing it
has a nonzero error. -/
theorem eF_le_one (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ εmax)
    (hone : ∀ w w', Wd.root w = Wd.root w' → ∀ τ it, Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) →
      Wd.e w τ it ≠ 0 → Wd.e w' τ it ≠ 0 → w = w')
    (c : ι) (τ : List (It × D)) (it : It) : eF Wd c τ it ≤ εmax := by
  classical
  unfold eF
  by_cases hex : ∃ w, (Wd.root w = c ∧ Wd.inW w (τ.map Prod.fst)) ∧ Wd.e w τ it ≠ 0
  · obtain ⟨w0, h0, h0e⟩ := hex
    rw [Finset.sum_eq_single w0]
    · split_ifs
      exact he _ _ _
    · intro w _ hw
      split_ifs with h1
      · by_contra hne
        exact hw (hone w w0 (h1.1.trans h0.1.symm) τ it h1.2 h0.2 hne h0e)
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro w _
      split_ifs with h1
      · by_contra hne
        exact hex ⟨w, h1, hne⟩
      · rfl

end Err

/-! ## 2. The run-level theorem for overlapping windows -/

section Sound

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **RUN-LEVEL FIAT–SHAMIR WITH OVERLAPPING WINDOWS**: `RunFS.run_chain_sound` with `(he, hdisj)` replaced by `hF`
(the windows containing a traced step have errors summing to at most `εmax`). Same bound; proof verbatim. -/
theorem run_chain_sound_F (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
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

/-! ## 3. Fixtures: two overlapping windows on one root -/

section Fix

/-- **Two OVERLAPPING windows on root `false`** of `RunFS.tf`: window `false` contains every chain prefix, window
`true` the prefixes with at least one item; window `j` (`j = 0` for `false`, `1` for `true`) is alive when the chain's
digest at index `j` is `0`, and is charged `1/64` only at the step after exactly `j` items. Heads and starts as
`RunFS.tfW`. -/
noncomputable def wvW : Wins Bool Bool Bool (Bool ⊕ (Fin 64 × Bool)) (Fin 64) (List Bool) where
  root _ := false
  inW w its := (if w then 1 else 0) ≤ its.length
  St w _ τ := ∃ e, τ[if w then 1 else 0]? = some e ∧ e.2 = 0
  s w := if w then 1 else 0
  heads w o := o.take (if w then 2 else 1)
  e w τ _ := if τ.length = (if w then 1 else 0) then tfE else 0

/-- **`hdisj` fails**: both windows contain the one-item prefix `[true]`. -/
theorem wv_not_disj :
    ¬ ∀ w w', wvW.root w = wvW.root w' → ∀ its, wvW.inW w its → wvW.inW w' its → w = w' := by
  intro h
  have := h false true rfl [true] (by simp [wvW]) (by simp [wvW])
  exact Bool.false_ne_true this

/-- **`hF` holds at `1/64`**: a traced step is charged by at most one window (the one whose index is the step's
position). -/
theorem wv_hF : ∀ c τ it, eF wvW c τ it ≤ tfE := by
  refine eF_le_one wvW tfE (fun w τ it => ?_) (fun w w' _ τ it _ _ h1 h2 => ?_)
  · simp only [wvW]
    split_ifs <;> first | exact le_rfl | exact zero_le
  · cases w <;> cases w'
    · rfl
    · simp only [wvW, Bool.false_eq_true, ↓reduceIte] at h1 h2
      split_ifs at h1 h2 <;> first | exact absurd rfl h1 | exact absurd rfl h2 | omega
    · simp only [wvW, Bool.false_eq_true, ↓reduceIte] at h1 h2
      split_ifs at h1 h2 <;> first | exact absurd rfl h1 | exact absurd rfl h2 | omega
    · rfl

/-- **The step bound at index `j`**: from a chain with no digest `0` at index `j`, one fresh digest puts one there
with probability `1/64` when the chain has exactly `j` entries, else `0`. -/
theorem wv_round_j (j : ℕ) (τ : List (Bool × Fin 64)) (it : Bool) (hns : ¬ ∃ e, τ[j]? = some e ∧ e.2 = 0) :
    (PMF.uniformOfFintype (Fin 1 → Fin 64)).toOuterMeasure
      {b | ∃ e, (τ ++ (oneSteps Bool).ents it (List.ofFn b))[j]? = some e ∧ e.2 = 0}
      ≤ if τ.length = j then tfE else 0 := by
  classical
  split_ifs with hl
  · have hset : {b : Fin 1 → Fin 64 | ∃ e, (τ ++ (oneSteps Bool).ents it (List.ofFn b))[j]? = some e ∧ e.2 = 0}
        ⊆ {b | b 0 = 0} := by
      intro b hb
      obtain ⟨e, he, he0⟩ := hb
      rw [tf_ofFn_one, oneSteps_ents, List.getElem?_append_right (by omega), hl, Nat.sub_self] at he
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      rw [← he] at he0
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
  · have hempty : {b : Fin 1 → Fin 64 | ∃ e, (τ ++ (oneSteps Bool).ents it (List.ofFn b))[j]? = some e ∧ e.2 = 0}
        = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨e, he, he0⟩
      rw [tf_ofFn_one, oneSteps_ents] at he
      by_cases hlt : j < τ.length
      · rw [List.getElem?_append_left hlt] at he
        exact hns ⟨e, he, he0⟩
      · rw [List.getElem?_append_right (by omega)] at he
        rw [List.getElem?_eq_none (by simp; omega)] at he
        cases he
    rw [hempty, MeasureTheory.measure_empty]

/-- **The step bound**: a doomed window `j` comes alive at a fresh step only when that step is at index `j` and its
digest is `0`: probability `1/64`, else `0`. -/
theorem wv_round (w : Bool) (P : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) (τ : List (Bool × Fin 64)) (it : Bool)
    (hns : ¬ wvW.St w P τ) :
    (PMF.uniformOfFintype (Fin ((oneSteps Bool).wd it) → Fin 64)).toOuterMeasure
      {b | wvW.St w P (τ ++ (oneSteps Bool).ents it (List.ofFn b))} ≤ wvW.e w τ it := by
  cases w
  · exact wv_round_j 0 τ it hns
  · exact wv_round_j 1 τ it hns

theorem wv_hcov : ∀ w o pre it post, wvW.heads w o = pre ++ it :: post → wvW.s w ≤ pre.length →
    wvW.inW w (pre.flatMap (oneSteps Bool).items) := by
  intro w o pre it post _ hs
  rw [flatMap_oneSteps]
  exact hs

theorem wv_hwin : ∀ w o, ∃ hd, (wvW.root w, hd) ∈ tfChs o ∧ wvW.heads w o <+: hd := by
  intro w o
  refine ⟨o.take 2, List.mem_singleton_self _, ?_⟩
  cases w
  · exact List.take_prefix_take_left (by decide)
  · exact List.prefix_refl _

theorem wv_hB (H : Bool ⊕ (Fin 64 × Bool) → Fin 64) (o : List Bool) :
    vTotF tf (oneSteps Bool) wvW H [] (tfChs o) ≤ tfE + tfE := by
  simp only [tfChs, vTotF, add_zero]
  refine (vSumFrom_le_of_le _ _ tfE (fun τ it => ?_) H [] _).trans ?_
  · unfold eR
    split_ifs
    · exact zero_le
    · exact wv_hF _ _ _
  · rw [flatMap_oneSteps, List.length_take]
    calc ((min 2 o.length : ℕ) : ℝ≥0∞) * tfE ≤ ((2 : ℕ) : ℝ≥0∞) * tfE :=
          mul_le_mul' (by exact_mod_cast min_le_left _ _) le_rfl
      _ = tfE + tfE := by rw [Nat.cast_ofNat, two_mul]

/-- **`run_chain_sound_F` on the two overlapping windows**: the one-query prover `RunFS.tfA` (`qa = 1`), the
verifier's one chain (`ℓ = 2`, `nV = 3`), `B = 2/64`; every premise discharged, `hdisj` not available. -/
theorem wvFixture :
    prH (fun H => ∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H [] (((wvW.heads w (tfA.run H)).take (wvW.s w)).flatMap
            (oneSteps Bool).items))
        ∧ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H [] ((wvW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64) :=
  run_chain_sound_F tf (oneSteps Bool) wvW tfE wv_hF
    (fun w P τ it _ _ hns => wv_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) wv_hcov tfChs wv_hwin 2 tf_hℓ 3 tf_hnV
    (tfE + tfE) wv_hB 1 tfA tfA_bounded

/-- **The event has a member**: at `RunFS.tfH` the chain's digests are `[1, 0]`; window `true` is doomed after its
first head (no digest at index `1`) and alive after its second (digest `0` at index `1`). -/
theorem wv_event : ∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog tfH).2
      ((tf.toEnc (wvW.root w)).chainFrom tfH [] (((wvW.heads w (tfA.run tfH)).take (wvW.s w)).flatMap
        (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog tfH).2
      ((tf.toEnc (wvW.root w)).chainFrom tfH [] ((wvW.heads w (tfA.run tfH)).flatMap (oneSteps Bool).items)) := by
  refine ⟨true, ?_, ?_⟩ <;> simp only [wvW] <;> decide

/-- The component's non-vacuity (gate convention): at `RunFS.tfH`, the two windows overlap (`hdisj` fails) while
`hF` holds at `1/64`, the event of `wvFixture` holds and its evaluated bound is `19/64 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := (¬ ∀ w w', wvW.root w = wvW.root w' → ∀ its, wvW.inW w its → wvW.inW w' its → w = w')
    ∧ ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H [] (((wvW.heads w (tfA.run H)).take (wvW.s w)).flatMap
        (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) tfA tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H [] ((wvW.heads w (tfA.run H)).flatMap (oneSteps Bool).items)))
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 3) (Fin 64) + collBound (1 + 3 + 1) (Fin 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, ⟨wv_not_disj, wv_hF⟩, wv_event, tf_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun
