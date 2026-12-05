/-
D102 step 7, J7 closure: **the refined run charge** (the approved options (1) + (1') for the `bV·εmax` looseness of
`AsmInst.jrun_sound_inst`; `RunFS.lean` and `WinRun.lean` untouched).

`RunFS.chgF_sum_le` charges every position of the prover side of the run at `εmax`. When the prover side is the
adversary followed by the verifier's oracle-reading components (`A.bind V`, `AsmInst.runP`), the components' queries
(Merkle hashes, the oracle replay of the transcript chains, the position-tag squeezes) are each charged `εmax`. Here:

* **`run_chain_sound_FK`**: `WinRun.run_chain_sound_F` with the charge sum taken as a premise `hK` (bound
  `K + collBound (qa + nV) D + collBound (qa + nV + 1) D`); the proof is `run_chain_sound_F`'s, verbatim, with `hK` in
  place of `chgF_sum_le` and `hB`.
* `vTotF_append`, `gR`, `vTotF_eq_sum` (the verifier's charge as a double sum over chains and positions);
* `RepAt` (a query of the components' log that is a step of a listed REPLAY chain `rep`, every earlier query of that
  chain already logged), `repStepQ`; **`chg_rep_le`** (such a query, charged at all, is charged exactly the error of its
  step at the FIRST replay chain containing that step, `gR`); **`chgV_le`** (the components' log is charged at most
  `|X|·εmax + vTotF [] rep`, `X` the positions that are neither non-links nor replay steps: each replayed step charged
  ONCE, by injectivity of first occurrences);
* **`chgF_sum_le_rep`**: the whole run's charge is at most `qa·εmax + |X|·εmax + vTotF [] (rep ++ chs o)` (the forest
  after the replay: its steps already replayed are repeats, `RunFS.chgF_forest_le` with `prev := rep`);
* **`run_chain_sound_FR`**: the run-level theorem at `A.bind V` with bound
  `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) D + collBound (qa + bV + nV + 1) D`, `B` any bound on
  `vTotF [] (rep ++ chs o)`: the components' queries cost `εmax` only at the `nX` counted positions (at J: the
  position-tag squeezes), not `bV·εmax`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `run_chain_sound_FR` at `RunFS.tf` with `WinRun`'s overlapping windows,
the prover `RunFS.tfA` followed by the empty component (`V := ret`, `rep = []`, `X = ∅`): every premise discharged
(`fxSoundR`), its event has a member at `RunFS.tfH` (`fxR_event`), and the evaluated bound is `19/64 < 1`
(`fxR_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun
open ZK60.Lib (oneSteps oneSteps_ents flatMap_oneSteps)
open scoped ENNReal
open Finset

/-! ## 1. The run-level theorem with the charge sum as a premise -/

section Sound

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **`run_chain_sound_F` with the charge sum as a premise** (`hK`): the same event, bound
`K + collBound (qa + nV) D + collBound (qa + nV + 1) D`. Proof verbatim. -/
theorem run_chain_sound_FK (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α)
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
    (qa : ℕ) (A : OC Q D α) (hA : A.Bounded qa) (K : ℝ≥0∞)
    (hK : ∀ H : Q → D, ∑ t ∈ range (qa + nV), gpos (chgF C Wd ℓ) ((runF C S A chs).runLog H).2 t ≤ K) :
    prH (fun H => ∃ w, ¬ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (A.run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S A chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (A.run H)).flatMap S.items)))
      ≤ K + collBound (qa + nV) D + collBound (qa + nV + 1) D := by
  classical
  set T := qa + nV with hT
  set Cm := runF C S A chs with hCmdef
  have hCm : Cm.Bounded T := hA.bind (fun o => (forestOC_bounded C S (chs o)).mono (hnV o))
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdF S) (C.nxF S) (C.widePtsF_injective S)
    (badF C S Wd ℓ) (chgF C Wd ℓ)
    (fun P y => badF_prob_le C S Wd ℓ hround P y) K (fun H => hK H)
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

/-! ## 2. The verifier's charge as a double sum -/

section Sum

variable {W ι It Q D α : Type} [Fintype W]

theorem vTotF_append (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) :
    ∀ (prev l₁ l₂ : List (ι × List It)),
      vTotF C S Wd H prev (l₁ ++ l₂) = vTotF C S Wd H prev l₁ + vTotF C S Wd H (prev ++ l₁) l₂
  | prev, [], l₂ => by simp only [List.nil_append, List.append_nil, vTotF, zero_add]
  | prev, p :: l₁, l₂ => by
    simp only [List.cons_append, vTotF]
    rw [vTotF_append C S Wd H (prev ++ [p]) l₁ l₂, add_assoc, List.append_assoc, List.singleton_append]

/-- The verifier's charge of position `m` of listed chain `j` (`prev` the chains before the list). -/
noncomputable def gR (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D)
    (prev rep : List (ι × List It)) (j m : ℕ) : ℝ≥0∞ :=
  match rep[j]? with
  | some p => (C.toEnc p.1).vPos (eR S Wd (prev ++ rep.take j) p.1) H [] (p.2.flatMap S.items) m
  | none => 0

/-- **The verifier's charge, chain by chain and position by position.** -/
theorem vTotF_eq_sum (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) (M : ℕ) :
    ∀ (prev rep : List (ι × List It)), (∀ p ∈ rep, (p.2.flatMap S.items).length ≤ M) →
      vTotF C S Wd H prev rep = ∑ j ∈ range rep.length, ∑ m ∈ range M, gR C S Wd H prev rep j m
  | prev, [], _ => by simp only [vTotF, List.length_nil, range_zero, sum_empty]
  | prev, p :: rest, hM => by
    rw [List.length_cons, Finset.sum_range_succ', vTotF,
      vTotF_eq_sum C S Wd H M (prev ++ [p]) rest (fun q hq => hM q (List.mem_cons_of_mem _ hq))]
    refine (add_comm _ _).trans ?_
    congr 1
    · refine sum_congr rfl (fun j _ => sum_congr rfl (fun m _ => ?_))
      simp only [gR, List.getElem?_cons_succ, List.take_succ_cons, List.append_assoc, List.singleton_append]
    · rw [← (C.toEnc p.1).vSumFrom_eq_sum _ H [] _ M (hM p List.mem_cons_self)]
      refine sum_congr rfl (fun m _ => ?_)
      simp only [gR, List.getElem?_cons_zero, List.take_zero, List.append_nil]

end Sum

/-! ## 3. The replay's charge -/

section Rep

variable {W ι It Q D α : Type} [Fintype W] [DecidableEq Q] [DecidableEq D]

/-- **A replayed step**: `y` is the step query of position `m` of listed replay chain `j` (root `c`, heads `hds`), and
every earlier query of that chain is in the log `P` before it. -/
def RepAt (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D) (rep : List (ι × List It)) (P : List (Q × D))
    (y : Q) : Prop :=
  ∃ (j : ℕ) (c : ι) (hds : List It) (m : ℕ) (it : It), rep[j]? = some (c, hds)
    ∧ (hds.flatMap S.items)[m]? = some it
    ∧ y = C.link ((C.toEnc c).lastD H ((C.toEnc c).chainFrom H [] ((hds.flatMap S.items).take m))) it
    ∧ ∀ z ∈ OC.queries H ((C.toEnc c).chainOC ((hds.flatMap S.items).take m)), z ∈ P.map Prod.fst

/-- The step query at position `q.2` of listed chain `q.1`. -/
def repStepQ (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D) (rep : List (ι × List It)) (q : ℕ × ℕ) : Option Q :=
  match rep[q.1]? with
  | some p => ((p.2.flatMap S.items)[q.2]?).map (fun it =>
      C.link ((C.toEnc p.1).lastD H ((C.toEnc p.1).chainFrom H [] ((p.2.flatMap S.items).take q.2))) it)
  | none => none

/-- **A charged replayed step is charged its step's error at the FIRST replay chain containing it.** -/
theorem chg_rep_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (H : Q → D)
    (rep : List (ι × List It)) (hℓ : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ) (P : List (Q × D))
    (hP : ∀ e ∈ P, e.2 = H e.1) (y : Q) (hy : RepAt C S H rep P y) (hne : chgF C Wd ℓ P y ≠ 0) :
    ∃ q ∈ range rep.length ×ˢ range ℓ, chgF C Wd ℓ P y ≤ gR C S Wd H [] rep q.1 q.2 ∧ repStepQ C S H rep q = some y := by
  classical
  obtain ⟨j, c, hds, m, it, hj, hit, rfl, hpre⟩ := hy
  set its := hds.flatMap S.items with hits
  set E := C.toEnc c with hE
  set τ := E.chainFrom H [] (its.take m) with hτ
  have hcond : C.link (E.lastD H τ) it ∉ P.map Prod.fst ∧ NoCollL P := by
    by_contra h
    exact hne (by unfold chgF; exact ite_eq_right h)
  have hmlt : m < its.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hit
    cases hit
  have hitsℓ : its.length ≤ ℓ := hℓ (c, hds) (List.mem_of_getElem? hj)
  have hτlen : τ.length = m := by
    rw [hτ, E.chainFrom_length, List.length_nil, zero_add, List.length_take, min_eq_left hmlt.le]
  have hτmap : τ.map Prod.fst = its.take m := E.chainFrom_nil_map_fst H _
  -- the trace-back recovers the chain before the step
  have hPnc : ∀ a ∈ P.map Prod.fst, ∀ b ∈ P.map Prod.fst, a ≠ b → H a ≠ H b := by
    intro a ha b hb hab
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    rw [← hP ea hea, ← hP eb heb]
    exact hcond.2 ea hea eb heb hab
  have hch := E.chain_chainFrom H (its.take m) [] [E.start] ChainEnc.Chain.nil
  have hq : ∀ z ∈ [E.start] ++ OC.queries H (E.chainOCFrom (H E.start) [] (its.take m)), z ∈ P.map Prod.fst := by
    intro z hz
    refine hpre z ?_
    rw [ChainEnc.chainOC, OC.queries_ask]
    simpa using hz
  have htb := C.traceBackF_chain H hP hPnc c hch hq (ℓ - τ.length)
  rw [show τ.length + 1 + (ℓ - τ.length) = ℓ + 1 by omega] at htb
  have hld : C.ldec (C.link (E.lastD H τ) it) = some (E.lastD H τ, it) := C.ldec_link _ _
  have hchg : chgF C Wd ℓ P (C.link (E.lastD H τ) it) = eF Wd c τ it := chgF_eq C Wd ℓ hcond hld htb
  -- the first replay chain containing the step
  have htk : its.take m ++ [it] = its.take (m + 1) := by rw [List.take_add_one, hit]; rfl
  have hex : ∃ (j' : ℕ) (hds' : List It), rep[j']? = some (c, hds') ∧ its.take m ++ [it] <+: hds'.flatMap S.items :=
    ⟨j, hds, hj, by rw [htk]; exact List.take_prefix _ _⟩
  obtain ⟨hds0, hj0, hpre0⟩ := Nat.find_spec hex
  set j0 := Nat.find hex with hj0def
  set its0 := hds0.flatMap S.items with hits0
  have hlen1 : (its.take m ++ [it]).length = m + 1 := by
    rw [List.length_append, List.length_take, min_eq_left hmlt.le, List.length_singleton]
  have ht0 : its0.take (m + 1) = its.take m ++ [it] := by
    have := List.prefix_iff_eq_take.mp hpre0
    rw [hlen1] at this
    exact this.symm
  have ht0m : its0.take m = its.take m := by
    have : (its0.take (m + 1)).take m = its0.take m := by rw [List.take_take, min_eq_left (Nat.le_succ m)]
    rw [← this, ht0, List.take_append_of_le_length (by rw [List.length_take, min_eq_left hmlt.le]),
      List.take_of_length_le (by rw [List.length_take, min_eq_left hmlt.le])]
  have hit0 : its0[m]? = some it := by
    rw [← List.getElem?_take_of_succ, ht0, List.getElem?_append_right (by rw [List.length_take,
      min_eq_left hmlt.le]), List.length_take, min_eq_left hmlt.le, Nat.sub_self]
    rfl
  have hnot : ¬ ∃ q ∈ rep.take j0, q.1 = c ∧ τ.map Prod.fst ++ [it] <+: q.2.flatMap S.items := by
    rintro ⟨q, hq, hq1, hqp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    rw [List.getElem?_take] at hi
    split_ifs at hi with hilt
    exact Nat.find_min hex hilt ⟨q.2, by rw [hi, ← hq1], by rw [hτmap] at hqp; exact hqp⟩
  have hj0lt : j0 < rep.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hj0
    cases hj0
  refine ⟨(j0, m), mem_product.mpr ⟨mem_range.mpr hj0lt, mem_range.mpr (by omega)⟩, ?_, ?_⟩
  · rw [hchg]
    show eF Wd c τ it ≤ gR C S Wd H [] rep j0 m
    unfold gR
    rw [hj0]
    show eF Wd c τ it ≤ (C.toEnc c).vPos (eR S Wd ([] ++ rep.take j0) c) H [] its0 m
    unfold ChainEnc.vPos
    rw [hit0, List.nil_append, ht0m]
    show eF Wd c τ it ≤ eR S Wd (rep.take j0) c τ it
    unfold eR
    rw [ite_eq_right hnot]
  · show repStepQ C S H rep (j0, m) = some (C.link (E.lastD H τ) it)
    unfold repStepQ
    simp only
    rw [hj0]
    simp only
    rw [hit0, Option.map_some, ht0m]

/-- **The components' log is charged at most `|X|·εmax` plus the replay's charge**: each replayed step charged once. -/
theorem chgV_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) (H : Q → D) (LA LV : List (Q × D)) (hLA : ∀ e ∈ LA, e.2 = H e.1)
    (hLV : ∀ e ∈ LV, e.2 = H e.1) (rep : List (ι × List It)) (hℓ : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ)
    (X : Finset ℕ)
    (hpos : ∀ t e, LV[t]? = some e → C.ldec e.1 = none ∨ t ∈ X ∨ RepAt C S H rep (LA ++ LV.take t) e.1) :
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
      · exact absurd (chgF_of_ldec_none C Wd ℓ h0) hne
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
theorem chgF_sum_le_rep (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (εmax : ℝ≥0∞)
    (hF : ∀ c τ it, eF Wd c τ it ≤ εmax) {β : Type} (A : OC Q D β) (V : β → OC Q D α)
    (chs : α → List (ι × List It)) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ) (qa n : ℕ)
    (hA : A.Bounded qa) (H : Q → D) (rep : List (ι × List It))
    (hℓr : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ) (X : Finset ℕ)
    (hpos : ∀ t e, ((V (A.run H)).runLog H).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ X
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
  have hV' := chgV_le C S Wd ℓ εmax hF H LA LV hAans hVans rep hℓr X hpos
  have hF' := chgF_forest_le C S Wd ℓ H (chs ((A.bind V).run H)) rep (LA ++ LV)
    (fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact hAans e h
      · exact hVans e h) hrep (hℓ _) n
  calc _ ≤ (qa : ℝ≥0∞) * εmax + (((X.card : ℝ≥0∞) * εmax + vTotF C S Wd H [] rep)
        + vTotF C S Wd H rep (chs ((A.bind V).run H))) := add_le_add hA' (add_le_add hV' hF')
    _ = _ := by ring

end Rep

/-! ## 4. The run-level theorem with a replaying component -/

section SoundR

variable {W ι It Q D α : Type} [Fintype W] [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **RUN-LEVEL FIAT–SHAMIR WITH A REPLAYING COMPONENT.** The adversary `A` (at most `qa` queries) is followed by the
verifier's oracle-reading component `V` (at most `bV` queries) whose log consists of non-link queries, at most `nX`
counted positions `X H`, and steps of replay chains `rep H` (each with its earlier queries logged); the verifier then
recomputes the listed chains. Bound: `qa·εmax + nX·εmax + B + collBound (qa + bV + nV) D + collBound (qa + bV + nV + 1) D`,
`B` any bound on `vTotF [] (rep H ++ chs o)`: every replayed step charged once, inside `B`. -/
theorem run_chain_sound_FR (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (εmax : ℝ≥0∞)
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
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ X H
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
    (fun H => (chgF_sum_le_rep C S Wd ℓ εmax hF A V chs hℓ qa (qa + bV + nV) hA H (rep H) (hℓr H) (X H)
      (hpos H) (hrep H)).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul' (by exact_mod_cast hX H) le_rfl)) (hB H)))

end SoundR

/-! ## 5. Non-vacuity -/

section Fix

/-- **`run_chain_sound_FR` at `RunFS.tf`**: `WinRun`'s two overlapping windows, the one-query prover `tfA` followed by
the empty component (`V := ret`, no query, `rep = []`, `X = ∅`, `bV = nX = 0`); every premise discharged. -/
theorem fxSoundR :
    prH (fun H => ∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H []
            (((wvW.heads w ((tfA.bind fun o => OC.ret o).run H)).take (wvW.s w)).flatMap (oneSteps Bool).items))
        ∧ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog H).2
          ((tf.toEnc (wvW.root w)).chainFrom H []
            ((wvW.heads w ((tfA.bind fun o => OC.ret o).run H)).flatMap (oneSteps Bool).items)))
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64) :=
  run_chain_sound_FR tf (oneSteps Bool) wvW tfE wv_hF
    (fun w P τ it _ _ hns => wv_round w P τ it hns)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩) wv_hcov tfChs wv_hwin 2 tf_hℓ 3 tf_hnV
    1 0 tfA tfA_bounded (fun o => OC.ret o) (fun _ => trivial) (fun _ => []) (fun _ _ hp => absurd hp (by simp))
    (fun _ => ∅) 0 (fun _ => le_rfl)
    (fun H t e he => absurd he (by simp [OC.runLog]))
    (fun _ _ hq => absurd hq (by simp))
    (tfE + tfE) (fun H => by rw [List.nil_append]; exact wv_hB H _)

/-- **The event has a member** at `RunFS.tfH` (window `true`, as `WinRun.wv_event`). -/
theorem fxR_event : ∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog tfH).2
      ((tf.toEnc (wvW.root w)).chainFrom tfH []
        (((wvW.heads w ((tfA.bind fun o => OC.ret o).run tfH)).take (wvW.s w)).flatMap (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog tfH).2
      ((tf.toEnc (wvW.root w)).chainFrom tfH []
        ((wvW.heads w ((tfA.bind fun o => OC.ret o).run tfH)).flatMap (oneSteps Bool).items)) := by
  refine ⟨true, ?_, ?_⟩ <;> simp only [wvW] <;> decide

/-- **The evaluated bound is below `1`**: `19/64`. -/
theorem fxR_bound_lt_one :
    ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1 := by
  rw [Nat.cast_zero, zero_mul, add_zero, Nat.add_zero]
  exact tf_bound_lt_one

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (∃ w, ¬ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        (((wvW.heads w ((tfA.bind fun o => OC.ret o).run H)).take (wvW.s w)).flatMap (oneSteps Bool).items))
    ∧ wvW.St w ((runF tf (oneSteps Bool) (tfA.bind fun o => OC.ret o) tfChs).runLog H).2
      ((tf.toEnc (wvW.root w)).chainFrom H []
        ((wvW.heads w ((tfA.bind fun o => OC.ret o).run H)).flatMap (oneSteps Bool).items)))
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + ((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, wv_hF, fxR_event, fxR_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ
