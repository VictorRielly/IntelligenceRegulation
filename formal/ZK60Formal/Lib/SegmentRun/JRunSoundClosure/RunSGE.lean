/-
Profile J v2 (D109), the reduction lane, ruling J7c-1 (b), part 1: **the run engine with guarded covers**.

* `CollQ` (two distinct queries of a computation with equal answers), `noColl_of_not_collQ`, `liftCov` (a guarded
  cover is a cover into `Xw ∨ X ∨ ¬ N`), `fold4` (the side split);
* `run_chain_sound_LFRc`: `CBSegL.run_chain_sound_LFR` with the run log's collision in its event, same bound (the
  proof's union already contains the collision event, so it is charged once);
* **`run_sound_coverLRS`**: `FinJ4F.run_sound_coverLR` whose covers may assume `¬ Xg` and `NoCollL` of the run log; the
  guess event and the collision are charged once, by the engine. Same bound.

No premise states a bound. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `liftCov` on a concrete `Bool` fixture;
failure control `fx_unguarded_fails`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSegL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunSGE

/-! ## 0. The collision event, the cover lift, a fold -/

section Base

open ZK60 ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open scoped ENNReal

/-- Two distinct queries of `Cm` with equal answers. -/
def CollQ {Q D α : Type} [DecidableEq Q] (Cm : OC Q D α) (H : Q → D) : Prop :=
  ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b

theorem noColl_of_not_collQ {Q D α : Type} [DecidableEq Q] (Cm : OC Q D α) (H : Q → D) (hc : ¬ CollQ Cm H) :
    NoCollL (Cm.runLog H).2 := by
  have hnc : ∀ a ∈ OC.queries H Cm, ∀ b ∈ OC.queries H Cm, a ≠ b → H a ≠ H b :=
    fun a ha b hb hab hH => hc ⟨a, ha, b, hb, hab, hH⟩
  intro a ha b hb hab
  rw [OC.runLog_answer H Cm a ha, OC.runLog_answer H Cm b hb]
  exact hnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab

/-- **A guarded cover is a cover into `Xw ∨ X ∨ ¬ N`.** -/
theorem liftCov {P Xw X N Xw2 : Prop} (h2 : Xw2 ↔ (Xw ∨ X ∨ ¬ N)) (h : ¬ X → N → P ∨ Xw) : P ∨ Xw2 := by
  by_cases hx : X
  · exact Or.inr (h2.mpr (Or.inr (Or.inl hx)))
  by_cases hn : N
  · rcases h hx hn with hp | hw
    · exact Or.inl hp
    · exact Or.inr (h2.mpr (Or.inl hw))
  · exact Or.inr (h2.mpr (Or.inr (Or.inr hn)))

/-- The side split: a side sum within `s' + e` and the old right-hand side at `s'` give the new one plus `e`. -/
theorem fold4 {a s s' e x c r : ℝ≥0∞} (hs : s ≤ s' + e) (hr : a + s' + x ≤ r) : a + s + x + c ≤ r + e + c := by
  have h1 : a + s + x ≤ r + e :=
    calc a + s + x ≤ a + (s' + e) + x := add_le_add (add_le_add le_rfl hs) le_rfl
      _ = (a + s' + x) + e := by ring
      _ ≤ r + e := add_le_add hr le_rfl
  exact add_le_add h1 le_rfl

end Base

/-! ## 1. The chain bound with the collision in its event -/

section LFRc

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF forestOC forestOC_bounded runF fLen
  chainOC_queries_prefix chainOC_queries_sub_forest gpos_append_shift gpos_append_left chgF_of_mem chgF_of_ldec_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT sumT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg eF_sumSg sumSg_cR_le sumSg_cT_le sumSg_other)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt repStepQ gR chg_rep_le vTotF_eq_sum chgV_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW vSumFrom_sum vSumFrom_mono vSumFrom_zeroW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ budB budN)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL eFL eRB vTotFL badFL chgFL badFL_prob_le
  chgFL_forest_le ctInW ctInW_disj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (traceBackF_uniq)
open scoped ENNReal
open Finset
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL

variable {W ι It Q D α : Type} [Fintype W] [DecidableEq Q] [DecidableEq D]

/-- **`CBSegL.run_chain_sound_LFR` with the run log's collision in its event** (same bound; the proof's union already
covers `CollQ`). -/
theorem run_chain_sound_LFRc [Fintype Q] [Fintype D] [Nonempty D]
    (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w P τ → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w P τ → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (chs : α → List (ι × List It)) (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (qa bV : ℕ) {β : Type} (A : OC Q D β) (hA : A.Bounded qa) (V : β → OC Q D α)
    (hV : ∀ b, (V b).Bounded bV)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e →
      C.ldec e.1 = none ∨ t ∈ X H ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (B : ℝ≥0∞) (hB : ∀ H, vTotFL C S eSup H [] (rep H ++ chs (OC.run H (A.bind V))) ≤ B)
    (Xg : (Q → D) → Prop)
    (hcov : ∀ w H P τ qs pre it post,
      ¬ Xg H → NoCollL (OC.runLog H (runF C S (A.bind V) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (A.bind V)) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C S (A.bind V) chs)).2 →
      Wd.inW w P τ) :
    prH (fun H => ¬ Xg H ∧ ((∃ w,
        ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H []
              (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
          ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
        ∨ CollQ (runF C S (A.bind V) chs) H))
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B
          + collBound (qa + bV + nV) D + collBound (qa + bV + nV + 1) D := by
  classical
  set T := qa + bV + nV with hT
  set Cm := runF C S (A.bind V) chs with hCmdef
  have hCm : Cm.Bounded T :=
    ((hA.bind hV).bind (fun o => (forestOC_bounded C S (chs o)).mono (hnV o))).mono (by omega)
  have hW := wideHit_prob_le_pos Cm T hCm (C.wdF S) (C.nxF S) (C.widePtsF_injective S)
    (badFL C S Wd ℓ) (chgFL C Wd ℓ)
    (fun P y => badFL_prob_le C S Wd ℓ hround P y) ((qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B)
    (fun H => (chgFL_bind_sum_le C S Wd eSup heSup ℓ εmax hF A qa hA V chs hℓ rep hℓr X nX hX hpos hrep T H).trans
      (add_le_add le_rfl (hB H)))
  have hcoll := collision_prob_le Cm T hCm
  have hgs := freshHitQ_prob_le_gen Cm T hCm C.tgtF (fun t => t + 1) (fun P y => C.tgtF_card P y)
  have hsum : ∀ n : ℕ, ∑ t ∈ range n, (t + 1) = (n + 1) * (n + 1 - 1) / 2 := fun n => by
    rw [← Finset.sum_range_id (n + 1)]
    simp [Finset.sum_range_succ']
  rw [hsum T] at hgs
  have hsub : {H : Q → D | ¬ Xg H ∧ ((∃ w,
        ¬ Wd.St w (Cm.runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
          ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
        ∨ CollQ Cm H)}
      ⊆ ({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
        ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2} := by
    rintro H ⟨hXg, hor⟩
    by_cases hg : FreshHitQ C.tgtF (Cm.runLog H).2
    · exact Or.inr hg
    by_cases hc : ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b
    · exact Or.inl (Or.inr hc)
    obtain ⟨w, hns, hs⟩ := hor.resolve_right hc
    refine Or.inl (Or.inl ?_)
    have hnc : ∀ a ∈ OC.queries H Cm, ∀ b ∈ OC.queries H Cm, a ≠ b → H a ≠ H b :=
      fun a ha b hb hab hH => hc ⟨a, ha, b, hb, hab, hH⟩
    have hncL : NoCollL (Cm.runLog H).2 := by
      intro a ha b hb hab
      rw [OC.runLog_answer H Cm a ha, OC.runLog_answer H Cm b hb]
      exact hnc a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb) hab
    set E := C.toEnc (Wd.root w) with hEdef
    have hg' : ¬ FreshHitQ E.chainTargets (Cm.runLog H).2 := by rw [hEdef, C.tgtF_eq]; exact hg
    set L := (Cm.runLog H).2 with hLdef
    have hL : ∀ e ∈ L, e.2 = H e.1 := OC.runLog_answer H Cm
    set hds := Wd.heads w (OC.run H (A.bind V)) with hhds
    set its := hds.flatMap S.items with hits
    set s := Wd.s w with hsdef
    obtain ⟨hd, hdmem, hdpre⟩ := hwin w (OC.run H (A.bind V))
    have hitspre : its <+: hd.flatMap S.items := by
      obtain ⟨r, hr⟩ := hdpre
      exact ⟨r.flatMap S.items, by rw [hits, ← List.flatMap_append, hr]⟩
    have hqV : ∀ y ∈ OC.queries H (E.chainOC its), y ∈ L.map Prod.fst := by
      intro y hy
      have h1 := chainOC_queries_prefix E H hitspre y hy
      have h2 := chainOC_queries_sub_forest C S H (chs (OC.run H (A.bind V))) (Wd.root w, hd) hdmem y h1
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
      · rw [List.mem_singleton] at hz; rw [hz]; exact List.mem_cons_self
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
    have hPnc : ∀ a ∈ (L.take t).map Prod.fst, ∀ b ∈ (L.take t).map Prod.fst, a ≠ b → H a ≠ H b :=
      fun a ha b hb => hnc a (mem_of_mem_take_map ha) b (mem_of_mem_take_map hb)
    have hord : ∀ z ∈ qs', z ∈ (L.take t).map Prod.fst := E.chain_ordered H hL hg' hc' hq'L it ht rfl
    have hinW : Wd.inW w (L.take t) τ' :=
      hcov w H (L.take t) τ' qs' (hds.take s ++ pre) it post hXg hncL hc' hhds_split
        (by rw [List.length_append, hlen_hd]; omega) hτ'0 hord (List.take_prefix t L)
    have hwd : C.wdF S y = S.wd it := C.wdF_link S _ it
    have hnx : C.nxF S y = E.stepNx S it := C.nxF_link S (Wd.root w) _ it
    have htb := C.traceBackF_chain H hPL hPnc (Wd.root w) hc' hord (ℓ - τ'.length)
    rw [show τ'.length + 1 + (ℓ - τ'.length) = ℓ + 1 by omega] at htb
    refine ⟨t, (y, e2), ht, hfirst, ?_, hfirst, ?_, ?_⟩
    · intro j
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero => rw [widePts_zero]; exact hfirst
      | succ i =>
        have hi : i + 1 < S.wd it := hwd ▸ hj
        rw [widePts_succ]; simp only [wideVals]; rw [hnx]
        intro hmem
        obtain ⟨e', he'mem, he'1⟩ := List.mem_map.mp hmem
        obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.mp he'mem
        rw [List.getElem?_take] at ht'
        split_ifs at ht' with htt'
        set f := Sound.stepItem S.cont it with hf
        have hc'' := E.chain_chainFrom H ((List.range (i + 1)).map f) τ' qs' hc'
        have hpre_items : S.items it = (List.range (i + 1)).map f
            ++ (List.range (S.wd it - (i + 1))).map (fun j => f (i + 1 + j)) := by
          rw [Steps.items, ← hf]
          conv_lhs => rw [show S.wd it = (i + 1) + (S.wd it - (i + 1)) by omega]
          rw [List.range_add, List.map_append, List.map_map]
          rfl
        have hpq : ∀ z ∈ OC.queries H (E.chainOCFrom (H E.start) τ' ((List.range (i + 1)).map f)),
            z ∈ OC.queries H (E.chainOCFrom (H E.start) τ' (S.items it)) := by
          intro z hz; rw [hpre_items, E.chainOCFrom_queries_append]; exact List.mem_append_left _ hz
        have hq''L : ∀ z ∈ qs' ++ OC.queries H (E.chainOCFrom (H E.start) τ' ((List.range (i + 1)).map f)),
            z ∈ L.map Prod.fst := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hq'L z hz
          · exact hstepL z (hpq z hz)
        have hlast : E.lastD H (E.chainFrom H τ' ((List.range (i + 1)).map f))
            = wideValsN H y (E.stepNx S it) i := by
          rw [E.chainFrom_stepPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, Steps.ents,
            Sound.zipItems_snoc, ← List.append_assoc, ChainEnc.lastD_snoc]
        have hpt : e'.1 = E.link (E.lastD H (E.chainFrom H τ' ((List.range (i + 1)).map f))) (f (i + 1)) := by
          rw [he'1, hlast]; rfl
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
      refine ⟨E.lastD H τ', it, Wd.root w, τ', C.ldec_link _ _, htb,
        ⟨hds.take s ++ pre, by rw [hτ'0, E.chainFrom_nil_map_fst]⟩, w, rfl, hinW,
        fun h => hns' (hst.1.mp h), (hst.2 it _).mpr ?_⟩
      rw [hvals]
      exact hs'
  calc prH (fun H => ¬ Xg H ∧ ((∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
        ∨ CollQ Cm H))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.tgtF (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end LFRc

/-! ## 2. The engine with guarded covers -/

section EngS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock Role BlockCfg)
open ZK60.ProtocolClassify (RtPart RtInc ClsHdrW ClsStmt prH_mono)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv (jcProver)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD jwGood iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB (jwGood_of_goodB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstR (prH_orR_le prH_exists_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 jwGoodB_of_good4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 jwin5_card cb5_first_cover jwGood4_of_good5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ sgJ sumRB sumT onT capJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg sumSg_cR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT wdCT_inW_imp eSupJ eFL_wdCT_le_eSupJ eFL_wdCT_le
  run_chain_sound_LFR hBL_pfx hBRL_J_CT ctInW_wdCT_disj fxCT_ok fxCT_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB capS capN εJ budN sideN emaxJ_units constJ_le rhsJ_le
  budJ_eq collJ_le u33 sumRB_le sumT_eq sumRBn_capN sumTn_capN fxConstJ_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JChainD jcEvB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW cbHcsIOW cbW_runLog cbW_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ vOCJs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH verifyReceiptH_adapt fxAt_some
  fxConst_fail fxStmtW)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin evWin_hEv bndOf bindJ_cover)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL eFL vTotFL ctInW ctInW_disj ctInW_cov)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4 haccJH4 jcBrHAt_of_base jrelD_b4_iff
  jrelD_of_good5At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc vOCJsF_log vOCJsF_bounded runPF_proj runPF_run)

/-- **`FinJ4F.run_sound_coverLR` with guarded covers**: `hacc` may assume `¬ Xg` and `NoCollL` of the run log. -/
theorem run_sound_coverLRS {W ι It Q D α β : Type} [Fintype W] [Fintype Q] [DecidableEq Q]
    [Fintype D] [Nonempty D] [DecidableEq D]
    (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w P τ → (∃ hs : List It, τ.map Prod.fst = hs.flatMap S.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | Wd.St w P (τ ++ S.ents it (List.ofFn b))}
        ≤ Wd.e w τ it)
    (hstab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w P τ → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
          (Wd.St w P (τ ++ S.ents it ds) ↔ Wd.St w P' (τ ++ S.ents it ds)))
    (chs : α → List (ι × List It)) (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen S (chs o) ≤ nV)
    (qa bV : ℕ) (A : OC Q D β) (hA : A.Bounded qa) (V : β → OC Q D α) (hV : ∀ b, (V b).Bounded bV)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e → C.ldec e.1 = none ∨ t ∈ X H
      ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (B : ℝ≥0∞) (hB : ∀ H : Q → D, vTotFL C S eSup H [] (rep H ++ chs ((A.bind V).run H)) ≤ B)
    (Xg : (Q → D) → Prop)
    (hcov : ∀ w H P τ qs pre it post,
      ¬ Xg H → NoCollL (OC.runLog H (runF C S (A.bind V) chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (A.bind V)) = pre ++ it :: post →
      Wd.s w ≤ pre.length → τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C S (A.bind V) chs)).2 →
      Wd.inW w P τ)
    (Acc : (Q → D) → Prop) (GoodW Ev Xw : W → (Q → D) → Prop)
    (hEv : ∀ w H, Ev w H →
      ¬ Wd.St w ((runF C S (runP A V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H []
            (((Wd.heads w ((runP A V).run H)).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w ((runF C S (runP A V) chs).runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w ((runP A V).run H)).flatMap S.items)))
    (hacc : ∀ w H, Acc H → ¬ Xg H → NoCollL (OC.runLog H (runF C S (A.bind V) chs)).2 → ¬ GoodW w H →
      Ev w H ∨ Xw w H) :
    prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + B + collBound (qa + bV + nV) D
        + collBound (qa + bV + nV + 1) D + ∑ w, prH (Xw w) + prH Xg := by
  classical
  have hrep' : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst := fun H => hrep H
  have hmain := run_chain_sound_LFRc C S Wd eSup heSup εmax hF hround hstab chs hwin ℓ hℓ nV hnV qa bV A hA V hV
    rep hℓr X nX hX hpos hrep' B hB Xg hcov
  have hsub : prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H)
      ≤ prH (fun H =>
          ((¬ Xg H ∧ ((∃ w,
              ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
                  ((C.toEnc (Wd.root w)).chainFrom H []
                    (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
                ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
                  ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
              ∨ CollQ (runF C S (A.bind V) chs) H))
            ∨ ∃ w, Xw w H) ∨ Xg H) := by
    refine prH_mono (fun H hH => ?_)
    by_cases hxg : Xg H
    · exact Or.inr hxg
    · obtain ⟨hac, hng⟩ := hH
      obtain ⟨w, hw⟩ := not_forall.mp hng
      by_cases hc : CollQ (runF C S (A.bind V) chs) H
      · exact Or.inl (Or.inl ⟨hxg, Or.inr hc⟩)
      have hncL : NoCollL (OC.runLog H (runF C S (A.bind V) chs)).2 := noColl_of_not_collQ _ H hc
      rcases hacc w H hac hxg hncL hw with he | hx
      · exact Or.inl (Or.inl ⟨hxg, Or.inl ⟨w, hEv w H he⟩⟩)
      · exact Or.inl (Or.inr ⟨w, hx⟩)
  refine hsub.trans ((prH_orR_le _ _).trans (add_le_add ?_ le_rfl))
  exact (prH_orR_le _ _).trans (add_le_add hmain (prH_exists_le Xw))

end EngS

/-! ## Non-vacuity -/

/-- `liftCov` on `Bool` data: the guarded cover's conclusion holds (`P := b = true`, `X := False`, `N := True`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := (b = true) ∨ (False ∨ False ∨ ¬ True)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, liftCov Iff.rfl (fun _ _ => Or.inl rfl)⟩

/-- **Failure control**: at `b = false` the conclusion fails (no window event, no side event), so the cover's
premise is load-bearing. -/
theorem fx_unguarded_fails : ¬ ((false = true) ∨ (False ∨ False ∨ ¬ True)) := by simp

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunSGE
