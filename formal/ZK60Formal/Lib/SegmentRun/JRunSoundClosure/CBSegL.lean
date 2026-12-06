/-
D102 step 7, lane J7 closure (Closure B, Session 9): **the log-reading `WinsL` / `eSup` / `ctInW` bridge for
`CBSeg` and `JWin5`** (`FINDING 16` in `CLOSURE_B_RECORD.md`).

`RunFSLog.run_chain_sound_L` requires all windows on the same root to be pairwise disjoint (`hdisj`), which fails on
`c_R` (within a block's `.m`/`.sc`/`.rel`/`.lk`/`.io` windows and stage `lk`/`sd` windows) and on `c_T` between
`.first` and `.later`. However, `RunFSLog.chgFL_sum_le` and `RunFSLog.badFL_prob_le` do NOT require `hdisj`; they only
need a pointwise bound `hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax` and a log-independent envelope
`heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it`.

This module provides:
1. **`vTotFL` prefix and `BvJ` compatibility**: `eRB_mono`, `vTotFL_mono`, `vTotFL_append`, `vTotFL_pfx_zero`,
   `vTotFL_pfx`, `hBL_pfx` (mirroring `BvJ.lean` for `RunFSLog.vTotFL`);
2. **Log-reading chain soundness with replay splitting and no `hdisj`**: `chgVL_le`, `chgFL_bind_sum_le`, and
   `run_chain_sound_LFR` (combining `RunFSLog` and `ChgJ.run_chain_sound_FR`, replacing `hdisj` with `hF`);
3. **The `JWin5` + `ctInW` bridge (`wdCT`, `eSupJ`)**: wraps a `Wins JWin5 ...` family into `WinsL` by intersecting
   both `.first` and `.later` windows on `c_T` with a block-disjoint predicate `ctP` (instantiated via `ctInW` and
   `ctInW_wdCT_disj`), proving:
   * `eFL_wdCT_le_eSupJ` (charges each `c_T` chain at most 1x for `.first` + 1x for `.later` instead of 26x);
   * `eFL_wdCT_le` (bounded by `max (sumSg (rtJ cR cT) sgJB ε cR) (sumT ε)`, matching `CBSeg.hF_JS`);
4. **`RepJ` and `ConstJ` compatibility (`hBRL_repJ_CT`, `hBRL_J_CT`)**: bounds `vTotFL C S (eSupJ ...) H [] (repJ ...)`
   by `∑ w, (budN w : ℝ≥0∞) * uJ` (`1x` per block on `c_T`, matching `ConstJ.sum_budN`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a two-block toy `Wins` family on `JWin5` with uniform `c_T` cap `1`
and a block-disjoint predicate `ctP k P τ ↔ (k.1 = 0 ∧ P = [])`, `eFL (wdCT ...)` is at most `2` (1x `.first` + 1x
`.later`), while `eFL` at `P = []` on the unwrapped `WinsL.ofWins` is `52` (`26 * 2 > 2`), showing that `ctP` strictly
eliminates the 26x multiplicity.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RunFSLog
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSeg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BvJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL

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

/-! ## 1. `vTotFL` monotonicity, append, and `BvJ` prefix compatibility -/

section BvCompat

variable {ι It Q D : Type}

theorem eRB_mono (S : Steps It) {e₁ e₂ : ι → List (It × D) → It → ℝ≥0∞}
    (h : ∀ c τ it, e₁ c τ it ≤ e₂ c τ it) (prev : List (ι × List It)) (c : ι)
    (τ : List (It × D)) (it : It) :
    eRB S e₁ prev c τ it ≤ eRB S e₂ prev c τ it := by
  classical
  unfold eRB
  split_ifs
  · exact le_rfl
  · exact h c τ it

theorem vTotFL_mono (C : ChainEncF ι It Q D) (S : Steps It) {e₁ e₂ : ι → List (It × D) → It → ℝ≥0∞}
    (h : ∀ c τ it, e₁ c τ it ≤ e₂ c τ it) (H : Q → D) :
    ∀ (prev l : List (ι × List It)), vTotFL C S e₁ H prev l ≤ vTotFL C S e₂ H prev l
  | _, [] => le_rfl
  | prev, p :: rest => by
    simp only [vTotFL]
    exact add_le_add
      (vSumFrom_mono (C.toEnc p.1) (eRB S e₁ prev p.1) (eRB S e₂ prev p.1) H
        (fun τ it => eRB_mono S h prev p.1 τ it) [] (p.2.flatMap S.items))
      (vTotFL_mono C S h H (prev ++ [p]) rest)

theorem vTotFL_append (C : ChainEncF ι It Q D) (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞)
    (H : Q → D) : ∀ (prev l₁ l₂ : List (ι × List It)),
    vTotFL C S eSup H prev (l₁ ++ l₂) = vTotFL C S eSup H prev l₁ + vTotFL C S eSup H (prev ++ l₁) l₂
  | prev, [], l₂ => by simp [vTotFL]
  | prev, p :: l₁, l₂ => by
    simp only [List.cons_append, vTotFL]
    rw [vTotFL_append C S eSup H (prev ++ [p]) l₁ l₂]
    simp only [List.append_assoc, List.singleton_append, add_assoc]

theorem vTotFL_eq_vTotF {W α : Type} [Fintype W] (C : ChainEncF ι It Q D) (S : Steps It)
    (Wd : Wins W ι It Q D α) (eSup : ι → List (It × D) → It → ℝ≥0∞)
    (he : ∀ c τ it, RunFS.eF Wd c τ it = eSup c τ it) (H : Q → D) :
    ∀ (prev l : List (ι × List It)), RunFS.vTotF C S Wd H prev l = vTotFL C S eSup H prev l
  | _, [] => rfl
  | prev, p :: rest => by
    simp only [RunFS.vTotF, vTotFL]
    congr 1
    · congr 1
      funext τ it
      simp only [RunFS.eR, eRB]
      split_ifs
      · rfl
      · exact he p.1 τ it
    · exact vTotFL_eq_vTotF C S Wd eSup he H (prev ++ [p]) rest

private theorem vSumFrom_zero_on (E : ChainEnc It Q D)
    (e : List (It × D) → It → ℝ≥0∞) (H : Q → D) :
    ∀ (τ0 : List (It × D)) (its : List It),
      (∀ τ it, (∃ u, τ0.map Prod.fst ++ its = τ.map Prod.fst ++ [it] ++ u) → e τ it = 0) →
      E.vSumFrom e H τ0 its = 0
  | _, [], _ => rfl
  | τ0, it :: its, h => by
    have h0 : e τ0 it = 0 := h τ0 it ⟨its, by simp⟩
    have h1 : E.vSumFrom e H (τ0 ++ [(it, H (E.link (E.lastD H τ0) it))]) its = 0 := by
      refine vSumFrom_zero_on E e H _ its (fun τ it' ⟨u, hu⟩ => h τ it' ⟨u, ?_⟩)
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] at hu
      simpa [List.append_assoc, List.cons_append] using hu
    simp [ChainEnc.vSumFrom, h0, h1]

/-- **Every prefix of a listed chain pays zero `vTotFL` against `prev` containing that chain.** -/
theorem vTotFL_pfx_zero (C : ChainEncF ι It Q D) (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞)
    (H : Q → D) (prev : List (ι × List It)) : ∀ (c : ι) (hd qhd : List It),
    (c, qhd) ∈ prev → hd.flatMap S.items <+: qhd.flatMap S.items →
    (C.toEnc c).vSumFrom (eRB S eSup prev c) H [] (hd.flatMap S.items) = 0 := by
  intro c hd qhd hmem hpfx
  classical
  refine vSumFrom_zero_on (C.toEnc c) (eRB S eSup prev c) H [] (hd.flatMap S.items) (fun τ it hτ => ?_)
  unfold eRB
  rw [ite_eq_left]
  refine ⟨(c, qhd), hmem, rfl, ?_⟩
  obtain ⟨u, hu⟩ := hτ
  simp only [List.map_nil, List.nil_append, List.append_assoc] at hu
  have h1 : τ.map Prod.fst ++ [it] <+: hd.flatMap S.items :=
    ⟨u, by simpa [List.append_assoc] using hu.symm⟩
  exact h1.trans hpfx

/-- **Any list of chains whose items are prefixes of `prev` pays zero `vTotFL`.** -/
theorem vTotFL_pfx (C : ChainEncF ι It Q D) (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞)
    (H : Q → D) : ∀ (prev l : List (ι × List It)),
    (∀ p ∈ l, ∃ q ∈ prev, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items) →
    vTotFL C S eSup H prev l = 0
  | _, [], _ => rfl
  | prev, p :: rest, h => by
    obtain ⟨q, hqmem, hqc, hqpfx⟩ := h p List.mem_cons_self
    have hqeq : q = (p.1, q.2) := by
      cases q; simp only at hqc; subst hqc; rfl
    rw [hqeq] at hqmem
    simp only [vTotFL, vTotFL_pfx_zero C S eSup H prev p.1 p.2 q.2 hqmem hqpfx, zero_add]
    exact vTotFL_pfx C S eSup H (prev ++ [p]) rest (fun p' hp' => by
      obtain ⟨q', hq'm, hq'c, hq'p⟩ := h p' (List.mem_cons_of_mem _ hp')
      exact ⟨q', List.mem_append_left _ hq'm, hq'c, hq'p⟩)

/-- **`BvJ.hB_pfx` for `vTotFL`:** appending `chs (o G)` whose chains are prefixes of `rep G` adds zero charge. -/
theorem hBL_pfx {α : Type} (C : ChainEncF ι It Q D) (S : Steps It) (eSup : ι → List (It × D) → It → ℝ≥0∞)
    (rep : (Q → D) → List (ι × List It)) (chs : α → List (ι × List It)) (o : (Q → D) → α) (BR : ℝ≥0∞)
    (hpfx : ∀ G p, p ∈ chs (o G) → ∃ q ∈ rep G, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items)
    (hBR : ∀ G, vTotFL C S eSup G [] (rep G) ≤ BR) (G : Q → D) :
    vTotFL C S eSup G [] (rep G ++ chs (o G)) ≤ BR := by
  rw [vTotFL_append, List.nil_append, vTotFL_pfx C S eSup G (rep G) (chs (o G)) (hpfx G), add_zero]
  exact hBR G

end BvCompat

/-! ## 2. Replay-split charge bound and `run_chain_sound_LFR` (no `hdisj`) -/

section SoundL

variable {W ι It Q D α : Type} [Fintype W] [DecidableEq Q] [DecidableEq D]

private noncomputable def wdOfRep {ι It Q D : Type} (rs : List ι)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) : Wins (Fin rs.length) ι It Q D Unit where
  root i := rs[i]
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e i τ it := min (eSup rs[i] τ it) εmax

private theorem eF_wdOfRep_le {ι It Q D : Type} (rs : List ι) (hnodup : rs.Nodup)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (c : ι) (τ : List (It × D)) (it : It) :
    RunFS.eF (wdOfRep rs eSup εmax : Wins (Fin rs.length) ι It Q D Unit) c τ it ≤ εmax := by
  classical
  let WdS : Wins (Fin rs.length) ι It Q D Unit := wdOfRep rs eSup εmax
  show RunFS.eF WdS c τ it ≤ εmax
  unfold RunFS.eF
  by_cases hc : c ∈ rs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [WdS, wdOfRep]
    · intro j _ hj
      rw [ite_eq_right]
      intro ⟨hr, _⟩
      exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hr)) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ j : Fin rs.length,
        (if WdS.root j = c ∧ WdS.inW j (τ.map Prod.fst) then WdS.e j τ it else 0) = 0 := by
      intro j
      rw [ite_eq_right]
      intro h
      exact absurd (h.1 ▸ List.getElem_mem j.2) hc
    rw [Finset.sum_congr rfl (fun j _ => hzero j), Finset.sum_const_zero]
    exact zero_le

private theorem eF_wdOfRep_eq {ι It Q D : Type} (rs : List ι) (hnodup : rs.Nodup)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞) (c : ι) (hc : c ∈ rs)
    (τ : List (It × D)) (it : It) :
    RunFS.eF (wdOfRep rs eSup εmax : Wins (Fin rs.length) ι It Q D Unit) c τ it = min (eSup c τ it) εmax := by
  classical
  let WdS : Wins (Fin rs.length) ι It Q D Unit := wdOfRep rs eSup εmax
  show RunFS.eF WdS c τ it = min (eSup c τ it) εmax
  unfold RunFS.eF
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp [WdS, wdOfRep]
  · intro j _ hj
    rw [ite_eq_right]
    intro ⟨hr, _⟩
    exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hr)) hj
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem vTotF_wdOfRep_le {ι It Q D : Type} (C : ChainEncF ι It Q D) (S : Steps It)
    (rs : List ι) (hnodup : rs.Nodup) (eSup : ι → List (It × D) → It → ℝ≥0∞) (εmax : ℝ≥0∞)
    (H : Q → D) : ∀ (prev l : List (ι × List It)), (∀ p ∈ l, p.1 ∈ rs) →
    RunFS.vTotF C S (wdOfRep rs eSup εmax : Wins (Fin rs.length) ι It Q D Unit) H prev l
      ≤ vTotFL C S eSup H prev l
  | _, [], _ => le_rfl
  | prev, p :: rest, hl => by
    simp only [RunFS.vTotF, vTotFL]
    refine add_le_add ?_ (vTotF_wdOfRep_le C S rs hnodup eSup εmax H (prev ++ [p]) rest
      (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
    refine vSumFrom_mono (C.toEnc p.1) _ (eRB S eSup prev p.1) H (fun τ it => ?_) [] (p.2.flatMap S.items)
    classical
    simp only [RunFS.eR, eRB]
    split_ifs
    · exact le_rfl
    · rw [eF_wdOfRep_eq rs hnodup eSup εmax p.1 (hl p List.mem_cons_self)]
      exact min_le_left _ _

private theorem chgFL_le_of_eFL (C : ChainEncF ι It Q D) (Wd : WinsL W ι It Q D α) (ℓ : ℕ)
    (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax) (P : List (Q × D)) (y : Q) :
    chgFL C Wd ℓ P y ≤ εmax := by
  unfold chgFL
  split_ifs
  · split
    · exact zero_le
    · split
      · exact zero_le
      · exact hF _ _ _ _
  · exact zero_le

private theorem repAt_trace_root (C : ChainEncF ι It Q D) (S : Steps It) (H : Q → D)
    (rep : List (ι × List It)) {P : List (Q × D)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) {y : Q} (hrep : RepAt C S H rep P y)
    {d : D} {it : It} (hld : C.ldec y = some (d, it)) {f : ℕ} {c' : ι} {τ' : List (It × D)}
    (htb : C.traceBackF P f d = some (c', τ')) :
    c' ∈ rep.map Prod.fst ∧ C.traceBackF P f d = some (c', τ') := by
  obtain ⟨j, c, hds, m, it', hj, hm, hy, hqs⟩ := hrep
  have hlink : C.ldec (C.link ((C.toEnc c).lastD H
      ((C.toEnc c).chainFrom H [] ((hds.flatMap S.items).take m))) it')
      = some ((C.toEnc c).lastD H ((C.toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)), it') :=
    C.ldec_link _ _
  rw [← hy, hld] at hlink
  injection hlink with hpair
  have hd : d = (C.toEnc c).lastD H ((C.toEnc c).chainFrom H [] ((hds.flatMap S.items).take m)) :=
    (Prod.mk.inj hpair).1
  have hch := (C.toEnc c).chain_chainFrom H ((hds.flatMap S.items).take m) [] [(C.toEnc c).start]
    ChainEnc.Chain.nil
  have hc' := traceBackF_uniq C H hP hnc (fun e he => he) c hch hqs f
  rw [← hd, htb] at hc'
  rcases hc' with hnone | hsome
  · cases hnone
  · injection hsome with hct
    have hc_eq : c' = c := (Prod.mk.inj hct).1
    subst hc_eq
    refine ⟨List.mem_map.mpr ⟨(c', hds), List.mem_of_getElem? hj, rfl⟩, htb⟩

/-- **Replay-split charge bound for `chgFL`** (generalizing `ChgJ.chgV_le` to log-reading windows `WinsL`
without `hdisj`). -/
theorem chgVL_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (ℓ : ℕ) (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    (H : Q → D) (LA LV : List (Q × D)) (hLA : ∀ e ∈ LA, e.2 = H e.1) (hLV : ∀ e ∈ LV, e.2 = H e.1)
    (rep : List (ι × List It)) (hℓ : ∀ p ∈ rep, (p.2.flatMap S.items).length ≤ ℓ) (X : Finset ℕ)
    (hpos : ∀ t e, LV[t]? = some e →
      C.ldec e.1 = none ∨ t ∈ X ∨ RepAt C S H rep (LA ++ LV.take t) e.1) :
    ∑ t ∈ range LV.length, gpos (fun P y => chgFL C Wd ℓ (LA ++ P) y) LV t
      ≤ (X.card : ℝ≥0∞) * εmax + vTotFL C S eSup H [] rep := by
  let rs := @List.dedup ι (Classical.decEq ι) (rep.map Prod.fst)
  have hnodup : rs.Nodup := @List.nodup_dedup ι (Classical.decEq ι) _
  let WdS : Wins (Fin rs.length) ι It Q D Unit := wdOfRep rs eSup εmax
  set gL := gpos (fun P y => chgFL C Wd ℓ (LA ++ P) y) LV with hgL
  set gS := gpos (fun P y => RunFS.chgF C WdS ℓ (LA ++ P) y) LV with hgS
  rw [← Finset.sum_filter_add_sum_filter_not (range LV.length) (fun t => t ∈ X)]
  refine add_le_add ?_ ?_
  · calc ∑ t ∈ (range LV.length).filter (fun t => t ∈ X), gL t
        ≤ ∑ _t ∈ (range LV.length).filter (fun t => t ∈ X), εmax := Finset.sum_le_sum (fun t _ => by
          rw [hgL]; unfold gpos; split
          · exact chgFL_le_of_eFL C Wd ℓ εmax hF _ _
          · exact zero_le)
      _ = (((range LV.length).filter (fun t => t ∈ X)).card : ℝ≥0∞) * εmax := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ≥0∞) * εmax :=
          mul_le_mul' (by exact_mod_cast Finset.card_le_card (fun t ht => (Finset.mem_filter.mp ht).2)) le_rfl
  · set R := (range LV.length).filter (fun t => ¬ t ∈ X) with hR
    have hleS : ∀ t ∈ R, gL t ≤ gS t := by
      intro t ht
      have htl : t < LV.length := mem_range.mp (mem_filter.mp ht).1
      have htX : ¬ t ∈ X := (mem_filter.mp ht).2
      rw [hgL, hgS]
      unfold gpos
      rcases heq : LV[t]? with _ | e
      · rw [List.getElem?_eq_getElem htl] at heq
      · dsimp only
        rcases hpos t e heq with hld | htx | hrep
        · unfold chgFL
          split_ifs
          · rw [hld]; exact zero_le
          · exact zero_le
        · exact absurd htx htX
        · unfold chgFL RunFS.chgF
          split_ifs with hcond
          · cases hld : C.ldec e.1 with
            | none => exact zero_le
            | some p =>
              dsimp only
              cases htb : C.traceBackF (LA ++ LV.take t) (ℓ + 1) p.1 with
              | none => exact zero_le
              | some r =>
                have hPans : ∀ a ∈ LA ++ LV.take t, a.2 = H a.1 := fun a ha => by
                  rcases List.mem_append.mp ha with ha | ha
                  · exact hLA a ha
                  · exact hLV a (List.mem_of_mem_take ha)
                have hmem : r.1 ∈ rs := by
                  show r.1 ∈ @List.dedup ι (Classical.decEq ι) (rep.map Prod.fst)
                  rw [@List.mem_dedup ι (Classical.decEq ι)]
                  exact (repAt_trace_root C S H rep hPans hcond.2 hrep hld htb).1
                dsimp only
                rw [eF_wdOfRep_eq rs hnodup eSup εmax r.1 hmem]
                exact le_min (heSup _ r.1 r.2 p.2) (hF _ r.1 r.2 p.2)
          · exact zero_le
    set R' := R.filter (fun t => gS t ≠ 0) with hR'
    have hent : ∀ t ∈ R', ∃ e, LV[t]? = some e ∧ gS t = RunFS.chgF C WdS ℓ (LA ++ LV.take t) e.1 := by
      intro t ht
      have htl : t < LV.length := mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
      refine ⟨LV[t], List.getElem?_eq_getElem htl, ?_⟩
      rw [hgS]; unfold gpos; rw [List.getElem?_eq_getElem htl]
    have key : ∀ t ∈ R', ∃ q ∈ range rep.length ×ˢ range ℓ, gS t ≤ gR C S WdS H [] rep q.1 q.2
        ∧ ∃ e, LV[t]? = some e ∧ repStepQ C S H rep q = some e.1 := by
      intro t ht
      obtain ⟨e, he, hge⟩ := hent t ht
      have htX : ¬ t ∈ X := (mem_filter.mp (mem_filter.mp ht).1).2
      have hne : RunFS.chgF C WdS ℓ (LA ++ LV.take t) e.1 ≠ 0 := by rw [← hge]; exact (mem_filter.mp ht).2
      have hP : ∀ e' ∈ LA ++ LV.take t, e'.2 = H e'.1 := fun e' he' => by
        rcases List.mem_append.mp he' with h | h
        · exact hLA e' h
        · exact hLV e' (List.mem_of_mem_take h)
      rcases hpos t e he with h0 | hX | hR0
      · exact absurd (chgF_of_ldec_none C WdS ℓ h0) hne
      · exact absurd hX htX
      · obtain ⟨q, hqU, hqle, hqs⟩ := chg_rep_le C S WdS ℓ H rep hℓ _ hP e.1 hR0 hne
        exact ⟨q, hqU, hge ▸ hqle, e, he, hqs⟩
    classical
    choose! φ hφU hφle hφq using key
    have hfirst : ∀ t ∈ R', ∀ e, LV[t]? = some e → e.1 ∉ (LA ++ LV.take t).map Prod.fst := by
      intro t ht e he hm
      obtain ⟨e', he', hge⟩ := hent t ht
      rw [he] at he'; cases he'
      exact (mem_filter.mp ht).2 (by rw [hge]; exact chgF_of_mem C WdS ℓ hm)
    have hinj : Set.InjOn φ R' := by
      intro t ht t' ht' hφ
      obtain ⟨e, he, hs⟩ := hφq t ht
      obtain ⟨e', he', hs'⟩ := hφq t' ht'
      have hy : e'.1 = e.1 := Option.some.inj (by rw [← hs', ← hs, hφ])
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
    calc ∑ t ∈ R, gL t ≤ ∑ t ∈ R, gS t := Finset.sum_le_sum hleS
      _ = ∑ t ∈ R', gS t := (Finset.sum_filter_ne_zero R).symm
      _ ≤ ∑ t ∈ R', gR C S WdS H [] rep (φ t).1 (φ t).2 := Finset.sum_le_sum (fun t ht => hφle t ht)
      _ = ∑ q ∈ R'.image φ, gR C S WdS H [] rep q.1 q.2 :=
          (Finset.sum_image (f := fun q => gR C S WdS H [] rep q.1 q.2) hinj).symm
      _ ≤ ∑ q ∈ range rep.length ×ˢ range ℓ, gR C S WdS H [] rep q.1 q.2 :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hφU)
      _ = RunFS.vTotF C S WdS H [] rep := by rw [vTotF_eq_sum C S WdS H ℓ [] rep hℓ, Finset.sum_product]
      _ ≤ vTotFL C S eSup H [] rep :=
          vTotF_wdOfRep_le C S rs hnodup eSup εmax H [] rep (fun p hp => by
            show p.1 ∈ @List.dedup ι (Classical.decEq ι) (rep.map Prod.fst)
            rw [@List.mem_dedup ι (Classical.decEq ι)]
            exact List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- **Run-level charges along `A.bind V` followed by `forestOC`** (log-reading `WinsL` version of
`ChgJ.chgF_bind_sum_le`). -/
theorem chgFL_bind_sum_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : WinsL W ι It Q D α)
    (eSup : ι → List (It × D) → It → ℝ≥0∞) (heSup : ∀ P c τ it, eFL Wd P c τ it ≤ eSup c τ it)
    (ℓ : ℕ) (εmax : ℝ≥0∞) (hF : ∀ P c τ it, eFL Wd P c τ it ≤ εmax)
    {β : Type} (A : OC Q D β) (qa : ℕ) (hA : A.Bounded qa) (V : β → OC Q D α)
    (chs : α → List (ι × List It)) (hℓ : ∀ o, ∀ p ∈ chs o, (p.2.flatMap S.items).length ≤ ℓ)
    (rep : (Q → D) → List (ι × List It)) (hℓr : ∀ H, ∀ p ∈ rep H, (p.2.flatMap S.items).length ≤ ℓ)
    (X : (Q → D) → Finset ℕ) (nX : ℕ) (hX : ∀ H, (X H).card ≤ nX)
    (hpos : ∀ H t e, ((V (A.run H)).runLog H).2[t]? = some e →
      C.ldec e.1 = none ∨ t ∈ X H ∨ RepAt C S H (rep H) ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2.take t) e.1)
    (hrep : ∀ H, ∀ q ∈ rep H, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap S.items)),
      z ∈ ((A.runLog H).2 ++ ((V (A.run H)).runLog H).2).map Prod.fst)
    (n : ℕ) (H : Q → D) :
    ∑ t ∈ range n, gpos (chgFL C Wd ℓ) ((runF C S (A.bind V) chs).runLog H).2 t
      ≤ (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + vTotFL C S eSup H [] (rep H ++ chs ((A.bind V).run H)) := by
  set LA := (A.runLog H).2
  set LV := ((V (A.run H)).runLog H).2
  set LF := ((forestOC C S (chs ((A.bind V).run H))).runLog H).2
  have hL : ((runF C S (A.bind V) chs).runLog H).2 = LA ++ (LV ++ LF) := by
    rw [runF, OC.runLog_bind, OC.runLog_bind, List.append_assoc]
  have hkq : LA.length ≤ qa := OC.runLog_length_le H A qa hA
  rw [hL]
  calc ∑ t ∈ range n, gpos (chgFL C Wd ℓ) (LA ++ (LV ++ LF)) t
      ≤ ∑ t ∈ range (LA.length + (LV.length + n)), gpos (chgFL C Wd ℓ) (LA ++ (LV ++ LF)) t :=
        Finset.sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ t ∈ range LA.length, gpos (chgFL C Wd ℓ) (LA ++ (LV ++ LF)) t
          + (∑ t ∈ range LV.length, gpos (fun P y => chgFL C Wd ℓ (LA ++ P) y) (LV ++ LF) t
            + ∑ t ∈ range n, gpos (fun P y => chgFL C Wd ℓ ((LA ++ LV) ++ P) y) LF t) := by
        rw [Finset.sum_range_add, Finset.sum_range_add]
        congr 1
        congr 1
        · exact Finset.sum_congr rfl (fun t _ => gpos_append_shift _ _ _ t)
        · refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [gpos_append_shift, gpos_append_shift]
          simp only [List.append_assoc]
    _ = ∑ t ∈ range LA.length, gpos (chgFL C Wd ℓ) (LA ++ (LV ++ LF)) t
          + (∑ t ∈ range LV.length, gpos (fun P y => chgFL C Wd ℓ (LA ++ P) y) LV t
            + ∑ t ∈ range n, gpos (fun P y => chgFL C Wd ℓ ((LA ++ LV) ++ P) y) LF t) := by
        congr 2
        exact Finset.sum_congr rfl (fun t ht => gpos_append_left _ _ _ t (mem_range.mp ht))
    _ ≤ (qa : ℝ≥0∞) * εmax + (((nX : ℝ≥0∞) * εmax + vTotFL C S eSup H [] (rep H))
          + vTotFL C S eSup H (rep H) (chs ((A.bind V).run H))) := by
        refine add_le_add ?_ (add_le_add ?_ ?_)
        · calc ∑ t ∈ range LA.length, gpos (chgFL C Wd ℓ) (LA ++ (LV ++ LF)) t
              ≤ ∑ _t ∈ range LA.length, εmax := Finset.sum_le_sum (fun t _ => by
                unfold gpos
                split
                · exact chgFL_le_of_eFL C Wd ℓ εmax hF _ _
                · exact zero_le)
            _ = (LA.length : ℝ≥0∞) * εmax := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
            _ ≤ (qa : ℝ≥0∞) * εmax := mul_le_mul' (by exact_mod_cast hkq) le_rfl
        · refine (chgVL_le C S Wd eSup heSup ℓ εmax hF H LA LV (OC.runLog_answer H A)
              (OC.runLog_answer H (V (A.run H))) (rep H) (hℓr H) (X H) (hpos H)).trans ?_
          exact add_le_add (mul_le_mul' (by exact_mod_cast hX H) le_rfl) le_rfl
        · refine chgFL_forest_le C S Wd eSup heSup ℓ H (chs ((A.bind V).run H)) (rep H) (LA ++ LV) ?_
              (fun q hq z hz => hrep H q hq z hz) (hℓ _) n
          intro en hen
          rcases List.mem_append.mp hen with hen | hen
          · exact OC.runLog_answer H A en hen
          · exact OC.runLog_answer H (V (A.run H)) en hen
    _ = (qa : ℝ≥0∞) * εmax + (nX : ℝ≥0∞) * εmax + vTotFL C S eSup H [] (rep H ++ chs ((A.bind V).run H)) := by
        rw [vTotFL_append C S eSup H [] (rep H) (chs ((A.bind V).run H))]
        simp only [List.nil_append]
        ring

/-- **LOG-READING RUN-LEVEL FIAT–SHAMIR WITH REPLAY SPLITTING AND NO `hdisj`** (combining `RunFSLog`
and `ChgJ.run_chain_sound_FR`). -/
theorem run_chain_sound_LFR [Fintype Q] [Fintype D] [Nonempty D]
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
    prH (fun H => ¬ Xg H ∧ ∃ w,
        ¬ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H []
              (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
          ∧ Wd.St w ((runF C S (A.bind V) chs).runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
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
  have hsub : {H : Q → D | ¬ Xg H ∧ ∃ w,
        ¬ Wd.St w (Cm.runLog H).2
            ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
          ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items))}
      ⊆ ({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
          ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
        ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2} := by
    rintro H ⟨hXg, w, hns, hs⟩
    by_cases hg : FreshHitQ C.tgtF (Cm.runLog H).2
    · exact Or.inr hg
    by_cases hc : ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b
    · exact Or.inl (Or.inr hc)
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
  calc prH (fun H => ¬ Xg H ∧ ∃ w, ¬ Wd.St w (Cm.runLog H).2
          ((C.toEnc (Wd.root w)).chainFrom H [] (((Wd.heads w (OC.run H (A.bind V))).take (Wd.s w)).flatMap S.items))
        ∧ Wd.St w (Cm.runLog H).2 ((C.toEnc (Wd.root w)).chainFrom H [] ((Wd.heads w (OC.run H (A.bind V))).flatMap S.items)))
      ≤ (PMF.uniformOfFintype (Q → D)).toOuterMeasure
          (({H | WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2}
            ∪ {H | ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b})
            ∪ {H | FreshHitQ C.tgtF (Cm.runLog H).2}) := MeasureTheory.measure_mono hsub
    _ ≤ prH (fun H => WideHit (C.wdF S) (C.nxF S) (badFL C S Wd ℓ) H (Cm.runLog H).2)
          + prH (fun H => ∃ a ∈ OC.queries H Cm, ∃ b ∈ OC.queries H Cm, a ≠ b ∧ H a = H b)
          + prH (fun H => FreshHitQ C.tgtF (Cm.runLog H).2) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hW hcoll) hgs

end SoundL

/-! ## 3. The `JWin5` + `ctInW` bridge (`wdCT`, `eSupJ`) -/

section JCT

variable {ι It Q D α : Type}

/-- **Wrap a `JWin5` window family into a log-reading `WinsL` family**, intersecting both `.first` and `.later`
on `c_T` with a block-disjoint predicate `ctP` (such as `RunFSLog.ctInW ... (cr k)`). -/
def wdCT (Wd : Wins JWin5 ι It Q D α) (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop) :
    WinsL JWin5 ι It Q D α where
  root := Wd.root
  inW w P τ := match w with
    | .inl _ => Wd.inW w (τ.map Prod.fst)
    | .inr (k, j) => match j with
      | .first => Wd.inW w (τ.map Prod.fst) ∧ ctP k P τ
      | .later => Wd.inW w (τ.map Prod.fst) ∧ ctP k P τ
      | _ => Wd.inW w (τ.map Prod.fst)
  St := Wd.St
  s := Wd.s
  heads := Wd.heads
  e := Wd.e

theorem wdCT_inW_imp (Wd : Wins JWin5 ι It Q D α)
    (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop)
    (w : JWin5) (P : List (Q × D)) (τ : List (It × D)) :
    (wdCT Wd ctP).inW w P τ → Wd.inW w (τ.map Prod.fst) := by
  cases w with
  | inl s => exact id
  | inr p =>
    rcases p with ⟨k, j⟩
    cases j <;> simp [wdCT] <;> tauto

open Classical in
/-- **Log-independent `c_T` step envelope for kind `j` (`sup` over the `26` blocks, i.e., `1x`).** -/
noncomputable def eTBlock (Wd : Wins JWin5 ι It Q D α) (j : JBW8) (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  Finset.univ.sup (fun k : Fin ZK60.J.blocks =>
    if Wd.inW (.inr (k, j)) (τ.map Prod.fst) then Wd.e (.inr (k, j)) τ it else 0)

/-- **Combined `eSup` on `JWin5`**: `RunFS.eF Wd cR` on `cR`, and `eTBlock .first + eTBlock .later` on `cT`. -/
noncomputable def eSupJ [DecidableEq ι] (Wd : Wins JWin5 ι It Q D α) (cR cT : ι)
    (c : ι) (τ : List (It × D)) (it : It) : ℝ≥0∞ :=
  if c = cR then RunFS.eF Wd cR τ it
  else if c = cT then eTBlock Wd .first τ it + eTBlock Wd .later τ it
  else 0

theorem ctInW_wdCT_disj {L : ℕ} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ)
    (lbl : List UInt8) (cr : Fin ZK60.J.blocks → ι) (hcr : Function.Injective cr)
    (k₁ k₂ : Fin ZK60.J.blocks) (P : List (QB L × Dig)) (τ : List (It × Dig))
    (h₁ : ctInW C toT iP iA f lbl (cr k₁) P τ) (h₂ : ctInW C toT iP iA f lbl (cr k₂) P τ) :
    k₁ = k₂ :=
  hcr (ctInW_disj C toT iP iA f lbl h₁ h₂)

private theorem sum_disj_le_sup {k0 : Type} [Fintype k0] (g : k0 → ℝ≥0∞) (p : k0 → Prop)
    [DecidablePred p] (hdisj : ∀ a b, p a → p b → a = b) (b : ℝ≥0∞)
    (hle : ∀ a, g a ≤ b) :
    (∑ a, if p a then g a else 0) ≤ b := by
  classical
  by_cases hex : ∃ a, p a
  · obtain ⟨a₀, ha₀⟩ := hex
    have huniq : ∀ a, (if p a then g a else 0) = if a = a₀ then g a₀ else 0 := by
      intro a
      by_cases hp : p a <;> by_cases ha : a = a₀
      · subst ha; simp [hp]
      · exact absurd (hdisj a a₀ hp ha₀) ha
      · subst ha; exact absurd ha₀ hp
      · simp [hp, ha]
    rw [Finset.sum_congr rfl (fun a _ => huniq a)]
    simp [hle a₀]
  · have hz : ∀ a, (if p a then g a else 0) = 0 := fun a => ite_eq_right (fun hp => absurd ⟨a, hp⟩ hex)
    rw [Finset.sum_congr rfl (fun a _ => hz a), Finset.sum_const_zero]
    exact zero_le

/-- **`heSup` FOR `wdCT` AND `eSupJ`**: on every `(P, c, τ, it)`, `eFL (wdCT Wd ctP)` is at most `eSupJ`
(`1x` per active block on `cT`). -/
theorem eFL_wdCT_le_eSupJ [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (Wd : Wins JWin5 ι It Q D α) (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop)
    (hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂)
    (P : List (Q × D)) (c : ι) (τ : List (It × D)) (it : It) :
    eFL (wdCT Wd ctP) P c τ it ≤ eSupJ Wd cR cT c τ it := by
  classical
  unfold eFL eSupJ
  by_cases hcR : c = cR
  · subst hcR
    rw [ite_eq_left rfl]
    unfold RunFS.eF
    refine Finset.sum_le_sum (fun w _ => ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      exact ⟨h1.1, wdCT_inW_imp Wd ctP w P τ h1.2⟩
    · exact zero_le
    · exact le_rfl
  · rw [ite_eq_right hcR]
    by_cases hcT : c = cT
    · subst c
      rw [ite_eq_left rfl]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine le_trans (add_le_add (le_of_eq (Finset.sum_eq_zero (fun s _ => ?_))) le_rfl) ?_
      · rw [ite_eq_right]
        intro ⟨hr, _⟩
        have hwr : Wd.root (.inl s) = cT := hr
        rw [hroot] at hwr
        exact hRT (by simpa [rtJ] using hwr)
      rw [zero_add]
      have hswap : ∀ k : Fin ZK60.J.blocks,
          (∑ j : JBW8, if (wdCT Wd ctP).root (.inr (k, j)) = cT ∧ (wdCT Wd ctP).inW (.inr (k, j)) P τ then
            (wdCT Wd ctP).e (.inr (k, j)) τ it else 0)
          = (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) ∧ ctP k P τ then
                Wd.e (.inr (k, .first)) τ it else 0)
            + (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) ∧ ctP k P τ then
                Wd.e (.inr (k, .later)) τ it else 0) := by
        intro k
        have hother : ∀ j : JBW8, j ≠ .first → j ≠ .later →
            (if (wdCT Wd ctP).root (.inr (k, j)) = cT ∧ (wdCT Wd ctP).inW (.inr (k, j)) P τ then
              (wdCT Wd ctP).e (.inr (k, j)) τ it else 0) = 0 := by
          intro j hj1 hj2
          rw [ite_eq_right]
          intro ⟨hr, _⟩
          have hwr : Wd.root (.inr (k, j)) = cT := hr
          rw [hroot] at hwr
          cases j <;> simp [rtJ, onT] at hwr hj1 hj2 <;> exact hRT hwr
        rw [Finset.sum_eq_add (.first) (.later) (by decide) (fun j _ ⟨hj1, hj2⟩ => hother j hj1 hj2)]
        · have hf : Wd.root (.inr (k, .first)) = cT := by rw [hroot]; simp [rtJ, onT]
          have hl : Wd.root (.inr (k, .later)) = cT := by rw [hroot]; simp [rtJ, onT]
          simp [wdCT, hf, hl]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k _ => by convert hswap k))) ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) (sum_disj_le_sup
          (fun k => if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0)
          (fun k => ctP k P τ) (fun k₁ k₂ h1 h2 => hdisj k₁ k₂ P τ h1 h2) (eTBlock Wd .first τ it)
          (fun k => by
            unfold eTBlock
            refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ k))
            congr 1))
        by_cases hct : ctP k P τ <;> by_cases hin : Wd.inW (.inr (k, .first)) (τ.map Prod.fst) <;>
          simp [hct, hin]
      · refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) (sum_disj_le_sup
          (fun k => if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0)
          (fun k => ctP k P τ) (fun k₁ k₂ h1 h2 => hdisj k₁ k₂ P τ h1 h2) (eTBlock Wd .later τ it)
          (fun k => by
            unfold eTBlock
            refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ k))
            congr 1))
        by_cases hct : ctP k P τ <;> by_cases hin : Wd.inW (.inr (k, .later)) (τ.map Prod.fst) <;>
          simp [hct, hin]
    · rw [ite_eq_right hcT]
      refine le_of_eq (Finset.sum_eq_zero (fun w _ => ?_))
      rw [ite_eq_right]
      intro ⟨hr, _⟩
      have hwr : Wd.root w = c := hr
      rw [hroot] at hwr
      rcases w with s | ⟨k, j⟩
      · exact hcR (by simpa [rtJ] using hwr.symm)
      · cases h : onT j <;> simp [rtJ, h] at hwr
        · exact hcR hwr.symm
        · exact hcT hwr.symm

theorem eTBlock_le (Wd : Wins JWin5 ι It Q D α) (j : JBW8) (ε : JWin5 → ℝ≥0∞)
    (he : ∀ w τ it, Wd.e w τ it ≤ ε w) (b : ℝ≥0∞) (hb : ∀ k : Fin ZK60.J.blocks, ε (.inr (k, j)) ≤ b)
    (τ : List (It × D)) (it : It) :
    eTBlock Wd j τ it ≤ b := by
  classical
  unfold eTBlock
  refine Finset.sup_le (fun k _ => ?_)
  split_ifs
  · exact (he _ τ it).trans (hb k)
  · exact zero_le

/-- **`hF` FOR `wdCT`**: every step is charged at most `max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat)`. -/
theorem eFL_wdCT_le [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (Wd : Wins JWin5 ι It Q D α) (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop)
    (hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂)
    (ε : JWin5 → ℝ≥0∞) (he : ∀ w τ it, Wd.e w τ it ≤ ε w)
    (hdis : ∀ (τ : List (It × D)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJB w = some a →
      sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (bFst bLat : ℝ≥0∞) (hFst : ∀ k : Fin ZK60.J.blocks, ε (.inr (k, .first)) ≤ bFst)
    (hLat : ∀ k : Fin ZK60.J.blocks, ε (.inr (k, .later)) ≤ bLat)
    (P : List (Q × D)) (c : ι) (τ : List (It × D)) (it : It) :
    eFL (wdCT Wd ctP) P c τ it ≤ max (sumSg (rtJ cR cT) sgJB ε cR) (bFst + bLat) := by
  refine (eFL_wdCT_le_eSupJ cR cT hRT Wd hroot ctP hdisj P c τ it).trans ?_
  unfold eSupJ
  split_ifs with hcR hcT
  · exact (eF_sumSg Wd _ hroot ε he sgJB cR τ it (hdis τ)).trans (le_max_left _ _)
  · exact (add_le_add (eTBlock_le Wd .first ε he bFst hFst τ it)
      (eTBlock_le Wd .later ε he bLat hLat τ it)).trans (le_max_right _ _)
  · exact zero_le

end JCT

/-! ## 4. `RepJ` and `ConstJ` compatibility for `vTotFL` with `eSupJ` -/

section RepConst

variable {ι It Q D α : Type} [DecidableEq ι]

open Classical in
/-- **`RepJ` FOR `vTotFL` WITH `eSupJ`**: `cR` pays `bR` once per run-root window, and each `cT` chain `hT k`
pays at most `bFst k + bLat k` (1x per block, no factor 26). -/
theorem hBRL_repJ_CT (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins JWin5 ι It Q D α)
    (H : Q → D) (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)
    (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (_hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (eFst eLat : List (It × D) → It → ℝ≥0∞)
    (heFst : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞) (bFst bLat : ℕ → ℝ≥0∞)
    (hRw : ∀ w, Wd.root w = cR → cW C S Wd H w (cR, hR) ≤ bR w)
    (hTwF : ∀ k < nb, (C.toEnc cT).vSumFrom eFst H [] ((hT k).flatMap S.items) ≤ bFst k)
    (hTwL : ∀ k < nb, (C.toEnc cT).vSumFrom eLat H [] ((hT k).flatMap S.items) ≤ bLat k) :
    vTotFL C S (eSupJ Wd cR cT) H [] (repJ cR cT cA cP hR hT hA hP nb)
      ≤ (∑ w, if Wd.root w = cR then bR w else 0) + ∑ k ∈ range nb, (bFst k + bLat k) := by
  have heT_le : ∀ τ it, eSupJ Wd cR cT cT τ it ≤ eFst τ it + eLat τ it := by
    intro τ it
    simp only [eSupJ, ite_eq_right (Ne.symm hRT), eTBlock]
    exact add_le_add (Finset.sup_le (fun k _ => heFst k τ it)) (Finset.sup_le (fun k _ => heLat k τ it))
  have hcR_le : ∀ prev, (C.toEnc cR).vSumFrom (eRB S (eSupJ Wd cR cT) prev cR) H [] (hR.flatMap S.items)
      ≤ ∑ w, if Wd.root w = cR then bR w else 0 := by
    intro prev
    have heR_eq : ∀ τ it, eRB S (eSupJ Wd cR cT) prev cR τ it ≤ RunFS.eF Wd cR τ it := by
      intro τ it
      unfold eRB
      split_ifs
      · exact zero_le
      · simp [eSupJ]
    calc (C.toEnc cR).vSumFrom (eRB S (eSupJ Wd cR cT) prev cR) H [] (hR.flatMap S.items)
        ≤ (C.toEnc cR).vSumFrom (RunFS.eF Wd cR) H [] (hR.flatMap S.items) :=
          vSumFrom_mono (C.toEnc cR) (eRB S (eSupJ Wd cR cT) prev cR) (RunFS.eF Wd cR) H
            heR_eq [] (hR.flatMap S.items)
      _ = ∑ w, if Wd.root w = cR then cW C S Wd H w (cR, hR) else 0 := by
          have hsum := vSumFrom_sum (C.toEnc cR)
            (fun w : JWin5 => fun τ it => if Wd.root w = cR ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0)
            H [] (hR.flatMap S.items)
          have heq : (C.toEnc cR).vSumFrom (RunFS.eF Wd cR) H [] (hR.flatMap S.items)
              = (C.toEnc cR).vSumFrom
                  (fun τ it => ∑ w : JWin5, if Wd.root w = cR ∧ Wd.inW w (τ.map Prod.fst) then Wd.e w τ it else 0)
                  H [] (hR.flatMap S.items) := by
            congr 1; funext τ it; unfold RunFS.eF
            exact Finset.sum_congr rfl (fun w _ => by congr 1)
          rw [heq, hsum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          by_cases hr : Wd.root w = cR
          · rw [ite_eq_left hr]
            unfold cW
            congr 1; funext τ it
            simp [hr]
          · rw [ite_eq_right hr]
            exact vSumFrom_zeroW (C.toEnc cR) _ H (fun τ it => by simp [hr]) [] _
      _ ≤ ∑ w, if Wd.root w = cR then bR w else 0 :=
          Finset.sum_le_sum (fun w _ => by split_ifs with hr; exact hRw w hr; exact le_rfl)
  have hcA_zero : ∀ prev k, (C.toEnc cA).vSumFrom (eRB S (eSupJ Wd cR cT) prev cA) H [] ((hA k).flatMap S.items) = 0 :=
    fun prev k => vSumFrom_zeroW (C.toEnc cA) _ H (fun τ it => by
      unfold eRB eSupJ
      split_ifs <;> simp) [] _
  have hcP_zero : ∀ prev k, (C.toEnc cP).vSumFrom (eRB S (eSupJ Wd cR cT) prev cP) H [] ((hP k).flatMap S.items) = 0 :=
    fun prev k => vSumFrom_zeroW (C.toEnc cP) _ H (fun τ it => by
      unfold eRB eSupJ
      split_ifs <;> simp) [] _
  have hcT_le : ∀ prev k, k < nb →
      (C.toEnc cT).vSumFrom (eRB S (eSupJ Wd cR cT) prev cT) H [] ((hT k).flatMap S.items) ≤ bFst k + bLat k := by
    intro prev k hk
    calc (C.toEnc cT).vSumFrom (eRB S (eSupJ Wd cR cT) prev cT) H [] ((hT k).flatMap S.items)
        ≤ (C.toEnc cT).vSumFrom (fun τ it => eFst τ it + eLat τ it) H [] ((hT k).flatMap S.items) :=
          vSumFrom_mono (C.toEnc cT) (eRB S (eSupJ Wd cR cT) prev cT) (fun τ it => eFst τ it + eLat τ it) H
            (fun τ it => by
              unfold eRB
              split_ifs
              · exact zero_le
              · exact heT_le τ it) [] ((hT k).flatMap S.items)
      _ = (C.toEnc cT).vSumFrom eFst H [] ((hT k).flatMap S.items)
            + (C.toEnc cT).vSumFrom eLat H [] ((hT k).flatMap S.items) := by
          have h := vSumFrom_sum (C.toEnc cT) (fun i : Fin 2 => if i = 0 then eFst else eLat) H
            [] ((hT k).flatMap S.items)
          simpa [Fin.sum_univ_two] using h
      _ ≤ bFst k + bLat k := add_le_add (hTwF k hk) (hTwL k hk)
  have htail : ∀ (prev : List (ι × List It)) (m : ℕ), m ≤ nb →
      vTotFL C S (eSupJ Wd cR cT) H prev ((List.range m).flatMap fun k => [(cT, hT k), (cA, hA k), (cP, hP k)])
        ≤ ∑ k ∈ range m, (bFst k + bLat k) := by
    intro prev m hm
    induction m generalizing prev with
    | zero => simp [vTotFL]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, vTotFL_append, Finset.sum_range_succ]
      refine add_le_add (ih prev (by omega)) ?_
      simp only [vTotFL, hcA_zero, hcP_zero, add_zero]
      exact hcT_le _ m hm
  rw [repJ, vTotFL]
  exact add_le_add (hcR_le []) (htail [(cR, hR)] nb (le_refl nb))

open Classical in
/-- **`ConstJ` FOR `vTotFL` WITH `eSupJ`**: instantiates `hBRL_repJ_CT` at J's concrete `budN` budget (`1x` on
`c_T` per block, `sum_budN = 3902934374`). -/
theorem hBRL_J_CT (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins JWin5 ι It Q D α)
    (H : Q → D) (cR cT cA cP : ι) (hR : List It) (hT hA hP : ℕ → List It) (nb : ℕ)
    (hnb : nb ≤ ZK60.J.blocks)
    (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = rtJ cR cT w)
    (eFst eLat : List (It × D) → It → ℝ≥0∞)
    (heFst : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin ZK60.J.blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ w, Wd.root w = cR → cW C S Wd H w (cR, hR) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ k < nb, (C.toEnc cT).vSumFrom eFst H [] ((hT k).flatMap S.items) ≤ (budB .first : ℝ≥0∞) * uJ)
    (hTwL : ∀ k < nb, (C.toEnc cT).vSumFrom eLat H [] ((hT k).flatMap S.items) ≤ (budB .later : ℝ≥0∞) * uJ) :
    vTotFL C S (eSupJ Wd cR cT) H [] (repJ cR cT cA cP hR hT hA hP nb)
      ≤ ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ := by
  have h1 := hBRL_repJ_CT C S Wd H cR cT cA cP hR hT hA hP nb hRT hAR hAT hPR hPT hroot eFst eLat
    heFst heLat bR (fun _ => (budB .first : ℝ≥0∞) * uJ) (fun _ => (budB .later : ℝ≥0∞) * uJ)
    hRw hTwF hTwL
  refine h1.trans ?_
  have hRsum : (∑ w : JWin5, if Wd.root w = cR then bR w else 0)
      ≤ ∑ w : JWin5, if rtJ cR cT w = cR then (budN w : ℝ≥0∞) * uJ else 0 := by
    refine Finset.sum_le_sum (fun w _ => ?_)
    rw [hroot w]
    split_ifs with hr
    · exact hRbud w ((hroot w).trans hr)
    · exact le_rfl
  have hTsum : ∑ _k ∈ range nb, ((budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ)
      ≤ ∑ w : JWin5, if rtJ cR cT w = cT then (budN w : ℝ≥0∞) * uJ else 0 := by
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hs0 : (∑ s : CBStW.JStW4, if rtJ cR cT (.inl s) = cT then (budN (.inl s) : ℝ≥0∞) * uJ else 0) = 0 :=
      Finset.sum_eq_zero (fun s _ => by simp [rtJ, hRT])
    rw [hs0, zero_add]
    have hblk : ∀ k : Fin ZK60.J.blocks,
        (∑ j : JBW8, if rtJ cR cT (.inr (k, j)) = cT then (budN (.inr (k, j)) : ℝ≥0∞) * uJ else 0)
        = (budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ := by
      intro k
      have hother : ∀ j : JBW8, j ≠ .first → j ≠ .later →
          (if rtJ cR cT (.inr (k, j)) = cT then (budN (.inr (k, j)) : ℝ≥0∞) * uJ else 0) = 0 := by
        intro j hj1 hj2
        cases j <;> simp [rtJ, onT, hRT] at hj1 hj2 ⊢
      rw [Finset.sum_eq_add (.first) (.later) (by decide) (fun j _ ⟨hj1, hj2⟩ => hother j hj1 hj2)]
      · simp [rtJ, onT, budN]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun k _ => hblk k), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hnb) le_rfl
  calc (∑ w : JWin5, if Wd.root w = cR then bR w else 0)
        + ∑ _k ∈ range nb, ((budB .first : ℝ≥0∞) * uJ + (budB .later : ℝ≥0∞) * uJ)
      ≤ (∑ w : JWin5, if rtJ cR cT w = cR then (budN w : ℝ≥0∞) * uJ else 0)
          + ∑ w : JWin5, if rtJ cR cT w = cT then (budN w : ℝ≥0∞) * uJ else 0 :=
        add_le_add hRsum hTsum
    _ = ∑ w : JWin5, ((if rtJ cR cT w = cR then (budN w : ℝ≥0∞) * uJ else 0)
          + if rtJ cR cT w = cT then (budN w : ℝ≥0∞) * uJ else 0) :=
        Finset.sum_add_distrib.symm
    _ = ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rcases w with s | ⟨k, j⟩
        · simp [rtJ, hRT]
        · cases h : onT j <;> simp [rtJ, h, hRT, hRT.symm]

end RepConst

/-! ## Non-vacuity -/

section NonVac

private def fxWdJ : Wins JWin5 Bool Unit Unit Unit Unit where
  root w := match w with
    | .inl _ => false
    | .inr (_, j) => match j with
      | .first => true
      | .later => true
      | _ => false
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e w _ _ := match w with
    | .inl _ => 0
    | .inr (_, .first) => 1
    | .inr (_, .later) => 1
    | .inr (_, _) => 0

private def fxCtP (k : Fin ZK60.J.blocks) (P : List (Unit × Unit)) (_ : List (Unit × Unit)) : Prop :=
  k.1 = 0 ∧ P = []

private theorem fxCtP_disj (k₁ k₂ : Fin ZK60.J.blocks) (P τ : List (Unit × Unit))
    (h₁ : fxCtP k₁ P τ) (h₂ : fxCtP k₂ P τ) : k₁ = k₂ :=
  Fin.ext (h₁.1.trans h₂.1.symm)

private theorem fxWdJ_root (w : JWin5) : fxWdJ.root w = rtJ false true w := by
  rcases w with s | ⟨k, j⟩
  · rfl
  · cases j <;> rfl

/-- **Positive control**: with `ctP`, `eFL (wdCT fxWdJ fxCtP) [] true [] () ≤ 2` (`1x` on `.first` + `1x` on
`.later`), avoiding the `26x` block blowup. -/
theorem fxCT_ok : eFL (wdCT fxWdJ fxCtP) [] true [] () ≤ 2 := by
  refine (eFL_wdCT_le_eSupJ false true (by decide) fxWdJ fxWdJ_root fxCtP fxCtP_disj [] true [] ()).trans ?_
  unfold eSupJ eTBlock
  simp only [ite_eq_right (by decide : ¬ (true = false)), fxWdJ]
  exact (add_le_add (Finset.sup_le (fun _ _ => by simp)) (Finset.sup_le (fun _ _ => by simp))).trans
    (le_of_eq (show (1 : ℝ≥0∞) + 1 = 2 by norm_num))

/-- **Negative control**: on the unwrapped `WinsL.ofWins fxWdJ`, `eFL` at `(P := [], c := true)` equals `52`,
strictly exceeding `2` (`26x` charge without `ctP`). -/
theorem fxCT_fail : ¬ eFL (WinsL.ofWins fxWdJ) [] true [] () ≤ 2 := by
  classical
  have heq : eFL (WinsL.ofWins fxWdJ) [] true [] () = 52 := by
    unfold eFL
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hk : ∀ k : Fin ZK60.J.blocks,
        (∑ j : JBW8,
          if (WinsL.ofWins fxWdJ).root (.inr (k, j)) = true ∧ (WinsL.ofWins fxWdJ).inW (.inr (k, j)) [] [] then
            (WinsL.ofWins fxWdJ).e (.inr (k, j)) [] () else 0) = 2 := by
      intro k
      have ho : ∀ j : JBW8, j ≠ .first → j ≠ .later →
          (if (WinsL.ofWins fxWdJ).root (.inr (k, j)) = true ∧ (WinsL.ofWins fxWdJ).inW (.inr (k, j)) [] [] then
            (WinsL.ofWins fxWdJ).e (.inr (k, j)) [] () else 0) = 0 := by
        intro j h1 h2
        cases j <;> simp [WinsL.ofWins, fxWdJ] at h1 h2 ⊢
      rw [Finset.sum_eq_add (.first) (.later) (by decide) (fun j _ ⟨h1, h2⟩ => ho j h1 h2)]
      · simp [WinsL.ofWins, fxWdJ]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    calc (∑ a₁ : CBStW.JStW4, _) + (∑ k : Fin ZK60.J.blocks, ∑ j : JBW8, _)
        = 0 + ∑ _k : Fin ZK60.J.blocks, (2 : ℝ≥0∞) := by
          congr 1
          · exact Finset.sum_eq_zero (fun a₁ _ => by simp [WinsL.ofWins, fxWdJ])
          · exact Finset.sum_congr rfl (fun k _ => by convert hk k)
      _ = 52 := by
          rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num [ZK60.J.blocks]
  rw [heq]
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := eFL (wdCT fxWdJ fxCtP) [] true [] () ≤ 2
  honestAccepts _ := ¬ eFL (WinsL.ofWins fxWdJ) [] true [] () ≤ 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxCT_ok, fxCT_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL
