/-
Profile J v2 (D109), lane J7b, ruling (b) on FINDING J7b-hR1: **the labelled anchor reader** and **the prediction
event it leaves**.

The census reader cuts the log at the first absorb of the anchor `r` UNDER THE HEADER'S OWN KEYED LABEL (at S the
joint key's `joint-classifier-outer-anchor`), not under any label (`LaterFamJ.cutRdD` / `oRd` cut at `absAny`).

* `absAtL` (label and data of a header absorb), **`cutRdL`**, **`oRdL`** (twins of `cutRdD`, `oRd` cutting at
  `absK lbl`); frozen: `cutRdL_of_mem`, `oRdL_abs`, `xRFrozen_oRdL`, **`tsFrozenG_oRdL`** (twin of
  `SBLwG.tsFrozenG_oRd`, for any extractor);
* the census twins **`tsRdSL`**, **`tsLCL`** (of `SBLr.tsRdS`, `SBXn.tsLC`), `tsRdSL_eq`, **`tsFrozenG_censusL`**;
* **`predWR'_of_absPre`** (the inclusion lemma of the ruling): a prover entry (position `< qa`) that absorbs `r` under
  the label, before the query answering `r` is first asked, is a fresh hit of `PredWR'` (inside `SBUz2.XcZ2`);
* **`cut_holds`** (the cut holds a region with no absorb of `r`, unless it lands before it), **`first_before`**,
  **`segQs_take`**: outside `PredWR'`, when the last query of a chain segment was asked before
  position `j ≤ qa` and every query of the segment names its predecessor's answer, the whole segment was asked
  before `j`.

No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a fixture header the labelled reader reads the label and data at the
absorb, the census reader is the default when the data names no digest; failure control: nothing at the squeeze.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLwG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBUz2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny absAny_of_absK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd (lf_fam_take)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J Ks_J chainSeg chainSegQs chainSeg_snoc chainSegQs_snoc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr (XRFrozen ancTs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (TsFrozenG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH childXH_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' digsP' digs3)

/-! ## 1. The labelled cut reader -/

section Rd

variable {L : ℕ} {γ β : Type} (A : OC (QB L) Dig γ)

/-- **The label and data of the header absorb at `p`** (`none` at a squeeze or past the end). -/
def absAtL (hdr : List (TItem × Dig)) (p : ℕ) : Option (List UInt8 × List UInt8) :=
  match hdr[p]? with
  | some (TItem.absorb l m, _) => some (l, m)
  | _ => none

/-- **The labelled cut reader**: at the root `r` the data `lm.2` names, the extractor `x` applied to the prover's log
cut at `r`'s first absorption UNDER THE LABEL `lm.1` (`absK`); `dflt` if the data names no root. -/
def cutRdL (x : List (QB L × Dig) → Dig → β) (dflt : β) (P : List (QB L × Dig)) (lm : List UInt8 × List UInt8) : β :=
  match digOf? lm.2 with
  | some r => x (cutAt (absK lm.1) r (proverLog A P)) r
  | none => dflt

/-- **The labelled cut reader at a header absorb that may be missing** (`dflt` without one). -/
def oRdL (x : List (QB L × Dig) → Dig → β) (dflt : β) (P : List (QB L × Dig)) :
    Option (List UInt8 × List UInt8) → β
  | some lm => cutRdL A x dflt P lm
  | none => dflt

/-- The positional reader at `p < a` reads the same off a header and off its first `a` entries. -/
theorem absAtL_takeL (Lr : List (TItem × Dig)) {p a : ℕ} (hp : p < a) : absAtL (Lr.take a) p = absAtL Lr p := by
  unfold absAtL
  rw [List.getElem?_take_of_lt hp]

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **The labelled cut reader at an absorb of the logged chain is frozen** (`LaterFamJ.cutRdD_of_mem`'s twin). -/
theorem cutRdL_of_mem (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (lbl m : List UInt8) (d : Dig)
    (hm : (TItem.absorb lbl m, d) ∈ τ.map (toTE (toTFK R Ks L off))) :
    cutRdL A x dflt P' (lbl, m) = cutRdL A x dflt P (lbl, m) := by
  unfold cutRdL
  dsimp only
  rcases hr : digOf? m with _ | r
  · rfl
  · dsimp only
    obtain ⟨y, hy, hy'⟩ := lc_absorb_logged R Ks L off st hinj hst G c lbl m r hr hc d hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
    rw [cutAt_proverLog_stable A (absK lbl) r P P' hpre ⟨e, he, hy'⟩]

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The labelled cut reader at the absorb a family reading holds before the logged length is frozen.** -/
theorem oRdL_abs (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (p : ℕ) (hp : p < τ.length) :
    oRdL A x dflt P' (absAtL Lr p) = oRdL A x dflt P (absAtL Lr p) := by
  unfold absAtL
  rcases he : Lr[p]? with _ | ⟨it, d⟩
  · rfl
  · cases it with
    | squeeze k => rfl
    | absorb lbl m =>
      show cutRdL A x dflt P' (lbl, m) = cutRdL A x dflt P (lbl, m)
      have hpf := lf_fam_take R Ks L off Wf hW hW64 τ Lr hL (p + 1) hp
      have he' : (Lr.take (p + 1))[p]? = some (TItem.absorb lbl m, d) := by
        rw [List.getElem?_take_of_lt (by omega)]
        exact he
      exact cutRdL_of_mem A R Ks off st hinj hst x dflt G c hc P P' hq hpre lbl m d
        (hpf.subset (List.mem_of_getElem? he'))

/-- **A labelled cut reader at a header absorb before `a₁` is frozen** (`SBLr.xRFrozen_oRd`'s twin). -/
theorem xRFrozen_oRdL (x : List (QB L × Dig) → Dig → β) (dflt : β) (a₁ p : ℕ) (hp : p < a₁) :
    XRFrozen R Ks off st hinj hst Wf hW hW64 a₁ (fun P hdr => oRdL A x dflt P (absAtL hdr p)) := by
  intro c H P P' τ qs hc hq hpre Lr hLr hlen n
  show oRdL A x dflt P' (absAtL (Lr.take n) p) = oRdL A x dflt P (absAtL (Lr.take n) p)
  by_cases hpn : p < n
  · rw [absAtL_takeL Lr hpn]
    exact oRdL_abs A R Ks off st hinj hst Wf hW hW64 x dflt H c hc P P' hq hpre Lr hLr p (by omega)
  · have hnone : absAtL (Lr.take n) p = none := by
      unfold absAtL
      rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
    rw [hnone]
    rfl

end Rd

section Frz

variable {L : ℕ} {K Qc : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **THE LABELLED READER IS FROZEN** (`SBLwG.tsFrozenG_oRd`'s twin): any labelled anchor reader read at a header
absorb `pA < a₁`, at the draws-free statement `childXH a₁`. -/
theorem tsFrozenG_oRdL {γ β : Type} (A : OC (QB L) Dig γ) (x : List (QB L × Dig) → Dig → β) (dflt : β)
    (g : β → List WTerm) (pA a₁ : ℕ) (hp : pA < a₁) (Wc : UInt64 → ℕ) (R : List UInt8 → Bool)
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) :
    TsFrozenG (K := K) (Qc := Qc) (xF := childXH a₁ Wc)
      (fun P xθ => g (oRdL A x dflt P (absAtL xθ.1 pA))) Wf R Ks off st hinj hst hW hW64 a₁ := by
  intro c H P P' τ qs hc hq hpre Lr hLr hlen X xθ hX hx
  have hXe : X = Lr.take X.length := List.prefix_iff_eq_take.mp hX
  have h1 : xθ.1 = Lr.take (min a₁ X.length) := by
    rw [childXH_fst hx]
    nth_rewrite 1 [hXe]
    rw [List.take_take]
  have hfr : oRdL A x dflt P' (absAtL (Lr.take (min a₁ X.length)) pA)
      = oRdL A x dflt P (absAtL (Lr.take (min a₁ X.length)) pA) :=
    xRFrozen_oRdL A R Ks off st hinj hst Wf hW hW64 x dflt a₁ pA hp c H P P' τ qs hc hq hpre Lr hLr hlen
      (min a₁ X.length)
  show g (oRdL A x dflt P' (absAtL xθ.1 pA)) = g (oRdL A x dflt P (absAtL xθ.1 pA))
  rw [h1, hfr]

end Frz

/-! ## 2. The census reader, labelled -/

section Census

variable {L : ℕ} {ι : Type}

/-- **The census bind statement at the log `P`, labelled** (`SBLr.tsRdS`'s twin): `ancTs` on the prover's log cut at
the anchor's first absorption under the header's label at `pA`. -/
def tsRdSL {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp) (pA : ℕ)
    (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) : Option (List WTerm) :=
  oRdL A (ancTs C sJ) none P (absAtL hdr pA)

/-- **The census claim terms at a log, labelled** (`SBXn.tsLC`'s twin). -/
def tsLCL {K Qc : Type} {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp)
    (pA : ℕ) (P : List (QB L × Dig)) (xθ : List (TItem × Dig) × (Qc → K)) : List WTerm :=
  (tsRdSL A C sJ pA P xθ.1).getD []

/-- At a header absorb `(lbl, m)` naming the digest `r`, the labelled census reader is `ancTs` on the log cut at the
first absorb of `r` under `lbl`. -/
theorem tsRdSL_eq {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp)
    (pA : ℕ) (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (lbl m : List UInt8) (d r : Dig)
    (he : hdr[pA]? = some (TItem.absorb lbl m, d)) (hr : digOf? m = some r) :
    tsRdSL A C sJ pA P hdr = ancTs C sJ (cutAt (absK lbl) r (proverLog A P)) r := by
  unfold tsRdSL absAtL
  rw [he]
  show cutRdL A (ancTs C sJ) none P (lbl, m) = _
  unfold cutRdL
  dsimp only
  rw [hr]

variable {K Qc : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **THE LABELLED CENSUS TERMS ARE FROZEN** at `childXH a₁`, for every anchor position `pA < a₁`. -/
theorem tsFrozenG_censusL {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (sJ : Shp) (pA a₁ : ℕ) (hp : pA < a₁) (Wc : UInt64 → ℕ) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
    [DecidablePred Ks] {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) :
    TsFrozenG (K := K) (Qc := Qc) (xF := childXH a₁ Wc) (tsLCL A C sJ pA) Wf R Ks off st hinj hst hW hW64 a₁ :=
  tsFrozenG_oRdL A (ancTs C sJ) none (fun o => o.getD []) pA a₁ hp Wc R Ks st hinj hst off Wf hW hW64

end Census

/-! ## 3. The prediction event the labelled cut leaves -/

section Pred

variable {L : ℕ}

/-- An entry at a position before both `t` and `qa` names its digests in `digsP' qa (Lg.take t)`. -/
theorem mem_digsP' (Lg : List (QB L × Dig)) (qa t i : ℕ) (e : QB L × Dig) (hi : Lg[i]? = some e) (hit : i < t)
    (hiq : i < qa) (d : Dig) (hd : d ∈ digs3 e) : d ∈ digsP' qa (Lg.take t) := by
  unfold digsP'
  refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, ?_, hd⟩)
  have h1 : ((Lg.take t).take qa)[i]? = some e := by
    rw [List.getElem?_take_of_lt hiq, List.getElem?_take_of_lt hit]
    exact hi
  exact List.mem_of_getElem? h1

/-- The first occurrence of a query asked before `j` is before `j`. -/
theorem first_lt {Lg : List (QB L × Dig)} {q : QB L} {j t : ℕ} (hq : q ∈ (Lg.take j).map Prod.fst)
    (hf : q ∉ (Lg.take t).map Prod.fst) : t < j := by
  by_contra h
  exact hf (List.map_subset _ (List.take_subset_take_left Lg (by omega)) hq)

/-- **THE INCLUSION LEMMA** (ruling (b) on J7b-hR1): a prover entry (position `i < qa`) absorbing `G q` under the label
`lbl`, where the query `q` (logged, not the entry's own) is first asked after `i`, is a fresh hit of `PredWR'`. -/
theorem predWR'_of_absPre (G : QB L → Dig) (Lg : List (QB L × Dig)) (hP : ∀ e ∈ Lg, e.2 = G e.1) (qa : ℕ)
    (rt : List (QB L × Dig) → Option Dig) (lbl : List UInt8) (i : ℕ) (e : QB L × Dig) (hi : Lg[i]? = some e)
    (hiq : i < qa) (q : QB L) (hab : absK lbl e.1 = some (G q)) (hne : e.1 ≠ q) (hq : q ∈ Lg.map Prod.fst)
    (hqi : q ∉ (Lg.take i).map Prod.fst) : PredWR' qa rt Lg := by
  obtain ⟨t, e', ht, he1, hfirst⟩ := exists_first hq
  have hit : i < t := by
    by_contra h
    rcases Nat.lt_or_ge t i with h1 | h1
    · refine hqi (List.mem_map.mpr ⟨e', ?_, he1⟩)
      have h2 : (Lg.take i)[t]? = some e' := by
        rw [List.getElem?_take_of_lt h1]
        exact ht
      exact List.mem_of_getElem? h2
    · have hti : t = i := by omega
      rw [hti, hi, Option.some.injEq] at ht
      exact hne (by rw [ht, he1])
  refine ⟨t, e', ht, by rw [he1]; exact hfirst, Finset.mem_union_left _ ?_⟩
  rw [hP e' (List.mem_of_getElem? ht), he1]
  refine mem_digsP' Lg qa t i e hi hit hiq (G q) ?_
  unfold digs3
  refine List.mem_append_right _ ?_
  rw [absAny_of_absK lbl e.1 (G q) hab]
  exact List.mem_singleton_self _

/-- **Outside `PredWR'` a named answer is asked before its namer**: if the query `ql`, asked before `j ≤ qa`, names
`G q'` and `q'` is logged, then `q'` was asked before `j`. -/
theorem first_before (G : QB L → Dig) (Lg : List (QB L × Dig)) (hP : ∀ e ∈ Lg, e.2 = G e.1) (qa : ℕ)
    (rt : List (QB L × Dig) → Option Dig) (hnp : ¬ PredWR' qa rt Lg) (j : ℕ) (hj : j ≤ qa) (q' ql : QB L)
    (hq' : q' ∈ Lg.map Prod.fst) (hql : ql ∈ (Lg.take j).map Prod.fst) (hname : G q' ∈ digs3 (ql, G ql)) :
    q' ∈ (Lg.take j).map Prod.fst := by
  have hql' : ql ∈ Lg.map Prod.fst := List.map_subset _ (List.take_subset j Lg) hql
  obtain ⟨tl, el, htl, hel1, hlfirst⟩ := exists_first hql'
  have htlj : tl < j := first_lt hql hlfirst
  by_contra hnot
  obtain ⟨t', e', ht', he1', hfirst'⟩ := exists_first hq'
  have hjt : j ≤ t' := by
    by_contra h
    refine hnot (List.mem_map.mpr ⟨e', ?_, he1'⟩)
    have h2 : (Lg.take j)[t']? = some e' := by
      rw [List.getElem?_take_of_lt (show t' < j by omega)]
      exact ht'
    exact List.mem_of_getElem? h2
  refine hnp ⟨t', e', ht', by rw [he1']; exact hfirst', Finset.mem_union_left _ ?_⟩
  rw [hP e' (List.mem_of_getElem? ht'), he1']
  have hel : el = (ql, G ql) := by
    rw [← hel1, ← hP el (List.mem_of_getElem? htl)]
  exact mem_digsP' Lg qa t' tl el htl (by omega) (by omega) (G q') (by rw [hel]; exact hname)

/-- **The cut holds what a clean region holds**: on a log `Al ++ V ++ rest` where no entry of `V` absorbs `r` (read by
`ab`), every query of `V` lies in the log cut at `r`'s first absorption, unless the cut lands inside `Al` (`hpr`). -/
theorem cut_holds (ab : QB L → Option Dig) (r : Dig) (Al V rest : List (QB L × Dig))
    (hV : ∀ e ∈ V, ab e.1 ≠ some r) (Qs : List (QB L)) (hQ : ∀ q ∈ Qs, q ∈ V.map Prod.fst)
    (hpr : ∀ j < Al.length, ∀ e, (Al ++ V ++ rest)[j]? = some e → ab e.1 = some r →
      ∀ q ∈ Qs, q ∈ ((Al ++ V ++ rest).take j).map Prod.fst) :
    ∀ q ∈ Qs, q ∈ (cutAt ab r (Al ++ V ++ rest)).map Prod.fst := by
  unfold cutAt
  have hVL : ∀ n, Al.length + V.length ≤ n → V.map Prod.fst ⊆ ((Al ++ V ++ rest).take n).map Prod.fst := by
    intro n hn
    apply List.map_subset
    intro e he
    have h3 : (Al ++ V ++ rest).take (Al.length + V.length) = Al ++ V :=
      List.take_left' (by rw [List.length_append])
    have h4 : e ∈ (Al ++ V ++ rest).take (Al.length + V.length) := by
      rw [h3]
      exact List.mem_append_right _ he
    exact List.take_subset_take_left _ hn h4
  by_cases hjl : (Al ++ V ++ rest).findIdx (isAbsAt ab r) < (Al ++ V ++ rest).length
  · have hpj : isAbsAt ab r (Al ++ V ++ rest)[(Al ++ V ++ rest).findIdx (isAbsAt ab r)] = true :=
      List.findIdx_getElem (w := hjl)
    have hab : ab (Al ++ V ++ rest)[(Al ++ V ++ rest).findIdx (isAbsAt ab r)].1 = some r := by
      unfold isAbsAt at hpj
      exact of_decide_eq_true hpj
    have hget := List.getElem?_eq_getElem hjl
    by_cases hja : (Al ++ V ++ rest).findIdx (isAbsAt ab r) < Al.length
    · exact hpr _ hja _ hget hab
    · have hjv : Al.length + V.length ≤ (Al ++ V ++ rest).findIdx (isAbsAt ab r) := by
        by_contra hlt
        have h1 : V[(Al ++ V ++ rest).findIdx (isAbsAt ab r) - Al.length]?
            = some (Al ++ V ++ rest)[(Al ++ V ++ rest).findIdx (isAbsAt ab r)] := by
          rw [← hget, List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega)]
        exact hV _ (List.mem_of_getElem? h1) hab
      exact fun q hq => hVL _ hjv (hQ q hq)
  · rw [List.length_append, List.length_append] at hjl
    exact fun q hq => hVL _ (by omega) (hQ q hq)

variable {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)

/-- **Outside `PredWR'` a chain segment lies before its last query** (when that query was asked before `j ≤ qa`):
every query of the segment names its predecessor's answer, every query is logged. -/
theorem segQs_take (G : QB L → Dig) (Lg : List (QB L × Dig)) (hP : ∀ e ∈ Lg, e.2 = G e.1) (qa : ℕ)
    (rt : List (QB L × Dig) → Option Dig) (hnp : ¬ PredWR' qa rt Lg) (j : ℕ) (hj : j ≤ qa) (d0 : Dig) :
    ∀ (its : List (ItF R_J Ks_J L)) (it : ItF R_J Ks_J L),
      (∀ it' ∈ its ++ [it], ∀ d, d ∈ digs3 (C.link d it', G (C.link d it'))) →
      (∀ q ∈ chainSegQs C G d0 (its ++ [it]), q ∈ Lg.map Prod.fst) →
      C.link (chainSeg C G [] d0 its).2 it ∈ (Lg.take j).map Prod.fst →
      ∀ q ∈ chainSegQs C G d0 (its ++ [it]), q ∈ (Lg.take j).map Prod.fst := by
  intro its
  induction its using List.reverseRecOn with
  | nil =>
    intro it _ _ hl q hq
    rw [List.nil_append] at hq
    simp only [chainSegQs, List.mem_singleton] at hq
    rw [hq]
    exact hl
  | append_singleton its' it' ih =>
    intro it hname hq hl
    have hqs : chainSegQs C G d0 (its' ++ [it'] ++ [it])
        = chainSegQs C G d0 (its' ++ [it']) ++ [C.link (chainSeg C G [] d0 (its' ++ [it'])).2 it] :=
      chainSegQs_snoc C G d0 (its' ++ [it']) it
    have hsn : chainSegQs C G d0 (its' ++ [it'])
        = chainSegQs C G d0 its' ++ [C.link (chainSeg C G [] d0 its').2 it'] := chainSegQs_snoc C G d0 its' it'
    have hd : (chainSeg C G [] d0 (its' ++ [it'])).2 = G (C.link (chainSeg C G [] d0 its').2 it') := by
      rw [chainSeg_snoc]
    have hq' : C.link (chainSeg C G [] d0 its').2 it' ∈ Lg.map Prod.fst := by
      apply hq
      rw [hqs, hsn]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hprev : C.link (chainSeg C G [] d0 its').2 it' ∈ (Lg.take j).map Prod.fst := by
      refine first_before G Lg hP qa rt hnp j hj _ _ hq' hl ?_
      rw [← hd]
      exact hname it (List.mem_append_right _ List.mem_cons_self) _
    have hall := ih it' (fun i hi => hname i (List.mem_append_left _ hi))
      (fun q hqm => hq q (by rw [hqs]; exact List.mem_append_left _ hqm)) hprev
    intro q hqm
    rw [hqs] at hqm
    rcases List.mem_append.mp hqm with h | h
    · exact hall q h
    · rw [List.mem_singleton] at h
      rw [h]
      exact hl

end Pred

/-! ## Non-vacuity -/

/-- The fixture header: an absorb of bytes naming no digest, then a squeeze. -/
def sblbHdr : List (TItem × Dig) := [(.absorb [1] [7, 8], zeroDig), (.squeeze 0, zeroDig)]

/-- **The labelled reader reads the label and data at the fixture's absorb, the labelled census reader is the
default there for every log**; failure control: at the squeeze the labelled reader reads nothing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises pA := pA = 0
  honestAccepts pA := absAtL sblbHdr pA = some ([1], [7, 8])
    ∧ (∀ (A : OC (QB 64) Dig Unit) (C : ChainEncF Unit (ItF R_J Ks_J 64) (QB 64) Dig) (sJ : Shp)
        (P : List (QB 64 × Dig)), tsRdSL A C sJ pA P sblbHdr = none)
    ∧ absAtL sblbHdr (pA + 1) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, rfl, fun _ _ _ _ => rfl, rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb
