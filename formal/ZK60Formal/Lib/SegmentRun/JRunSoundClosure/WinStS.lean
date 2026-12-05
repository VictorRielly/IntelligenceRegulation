/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W13: **the stage window WITH the stage slots'
sumchecks** (IN-C, OUT-C), on J's forest `ForestJ.forestJ` with the forest steps `WinSt.stepsF`, and its plug-in for the
closure lane (`AsmInst.IsMWin`'s shape). It extends W11/W12 (define draws and LogUp) by the third disjunct of the
stage's doom `StgDoomAtV` (a slot whose sumcheck starts from a false claim), so the stage cover can land in ONE window.

* **the joint schedule** `stCs` (`sqAt U sxs A P ++ csAt U sch A P`: squeeze runs, then a run of sumcheck slots),
  its skeleton `stCsSk`, `stCs_sk`, `stCs_mem`, `allSt_app`, `stCs_win`;
* **the generic window** at any reader and steps: **`stCs_round`** (`hround`, cap `WinSc.scEps emax`); on a forest
  root: **`stCsF_round`**, **`stCsF_stab`** (from the one-key stability of the squeeze runs' states and of the slots'
  statements at `s` entries), **`stCsN_event`** / **`stCsF_event`** (an `everSt W1` event of the schedule on the
  stage trace is the window's start-not-escaped and end-escaped on the nest / forest root);
* **the stage instance** (slots `stgSchedV … F` at the stage's absorb reader): `stSl_stab0` (`jcsf_vw_stab`),
  `stSl_win`, `stSl_deg`, **`stDLS_ever`** (a reading with ANY of the three doomed disjuncts of `StgDoomAtV`, with the
  per-reading facts `StgDefAtV`, `StgLkAtV`, `StgTermAtV`, is the joint schedule's `everSt W1` on the reading),
  **`stDLSF_event`**, `stDLSF_stab`;
* **the plug-in**: `stSch`, **`IsStSWin`**, **`EvStSJ`** (side conditions, a reading, `StgDoomAtV` at the prover's
  log, the three per-reading facts), **`stSPlug_round`**, **`stSPlug_e`**, **`stSPlug_stab`**, **`stSPlug_cov`**,
  **`stSPlug_ev`**; inhabitation `stSWd`, `stSWd_is`. `IsStSWin` SUPERSEDES `WinStP.IsStWin` for the stage covers.

Named premises (each a property of the stage's polynomials, shapes or parameters; none carrying a conclusion): the
round bounds `hR` (`SqX.Rbr`) and degrees (`sl.d < p`, `≤ emax`; at the instance `Block.slotShape P0 k`), `he`, the
windows after `s` (`hws`, `hwc`; at the instance `s < stgDefPos … k + (draws k + 3)`), `VwLoc s` of `Φ`, `Λ`, `F`,
`jcsf_sl_bound`'s `StgSame`, slot geometry within `L`, hosting `hostOf`, `81 ≤ L`, `U² = 7`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `IsStSWin` is met by the window family built from its data (`stSWd`,
`stSWd_is`) at every stage parameter and slot polynomial; the joint list is a real concatenation (`stCs_fix`: a
one-entry squeeze list and a one-slot schedule give two sub-protocols, the slot second, `stCs_fix_get`), and the cap
`WinSc.scEps 5` is strictly between `0` and `1`. The probability bound `stCs_round` is `WinCs.csW_round`'s
(`WinCs.nonVacuity`: member at bound `≤ 1/64`); the slot disjunct's bad event has a member (`RunSl.jcsf_sl_doom_fix`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc StgRd StgDefAtV StgLkAtV StgTermAtV StgDoomAtV stgDefSqV stgDefsV stgLkSqV
  stgDrawing stgDefPos StgSame stgSlotV stgSchedV stgN stgVw stgClaim stgV_win stgSchedV_get stg_rd_slot
  stg_stgDefPos stg_allSt_V stg_sl_rd stgFAt stgTermAt_of_V)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStP (stSxs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open scoped ENNReal

/-! ## 1. The joint schedule -/

section Gen

/-- **The combined state of a concatenated schedule** is both parts' combined states. -/
theorem allSt_app {D : Type} (W : UInt64 → ℕ) (a b : List (CSub D)) (τ : List (TItem × D)) :
    allSt W (a ++ b) τ ↔ allSt W a τ ∧ allSt W b τ := by
  constructor
  · intro h
    refine ⟨fun k c hc => h k c ?_, fun k c hc => h (a.length + k) c ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hc
  · rintro ⟨ha, hb⟩ k c hc
    by_cases hk : k < a.length
    · rw [List.getElem?_append_left hk] at hc
      exact ha k c hc
    · rw [List.getElem?_append_right (by omega)] at hc
      exact hb _ c hc

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The joint schedule**: the squeeze runs `sxs`, then the run of sumcheck slots `sch`, at the prover's log. -/
noncomputable def stCs (sxs : List (SqX K L)) (sch : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β)
    (P : List (QB L × Dig)) : List (CSub Dig) :=
  sqAt U sxs A P ++ csAt U sch A P

/-- **The joint skeleton** (the same at every log). -/
noncomputable def stCsSk (sxs : List (SqX K L)) (sch : List (SlotX K L)) : List CSk :=
  sqSk sxs ++ WinSc.scSk U sch

theorem stCs_sk (sxs : List (SqX K L)) (sch : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β)
    (P : List (QB L × Dig)) : (stCs U sxs sch A P).map CSub.sk = stCsSk U sxs sch := by
  unfold stCs stCsSk
  rw [List.map_append, sqAt_sk]
  exact congrArg (sqSk sxs ++ ·) (slotSubs_sk_at U sch (proverLog A P) [])

/-- Every sub-protocol of the joint schedule is a squeeze run of `sxs` or a slot of `sch` at its window. -/
theorem stCs_mem (sxs : List (SqX K L)) (sch : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β)
    (P : List (QB L × Dig)) (c : CSub Dig) (hc : c ∈ stCs U sxs sch A P) :
    (∃ sx ∈ sxs, c = sqSub U sx (proverLog A P))
      ∨ ∃ k sl, sch[k]? = some sl
        ∧ c = slotSub U (sl.at (proverLog A P)) (slotsLenX (sch.take k) + sl.s) := by
  rcases List.mem_append.mp hc with h | h
  · left
    unfold sqAt at h
    obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp h
    exact ⟨sx, hsx, rfl⟩
  · right
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    rw [csAt, slotSubs_getElem?] at hk
    obtain ⟨sl, hsl', rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [slotsAt, List.getElem?_map] at hsl'
    obtain ⟨slx, hx, rfl⟩ := Option.map_eq_some_iff.mp hsl'
    refine ⟨k, slx, hx, ?_⟩
    rw [slotsLen_take_at]
    rfl

/-- **The joint schedule's windows start after `s` entries** (at every log). -/
theorem stCs_win (sxs : List (SqX K L)) (sch : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hws : ∀ sx ∈ sxs, s < sx.a) (hwc : ∀ k sl, sch[k]? = some sl → s < slotsLenX (sch.take k) + sl.s) :
    ∀ P, ∀ c ∈ stCs U sxs sch A P, s < c.a := by
  intro P c hc
  rcases List.mem_append.mp hc with h | h
  · exact WinSq.sqW_win U sxs A s hws P c h
  · exact WinSc.scW_win U sch A s hwc P c h

/-- **`hround` for the joint schedule at any reader and steps**: each squeeze run's round `e·fibC/|Dig|`, each slot's
`d·fibC/|Dig|`, capped by `WinSc.scEps emax`. -/
theorem stCs_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (sxs : List (SqX K L)) (sch : List (SlotX K L)) (emax : ℕ)
    (hR : ∀ sx ∈ sxs, sx.Rbr) (he : ∀ sx ∈ sxs, sx.e ≤ emax) (hsl : ∀ sl ∈ sch, sl.d < gP ∧ sl.d ≤ emax)
    {β : Type} (A : OC (QB L) Dig β) {It' : Type} (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S)
    (P : List (QB L × Dig)) (τ : List (It' × Dig)) (it : It')
    (hbd : ∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (stCs U sxs sch A) toT P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → Dig)).toOuterMeasure
      {b | csSt W (stCs U sxs sch A) toT P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W (stCsSk U sxs sch) (WinSc.scEps emax) toT τ it :=
  csW_round W hW (stCs U sxs sch A) (stCsSk U sxs sch) (fun P => stCs_sk U sxs sch A P) (WinSc.scEps emax)
    (fun P c hc => by
      rcases stCs_mem U sxs sch A P c hc with ⟨sx, hsx, rfl⟩ | ⟨k, sl, hk, rfl⟩
      · exact sqSub_rbr U hbij sx (hR sx hsx) _
      · exact slotSub_rbr U hbij (sl.at _) (hsl sl (List.mem_of_getElem? hk)).1 _)
    (fun P c hc => by
      rcases stCs_mem U sxs sch A P c hc with ⟨sx, hsx, rfl⟩ | ⟨k, sl, hk, rfl⟩
      · exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (he sx hsx))) _
      · exact ENNReal.div_le_div_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (hsl sl (List.mem_of_getElem? hk)).2)) _)
    (fun P k c _ _ _ _ hc _ _ _ _ hrel => by
      rcases stCs_mem U sxs sch A P c (List.mem_of_getElem? hc) with ⟨sx, -, rfl⟩ | ⟨k', sl, -, rfl⟩
      · exact absurd hrel id
      · exact absurd hrel id)
    toT S hS P τ it hbd hns

end Gen

/-! ## 2. The joint window on a forest root -/

section Forest

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}

/-- **`hround` for the joint window on a forest root** (the guarded state on `stepsF`, window rule `Wf (· + o)`). -/
theorem stCsF_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (kS : Option Dig) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sxs : List (SqX K L)) (sch : List (SlotX K L)) (emax : ℕ)
    (hR : ∀ sx ∈ sxs, sx.Rbr) (he : ∀ sx ∈ sxs, sx.e ≤ emax) (hsl : ∀ sl ∈ sch, sl.d < gP ∧ sl.d ≤ emax)
    {β : Type} (A : OC (QB L) Dig β) (s : ℕ) (P : List (QB L × Dig))
    (τ : List (ItF R Ks L × Dig)) (it : ItF R Ks L) (hin : csIn s (τ.map Prod.fst))
    (hbd : ∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items)
    (hns : ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P τ) :
    (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
      {b | gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P
        (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))}
      ≤ csE (fun c => Wf (c + o)) (stCsSk U sxs sch) (WinSc.scEps emax) (toTF R Ks L off o) τ it :=
  gW_round (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o)
    (stepsF R Ks L off Wf hW hW64) _ P τ it hin
    (fun hns' => stCs_round U hbij (fun c => Wf (c + o)) (fun _ => hW _) sxs sch emax hR he hsl A
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **`hstab` for the joint window on a forest root**, from the one-key stability (at `s` entries of `chainEncB kS`)
of the squeeze runs' states and of the slots' statements. -/
theorem stCsF_stab {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (sxs : List (SqX K L))
    (sch : List (SlotX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ) (hws : ∀ sx ∈ sxs, s < sx.a)
    (hwc : ∀ k sl, sch[k]? = some sl → s < slotsLenX (sch.take k) + sl.s)
    (hstabQ : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kS domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext))
    (hstabS : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kS domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sl ∈ sch, ∀ ext : List (TItem × Dig),
        sl.stmt (proverLog A P) (τ.map entB ++ ext) = sl.stmt (proverLog A P') (τ.map entB ++ ext))
    (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
    (hcF : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = H e.1) :
    (gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P τ
        ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P' τ)
      ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
        (gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
          ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) (stCs U sxs sch A) (toTF R Ks L off o) P'
            (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  gW_stab (chainEncB kS domain hs L hL) ((forestJ R Ks L st hinj hst).toEnc c) (RlF R Ks L kS)
    (forestJ_start kS domain hs hL c hc) (forest_link_rel R Ks L st hinj hst kS domain hs hL c)
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kS o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) (stCs U sxs sch A) s (stCs_win U sxs sch A s hws hwc)
    (fun H1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
      unfold stCs
      rw [allSt_app, allSt_app]
      refine and_congr ?_ ?_
      · unfold sqAt
        refine allSt_sq_congr U (fun c => Wf (c + o)) sxs _ _ _ (fun sx hsx => ?_)
        have hlt := hws sx hsx
        have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take sx.a
            = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (sx.a - s) := by
          rw [List.take_append, List.take_of_length_le (by omega), hτl]
        rw [e]
        exact hstabQ H1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx hsx _
      · unfold csAt
        refine allSt_slotsAt_congr U (fun c => Wf (c + o)) sch _ _ _ (fun k sl hsl => ?_)
        have hlt := hwc k sl hsl
        have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take (slotsLenX (sch.take k) + sl.s)
            = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (slotsLenX (sch.take k) + sl.s - s) := by
          rw [List.take_append, List.take_of_length_le (by omega), hτl]
        rw [e]
        exact hstabS H1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl (List.mem_of_getElem? hsl) _)
    H P P' τ qs hcF hin hq hpre hans

/-- **A schedule's event on the stage trace is the window's event on the nest root** (`WinGd.stW_event` for ANY
schedule `cs` whose windows start after `s` entries): an `everSt W1` of the schedule at the log `RL` on the stage trace
implies the guarded window is not escaped at the first `s` heads and escaped at the end. -/
theorem stCsN_event (hL64 : L < 2 ^ 64) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
    (o : UInt64) (hoff : off kS = o) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) {α : Type}
    (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (hE : everSt W1 (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlN R L kS) s (fun c => Wf (c + o)) cs (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          (((liftNK R L kS (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items))
      ∧ gSt (RlN R L kS) s (fun c => Wf (c + o)) cs (toTO R L off o) RL
        ((nestEncB R kS domain hs L hL).chainFrom G []
          ((liftNK R L kS (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items)) := by
  have hss : Link.stpsOps (Link.opsStps (ops (A.run G))) = ops (A.run G) := Link.stpsOps_opsStps _
  have hfit' : ∀ op ∈ Link.stpsOps (Link.opsStps (ops (A.run G))), op.len ≤ L := by rw [hss]; exact hfit
  have hnr' : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps (ops (A.run G)))), ¬ rekeyShaped R t := by
    rw [hss]; exact hnr
  have hheads : ∀ t ∈ Link.stpHeads 0 (Link.opsStps (ops (A.run G))), ¬ rekeyShaped R t :=
    fun t ht => hnr' t (Link.stpHeads_mem _ 0 _ hok t ht)
  refine ⟨gW_start (nestEncB R kS domain hs L hL) (RlN R L kS) _ _ _ _ s hwin RL G _ ?_, ?_⟩
  · rw [liftNK_take_len R L kS off o hoff Wf hW hW64 _ hheads s]
    have hok' : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G)) ++ []) := by
      rw [List.append_nil]; exact hok
    have hfh : ∀ it ∈ Link.stpHeads 0 (Link.opsStps (ops (A.run G)) ++ []), it.Ok ∧ it.len ≤ L := by
      rw [List.append_nil]
      intro it hit
      exact opItems_fit L hL64 0 _ hfit' it (Link.stpHeads_mem _ 0 _ hok it hit)
    have := Link.heads_single L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) (ops (A.run G)) [] 0 s hsl
      hok' hfh
    rw [List.append_nil] at this
    exact this.le
  · refine ⟨⟨_, List.forall₂_take s (chainFrom_rel (chainEncB kS domain hs L hL) (nestEncB R kS domain hs L hL)
      (RlN R L kS) rfl (nest_link_rel R L kS domain hs hL) G _ _ [] [] List.Forall₂.nil
      (flatMap_rel (RlN R L kS) _ _ (stepsK_rel R L kS off o hoff Wf hW hW64)
        (liftNK_rel R L kS _ hheads)))⟩, ?_⟩
    unfold csSt
    have hc := cChainN_stps R L kS domain hs hL hL64 off o hoff Wf hW hW64 G _ hok hfit' hnr'
    unfold cChain at hc
    rw [hc, hss]
    exact (everSt_agree _ W1 _ _ (WinSc.wAgree_opTrace _ (liftH G) _ _ hok)).mpr hE

/-- **A schedule's event on the stage trace is the window's event on the FOREST root** (`stCsN_event` through the
`Subtype.val` layer, as `WinSt.stF_event`). -/
theorem stCsF_event (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) {α : Type}
    (A : OC (QB L) Dig α) (ops : α → List Op) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (hE : everSt W1 (cs RL) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  have hm : ∀ hd : List (ItF R Ks L),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)).map
          (valE R Ks L)
        = (nestEncB R kS domain hs L hL).chainFrom G []
          ((hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items) := by
    intro hd
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc, flatMap_stepsF_val]
  obtain ⟨hA, hB⟩ := stCsN_event R hL64 kS domain hs hL off o hoff Wf hW hW64 cs s hwin A ops G RL hok hfit hnr hsl hE
  rw [gSt_val R Ks L off kS, gSt_val R Ks L off kS, hm, hm, wsMapTake, liftF_val]
  exact ⟨hA, hB⟩

end Forest

/-! ## 3. The stage instance: define draws, LogUp and the slots, from a reading -/

section Stage

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The stage slots' statements are stable** at two logs (they read the view below `s`; `jcsf_vw_stab`). -/
theorem stSl_stab0 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (s : ℕ)
    (hF : ∀ k sn, VwLoc s (fun v => F v k sn)) {γ : Type} (A : OC (QB L) Dig γ) :
    ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) →
      ∀ sl ∈ stgSchedV P0 m hdrLen hostOf (Block.absOfC (chainEncB key domain hs L hL)) F,
        ∀ ext : List (TItem × Dig),
          sl.stmt (proverLog A P) (τ.map entB ++ ext) = sl.stmt (proverLog A P') (τ.map entB ++ ext) := by
  intro G P P' τ qs hc hl hq hpre _ sl hsl ext
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsl
  show (match StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext) with
    | some (sn, _) => (F (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P) (τ.map entB ++ ext)) k sn,
        stgClaim hostOf k sn)
    | none => (fun _ => 0, Fp2.zero))
    = (match StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext) with
    | some (sn, _) => (F (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (proverLog A P') (τ.map entB ++ ext)) k sn,
        stgClaim hostOf k sn)
    | none => (fun _ => 0, Fp2.zero))
  cases StageFS.tSeenS P0 hdrLen m k (τ.map entB ++ ext) with
  | none => rfl
  | some p =>
    obtain ⟨sn, _⟩ := p
    have e := Stages.RunFS.jcsf_vw_stab key domain hs hL s (fun v => F v k sn) (hF k sn) A G P P' τ qs hc hl hq hpre
      ext
    exact Prod.ext e rfl

/-- **The stage slots' windows start after `s`** (from `s < stgDefPos … k + (draws k + 3)`). -/
theorem stSl_win (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (absOf : QB L → Option (List UInt8)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (s : ℕ) (hwin : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3)) :
    ∀ k sl, (stgSchedV P0 m hdrLen hostOf absOf F)[k]? = some sl →
      s < slotsLenX ((stgSchedV P0 m hdrLen hostOf absOf F).take k) + sl.s := by
  intro k sl hsl
  obtain ⟨hk, rfl⟩ := (stgSchedV_get P0 m hdrLen hostOf absOf F k sl).mp hsl
  rw [stgV_win P0 m hdrLen hostOf absOf F k hk.le]
  exact hwin k hk

/-- **The stage slots' degrees** (from the slot shapes' degrees). -/
theorem stSl_deg (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (absOf : QB L → Option (List UInt8)) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (emax : ℕ)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax) :
    ∀ sl ∈ stgSchedV P0 m hdrLen hostOf absOf F, sl.d < gP ∧ sl.d ≤ emax := by
  intro sl hsl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsl
  exact hd k (List.mem_range.mp hk)

/-- **THE STAGE'S DOOM AT A READING IS THE JOINT SCHEDULE'S `everSt W1`.** At a reading of the stage with ANY of the
three doomed disjuncts of `StgDoomAtV` (a define draw, LogUp, a slot), and the per-reading facts `StgDefAtV`,
`StgLkAtV`, `StgTermAtV`, the joint schedule (define draws, LogUp, then the slots) was doomed at a whole step's end and
is alive at the reading's end. -/
theorem stDLS_ever (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL81 : 81 ≤ L) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ)) (absOf : QB L → Option (List UInt8))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) (hdr : List Op) (core : Block.Core)
    (ch : List Fp2) (rs : List Block.SlotRec) (hrd : StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs)
    (hdoom : StgDoomAtV U key domain P0 Pof m hdrLen bgaOf hostOf absOf F Φ dg e Λ G Lg τ)
    (hDV : StgDefAtV U key domain P0 Pof m hdrLen bgaOf absOf Φ G Lg τ)
    (hLV : StgLkAtV U key domain Pof m hdrLen bgaOf absOf Λ G Lg τ)
    (hTV : StgTermAtV U key domain P0 Pof m hdrLen bgaOf absOf F G Lg τ) :
    everSt W1 ((stgDefsV P0 m hdrLen absOf Φ dg ++ [stgLkSqV m hdrLen e absOf Λ]).map (fun sx => sqSub U sx Lg)
      ++ slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg)) τ := by
  set sxs := stgDefsV P0 m hdrLen absOf Φ dg ++ [stgLkSqV m hdrLen e absOf Λ] with hsxs
  have hgeom1 : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2 :=
    fun ch k hk => (hgeom ch k hk).1
  -- the squeeze runs are alive at the reading (they read `StgDefAtV` / `StgLkAtV` only)
  have h2 : ∀ sx ∈ sxs, subSt W1 (sqSub U sx Lg) τ := by
    intro sx hsx
    rcases List.mem_append.mp hsx with hsx | hsx
    · exact ZK60.ProtocolClassify.stg_defs_V U P0 m hdrLen _ Φ dg _ _
        (ZK60.ProtocolClassify.stg_def_rd U key domain P0 Pof m hdrLen _
          (ZK60.ProtocolClassify.stgΦAt P0 m hdrLen Φ _) dg bgaOf G _ _ hdr core ch rs hrd (hP ch) (hgeom1 ch)
          (hgt ch)
          (ZK60.ProtocolClassify.stgDefAt_of_V U key domain P0 Pof m hdrLen bgaOf _ Φ G _ _ hP hgt hDV)) sx hsx
    · rw [List.mem_singleton] at hsx
      subst hsx
      exact (ZK60.ProtocolClassify.stg_lk_V U m hdrLen e _ Λ _ _).mp
        (ZK60.ProtocolClassify.stg_lk_rd U key domain Pof m hdrLen e _ (ZK60.ProtocolClassify.stgΛAt hdrLen Λ _)
          bgaOf G _ _ hdr core ch rs hrd
          (ZK60.ProtocolClassify.stgLkAt_of_V U key domain Pof m hdrLen bgaOf _ Λ G _ _ hLV))
  have hallQ : allSt W1 (sxs.map (fun sx => sqSub U sx Lg)) τ := by
    intro k c hc
    rw [List.getElem?_map] at hc
    obtain ⟨sx, hsx, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact h2 sx (List.mem_of_getElem? hsx)
  -- the slots are alive at the reading (`StgTermAtV`)
  have hallS : allSt W1 (slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg)) τ :=
    (stg_allSt_V U P0 m hdrLen hostOf absOf F _ _).mp
      (stg_sl_rd U hU key domain hs hL hL64 hL81 P0 Pof m hdrLen hostOf absOf (stgFAt P0 m hdrLen F _) bgaOf G _ _
        hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch) (hhost ch)
        (stgTermAt_of_V U key domain P0 Pof m hdrLen bgaOf absOf F G _ _ hP hgt hTV))
  refine csW_end W1 _ τ ?_ ((allSt_app W1 _ _ τ).mpr ⟨hallQ, hallS⟩)
  rcases hdoom hdr core ch rs hrd with hd | hd | ⟨k, q, hq, hn⟩
  · obtain ⟨h1, -⟩ := stDL_h12 U key domain P0 Pof m hdrLen bgaOf absOf Φ dg e Λ hP hgt hgeom1 G Lg τ hdr core ch rs
      hrd (Or.inl hd) hDV hLV
    obtain ⟨⟨k, c, hkc, hrest⟩, -⟩ := Stages.RunFS.jcsf_sq_event U sxs Lg τ τ rfl h1 h2
    exact ⟨k, c, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hkc).1]; exact hkc, hrest⟩
  · obtain ⟨h1, -⟩ := stDL_h12 U key domain P0 Pof m hdrLen bgaOf absOf Φ dg e Λ hP hgt hgeom1 G Lg τ hdr core ch rs
      hrd (Or.inr hd) hDV hLV
    obtain ⟨⟨k, c, hkc, hrest⟩, -⟩ := Stages.RunFS.jcsf_sq_event U sxs Lg τ τ rfl h1 h2
    exact ⟨k, c, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hkc).1]; exact hkc, hrest⟩
  · have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
    have hkl : k < P0.geom.slots.length := by
      rw [(hP ch).2, ← hslen]
      exact (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨h1, h2'⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd (hgt ch) k q hq
    have hpos : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
        = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
      rw [stg_stgDefPos (hP ch) m hdrLen k, (hP ch).1]
    refine ⟨(sxs.map (fun sx => sqSub U sx Lg)).length + k,
      slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg) (stgDefPos P0 m hdrLen k + (P0.draws k + 3)), ?_, ?_,
      tRem_W1 _, ?_, id⟩
    · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact Stages.RunSl.jcsf_sched_get U P0 m hdrLen hostOf absOf F Lg k hkl
    · show stgDefPos P0 m hdrLen k + (P0.draws k + 3) ≤ _
      rw [hpos]
      exact h2'
    · show ¬ (slotSub U _ (stgDefPos P0 m hdrLen k + (P0.draws k + 3))).St
        (τ.take (stgDefPos P0 m hdrLen k + (P0.draws k + 3))) []
      rw [hpos, h1]
      exact hn

end Stage

/-! ## 4. The stage window with slots, on the forest -/

section StageF

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}

/-- **The stage's slot schedule** at the stage root's absorb reader. -/
abbrev stSch (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) : List (SlotX K L) :=
  stgSchedV P0 m hdrLen hostOf (Block.absOfC (chainEncB kS domain hs L hL)) F

/-- **THE STAGE WINDOW WITH SLOTS ON THE FOREST, FROM A READING.** At the stage root `c` of key `kS`, a reading of the
stage on the prover's trace with the stage's doom `StgDoomAtV` (any of its three disjuncts) and the per-reading facts
is the joint window's start-not-escaped and end-escaped, at any log `RL` on which the prover's log reads back. -/
theorem stDLSF_event (hU : U ^ 2 = algebraMap GF K 7) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) {ι : Type}
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig)
    (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (c : ι) (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2)
    (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    {α : Type} (A : OC (QB L) Dig α) (ops : α → List Op) (s : ℕ)
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))))
    (hfit : ∀ op ∈ ops (A.run G), op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) (hsl : s ≤ (ops (A.run G)).length)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd kS domain L Pof m hdrLen bgaOf G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))) hdr core ch rs)
    (hdoom : StgDoomAtV U kS domain P0 Pof m hdrLen bgaOf hostOf (Block.absOfC (chainEncB kS domain hs L hL)) F Φ dg
      e Λ G (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
    (hDV : StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
    (hLV : StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
    (hTV : StgTermAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
      (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
        (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
        (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items))
      ∧ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
        (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
        (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (A.run G))))).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  have hE := stDLS_ever U hU kS domain hs hL hL64 hL81 P0 Pof m hdrLen bgaOf hostOf
    (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg e Λ F hP0 hgt hgeom hhost G (A.runLog G).2 _ hdr core ch rs hrd
    hdoom hDV hLV hTV
  refine stCsF_event R Ks hL64 st hinj hst kS hk domain hs hL c hc off o hoff Wf hW hW64 _ s
    (stCs_win U _ _ A s hws (stSl_win P0 m hdrLen hostOf _ F s hwk)) A ops G RL hok hfit hnr hsl ?_
  unfold stCs sqAt csAt
  rw [hP]
  exact hE

/-- **`hstab` for the stage window with slots on the forest** (`stCsF_stab` at `WinSt.stDL_stab0` and
`stSl_stab0`). -/
theorem stDLSF_stab {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (s : ℕ)
    (hΦ : ∀ k h, VwLoc s (fun v => Φ v k h)) (hΛ : VwLoc s Λ) (hF : ∀ k sn, VwLoc s (fun v => F v k sn))
    {β : Type} (A : OC (QB L) Dig β)
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
    (hcF : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = H e.1) :
    (gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
          (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
          (toTF R Ks L off o) P τ
        ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
          (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
          (toTF R Ks L off o) P' τ)
      ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
        (gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
            (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
            (toTF R Ks L off o) P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
          ↔ gSt (RlF R Ks L kS) s (fun c => Wf (c + o))
            (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F) A)
            (toTF R Ks L off o) P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  stCsF_stab U R Ks st hinj hst kS domain hs hL c hc off o hoff Wf hW hW64 _ _ A s hws
    (stSl_win P0 m hdrLen hostOf _ F s hwk) (stDL_stab0 kS domain hs hL P0 m hdrLen Φ dg e Λ s hΦ hΛ A)
    (stSl_stab0 kS domain hs hL P0 m hdrLen hostOf F s hF A) H P P' τ qs hcF hin hq hpre hans

end StageF

/-! ## 5. The plug-in for the closure lane -/

section Plug

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
  (s0 emax : ℕ)
variable {W α β : Type}

/-- **Window `w` IS the stage root's joint window with slots** (data equations only), at the run prover `Ap`, the
projection `f` of its output to the stage prover's (`Ap.bind (ret ∘ f)`) and the stage's operations `ops`. -/
structure IsStSWin (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s0
  St_eq : Wd.St w = gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s_eq : Wd.s w = s0
  heads_eq : Wd.heads w = fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e_eq : Wd.e w = csE (fun c => Wf (c + o))
    (stCsSk U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F))
    (WinSc.scEps emax) (toTF R Ks L off o)

/-- **The stage window's bad event (with slots)** at the stage prover `A`: the trace's side conditions, a reading of the
stage, the stage's doom `StgDoomAtV` at the prover's log (a doomed define draw, LogUp run or slot), and the three
per-reading facts (`StgDefAtV`, `StgLkAtV`, `StgTermAtV`). -/
def EvStSJ (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))) ∧ (∀ op ∈ ops (A.run G), op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) ∧ s0 ≤ (ops (A.run G)).length
    ∧ (∃ hdr core ch rs, StgRd kS domain L Pof m hdrLen bgaOf G
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))) hdr core ch rs)
    ∧ StgDoomAtV U kS domain P0 Pof m hdrLen bgaOf hostOf (Block.absOfC (chainEncB kS domain hs L hL)) F Φ dg e Λ G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
    ∧ StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
    ∧ StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
    ∧ StgTermAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
        (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))

variable {U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F s0 emax}
variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}

/-- **`hround` at a stage window with slots** (`stCsF_round`). -/
theorem stSPlug_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.Rbr)
    (he : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.e ≤ emax)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hw : IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact stCsF_round U R Ks hbij kS off o Wf hW hW64 _ _ emax hR he (stSl_deg P0 m hdrLen hostOf _ F emax hd) _ s0 P
    τ it hin hbd hns

/-- **The cap at a stage window with slots**: `WinSc.scEps emax`. -/
theorem stSPlug_e
    (hw : IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ τ it, Wd.e w τ it ≤ WinSc.scEps emax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a stage window with slots** (`stDLSF_stab`). -/
theorem stSPlug_stab (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h)) (hΛ : VwLoc s0 Λ)
    (hF : ∀ k sn, VwLoc s0 (fun v => F v k sn))
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact stDLSF_stab U R Ks st hinj hst kS domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 P0 m hdrLen hostOf
    Φ dg e Λ F s0 hΦ hΛ hF _ hws hwk H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at a stage window with slots** (`WinCs.csW_cov`). -/
theorem stSPlug_cov
    (hw : IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s0 (Wd.heads w a) pre it post h hsw

/-- **`hEv` at a stage window with slots** (`stDLSF_event` on the run log, `WinM.mW_proverLog`): the stage's bad event
`EvStSJ` at the stage prover `Ap.bind (ret ∘ f)` is a window event on the run log of `runF`. -/
theorem stSPlug_ev (hU : U ^ 2 = algebraMap GF K 7) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (hoff : off kS = o)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvStSJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F s0
      (Ap.bind (fun a => OC.ret (f a))) ops G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hok, hfit, hnr, hsl, ⟨hdr, core, ch, rs, hrd⟩, hdoom, hDV, hLV, hTV⟩ := hev
  have hP := WinM.mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have h := stDLSF_event U R Ks hU hL64 hL81 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW
    hW64 P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F hP0 hgt hgeom hhost (Ap.bind (fun a => OC.ret (f a))) ops s0 hws hwk
    G _ hP hok hfit hnr hsl hdr core ch rs hrd hdoom hDV hLV hTV
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  rw [hr] at h
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact h

end Plug

/-! ## Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
  (o : UInt64) (Wf : UInt64 → ℕ) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
  (s0 emax : ℕ) {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op) (c : ι)

/-- **The one-window family built from `IsStSWin`'s data** (root `c`). -/
noncomputable def stSWd : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := csE (fun c => Wf (c + o))
    (stCsSk U (stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ) (stSch kS domain hs hL P0 m hdrLen hostOf F))
    (WinSc.scEps emax) (toTF R Ks L off o)

/-- **`IsStSWin` is inhabited** at every parameter: `stSWd`'s window at a root whose start is the stage's. -/
theorem stSWd_is (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStSWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax
      (stSWd U R Ks kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Ap f ops c) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

end NonVac

section NonVacFix

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (rAll)

/-- A one-variable slot over `GF` at window offset `1`. -/
def fxSl : SlotX GF 64 := ⟨1, 1, 1, fun _ _ => (fun _ => 1, Fp2.zero)⟩

/-- The joint schedule of one squeeze run and one slot has two sub-protocols. -/
theorem stCs_fix : (stCs (K := GF) 0 [WinSq.sqX1] [fxSl] (OC.ret ()) []).length = 2 := rfl

/-- The second sub-protocol of that schedule is the slot, at its window `1`. -/
theorem stCs_fix_get : ((stCs (K := GF) 0 [WinSq.sqX1] [fxSl] (OC.ret ()) []).map CSub.a)[1]? = some 1 := rfl

/-- The fixture's start query: the empty domain's start under the key `none`. -/
def fxStS : Unit → QB 128 := fun _ => (none, ⟨startMsg [], by decide⟩)

theorem fxLS : (startMsg []).length ≤ 128 := by decide

/-- The component's non-vacuity (gate convention): at the empty domain, key `none`, for EVERY stage parameter `P0`,
define polynomials `Φ` and slot polynomials `F`, the one-window family `stSWd` meets `IsStSWin` (the structure is
inhabited); the joint schedule of a squeeze run and a slot has two sub-protocols, the slot second at its window; and the
cap `WinSc.scEps 5` is strictly between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises c := fxStS c = (none, ⟨startMsg [], fxLS⟩)
  honestAccepts c := (∀ (P0 : Block.BlockParams)
      (Φ : StgVw 128 → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF)
      (F : StgVw 128 → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → GF) → GF),
      IsStSWin (K := GF) 0 rAll (· = none) fxStS none rfl [] rfl fxLS (fun _ => 0) 0 (fun _ => 1) P0 0 0 (fun _ => [])
        Φ (fun _ => 0) 0 (fun _ _ => True) F 1 5
        (stSWd (K := GF) 0 rAll (· = none) none rfl [] rfl fxLS (fun _ => 0) 0 (fun _ => 1) P0 0 0 (fun _ => []) Φ
          (fun _ => 0) 0 (fun _ _ => True) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) c)
        (OC.ret ()) (fun _ => ()) (fun _ => []) ())
    ∧ (stCs (K := GF) 0 [WinSq.sqX1] [fxSl] (OC.ret ()) []).length = 2
    ∧ ((stCs (K := GF) 0 [WinSq.sqX1] [fxSl] (OC.ret ()) []).map CSub.a)[1]? = some 1
    ∧ (0 : ℝ≥0∞) < WinSc.scEps 5 ∧ WinSc.scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, fun P0 Φ F => stSWd_is (K := GF) 0 rAll (· = none) fxStS none rfl [] rfl fxLS (fun _ => 0) 0 (fun _ => 1) P0
    0 0 (fun _ => []) Φ (fun _ => 0) 0 (fun _ _ => True) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl,
    stCs_fix, stCs_fix_get, WinSc.scEps_pos, WinSc.scEps_lt_one⟩

end NonVacFix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS
