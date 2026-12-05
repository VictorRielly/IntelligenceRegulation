/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W24: **the stage UNION window** (IN-C, OUT-C), the
ruling on FINDING 6 (option (b')): ONE window per stage on the existing stage root (`RelInst.JStW` unchanged), whose
state is the DISJUNCTION of three schedules with the common start `s0` (the exact mirror of `WinBU.IsBUWin` at `n = 3`):

* schedule `0`: the stage slots' sumchecks (`csAt U (stSch …)`, no squeeze run);
* schedule `1`: the stage define draws (`sqAt U (stgDefsV …)`);
* schedule `2`: the stage LogUp run (`sqAt U [stgLkSqV …]`).

Each schedule is `WinStS.stCs U (stUSx … i) (stUSc … i)`, so `WinStS`'s round, stability and event lemmas apply per
schedule. Unlike `WinStS.EvStSJ` (one joint state, needing every per-reading fact at once), the union window's event
`EvStUJ` asks, per branch, ONLY the fact of that branch: a slot doomed at its start with `StgTermAtV`, a doomed define
draw with `StgDefAtV`, or a doomed LogUp run with `StgLkAtV`, each at its own reading.

* `stUSx`, `stUSc`, `stUSx_mem`, `stUSc_mem`, `stUSc_win` (the three schedules and their membership in the joint lists);
* **`stUF_start`** (any schedule whose windows start after `s` is not escaped at the first `s` heads of a stage's
  operations on the forest root; no event needed);
* the branches at a reading: `StUSl`, `StUDf`, `StULk`, **`stUSl_ever`**, **`stUDf_ever`**, **`stULk_ever`** (each
  branch is its schedule's `everSt W1`);
* **`IsStUWin`** (data equations), **`EvStUJ`**, **`stUPlug_round`** (the union bound of the three schedules' rounds),
  **`stUPlug_e`** (cap `3·scEps emax`), **`stUPlug_stab`**, **`stUPlug_cov`**, **`stUPlug_ev`**; inhabitation `stUWd`,
  `stUWd_is`;
* the caps: `stU_scEps_mul` (`n·scEps a = scEps (n·a)`), **`stUCap_lt_one`** (`3·scEps (2^19) < 1` at IN-C and
  `3·scEps (2^16) < 1` at OUT-C, both below `WinCapLS.jLkCap`), `stUCap_pos`.

Named premises (as `WinStS.IsStSWin`'s; none carries a conclusion): the round bounds `hR` and degrees, `he`, `hd`, the
windows after `s0` (`hws`, `hwk`), `VwLoc s0` of `Φ`, `Λ`, `F`, `StgSame`, slot geometry within `L`, hosting, `81 ≤ L`,
`U² = 7`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the union bound at three copies of `WinCs`'s one-round schedule
(`stU_round3`: the union's escape set at `WinCs.tau0` and the next squeeze is at most the sum of the three charges), its
member (`stU_mem3`: digest `0`, a member of the bad event), the evaluated bound `3·(1/64) < 1` (`stU_lt_one3`), the
failure fixture's start `WinCs.c1_tau0_not` (the chain before the squeeze is not escaped), `IsStUWin` inhabited at every
stage parameter (`stUWd_is`), and both stage caps strictly between `0` and `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCapLS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc StgRd StgDefAtV StgLkAtV StgTermAtV stgDefSqV stgDefsV stgLkSqV
  stgDrawing stgDefPos StgSame stgSlotV stgSchedV stgN stgVw stg_rd_slot stg_stgDefPos stg_allSt_V stg_sl_rd stgFAt
  stgTermAt_of_V)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStP (stSxs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (stCs stCsSk stCs_win stCsF_round stCsF_stab stCsF_event stSch
  stSl_stab0 stSl_win stSl_deg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU (union_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open scoped ENNReal

/-! ## 1. The three schedules -/

section Sched

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The squeeze runs of schedule `i`**: none (`0`, the slots), the define draws (`1`), the LogUp run (`≥ 2`). -/
noncomputable def stUSx (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) : ℕ → List (SqX K L)
  | 0 => []
  | 1 => stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg
  | _ + 2 => [stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ]

/-- **The slots of schedule `i`**: the stage's slot schedule at `0`, none otherwise. -/
noncomputable def stUSc (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) : ℕ → List (SlotX K L)
  | 0 => stSch kS domain hs hL P0 m hdrLen hostOf F
  | _ + 1 => []

variable (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)

/-- Every squeeze run of a schedule is one of the joint list `stSxs`. -/
theorem stUSx_mem (i : ℕ) (sx : SqX K L) (h : sx ∈ stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) :
    sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ := by
  rcases i with _ | _ | i
  · exact absurd h (by simp [stUSx])
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-- Every slot of a schedule is one of the stage's slot schedule. -/
theorem stUSc_mem (i : ℕ) (sl : SlotX K L) (h : sl ∈ stUSc kS domain hs hL P0 m hdrLen hostOf F i) :
    sl ∈ stSch kS domain hs hL P0 m hdrLen hostOf F := by
  rcases i with _ | i
  · exact h
  · exact absurd h (by simp [stUSc])

/-- **Every schedule's slots start after `s`** (from `s < stgDefPos … k + (draws k + 3)`). -/
theorem stUSc_win (s : ℕ) (hwk : ∀ k, k < P0.geom.slots.length → s < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (i : ℕ) :
    ∀ k sl, (stUSc kS domain hs hL P0 m hdrLen hostOf F i)[k]? = some sl →
      s < slotsLenX ((stUSc kS domain hs hL P0 m hdrLen hostOf F i).take k) + sl.s := by
  rcases i with _ | i
  · exact stSl_win P0 m hdrLen hostOf _ F s hwk
  · intro k sl h
    exact absurd h (by simp [stUSc])

end Sched

/-! ## 2. The start on the forest root -/

section Start

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}

/-- **A stage window is not escaped at its first `s` heads** (any schedule whose windows start after `s`; the first
`s` heads of the stage's operations are single items under the forest rule). No event is needed. -/
theorem stUF_start (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kS : Option Dig) (hk : Ks kS) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (c : ι)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (off : Option Dig → UInt64) (o : UInt64) (hoff : off kS = o)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (opsL : List Op) (G : QB L → Dig) (RL : List (QB L × Dig))
    (hok : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps opsL)) (hfit : ∀ op ∈ opsL, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 opsL, ¬ rekeyShaped R t) (hsl : s ≤ opsL.length) :
    ¬ gSt (RlF R Ks L kS) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps opsL))).take s).flatMap
            (stepsF R Ks L off Wf hW hW64).items)) := by
  have hss : Link.stpsOps (Link.opsStps opsL) = opsL := Link.stpsOps_opsStps _
  have hfit' : ∀ op ∈ Link.stpsOps (Link.opsStps opsL), op.len ≤ L := by rw [hss]; exact hfit
  have hnr' : ∀ t ∈ opItems 0 (Link.stpsOps (Link.opsStps opsL)), ¬ rekeyShaped R t := by
    rw [hss]; exact hnr
  have hheads : ∀ t ∈ Link.stpHeads 0 (Link.opsStps opsL), ¬ rekeyShaped R t :=
    fun t ht => hnr' t (Link.stpHeads_mem _ 0 _ hok t ht)
  have hN : ¬ gSt (RlN R L kS) s (fun c => Wf (c + o)) cs (toTO R L off o) RL
      ((nestEncB R kS domain hs L hL).chainFrom G []
        (((liftNK R L kS (Link.stpHeads 0 (Link.opsStps opsL))).take s).flatMap
          (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items)) := by
    refine gW_start (nestEncB R kS domain hs L hL) (RlN R L kS) _ _ _ _ s hwin RL G _ ?_
    rw [liftNK_take_len R L kS off o hoff Wf hW hW64 _ hheads s]
    have hok' : Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps opsL ++ []) := by
      rw [List.append_nil]; exact hok
    have hfh : ∀ it ∈ Link.stpHeads 0 (Link.opsStps opsL ++ []), it.Ok ∧ it.len ≤ L := by
      rw [List.append_nil]
      intro it hit
      exact opItems_fit L hL64 0 _ hfit' it (Link.stpHeads_mem _ 0 _ hok it hit)
    have := Link.heads_single L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) opsL [] 0 s hsl hok' hfh
    rw [List.append_nil] at this
    exact this.le
  have hm : ∀ hd : List (ItF R Ks L),
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)).map
          (valE R Ks L)
        = (nestEncB R kS domain hs L hL).chainFrom G []
          ((hd.map Subtype.val).flatMap (ZK60.Lib.SegmentRun.JTower.stepsK R L off Wf hW hW64).items) := by
    intro hd
    rw [forest_chain_val R Ks L st hinj hst kS domain hs hL c hc, flatMap_stepsF_val]
  rw [gSt_val R Ks L off kS, hm, wsMapTake, liftF_val]
  exact hN

end Start

/-! ## 3. The three branches at a reading -/

section Branch

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable (key : Option Dig) (domain : List UInt8) (P0 : Block.BlockParams) (Pof : List Fp2 → Block.BlockParams)
  (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (hostOf : ℕ → List (ℕ × ℕ))
  (absOf : QB L → Option (List UInt8))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
  (Λ : StgVw L → List (List UInt8 × K) → Prop) (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
  (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))

/-- **The slot branch**: a reading of the stage with a slot whose sumcheck starts from a false claim (the negation of
`RunSl.jcsf_slotStart_of`'s premise). -/
def StUSl : Prop :=
  ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs
    ∧ ∃ k q', core.slots[k]? = some q' ∧ ¬ (slotSub U ((stgSlotV P0 m hdrLen hostOf absOf F k).at Lg)
        (stgDefPos P0 m hdrLen k + (P0.draws k + 3))).St
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k)
          ++ Block.slotPreOps (Pof ch) k q')) []

/-- **The define branch**: a reading of the stage with a doomed define draw. -/
def StUDf : Prop :=
  ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs
    ∧ ∃ k ∈ stgDrawing P0, ¬ (stgDefSqV P0 m hdrLen absOf Φ dg k).St Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (Pof ch) core m ++ Block.fullOps (Pof ch) 0 (core.slots.take k))) []

/-- **The LogUp branch**: a reading of the stage with a doomed LogUp run. -/
def StULk : Prop :=
  ∃ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs
    ∧ ¬ (stgLkSqV m hdrLen e absOf Λ).St Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (Pof ch) core)) []

/-- **THE SLOT BRANCH IS SCHEDULE `0`'S `everSt W1`** (needs only `StgTermAtV`): the slots-only schedule was doomed at
the slot's start and every slot is alive at the reading's end. -/
theorem stUSl_ever (hU : U ^ 2 = algebraMap GF K 7) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (hP : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hE : StUSl U key domain P0 Pof m hdrLen bgaOf hostOf absOf F G Lg τ)
    (hTV : StgTermAtV U key domain P0 Pof m hdrLen bgaOf absOf F G Lg τ) :
    everSt W1 (([] : List (SqX K L)).map (fun sx => sqSub U sx Lg)
      ++ slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg)) τ := by
  obtain ⟨hdr, core, ch, rs, hrd, k, q, hq, hn⟩ := hE
  have hallQ : allSt W1 (([] : List (SqX K L)).map (fun sx => sqSub U sx Lg)) τ := by
    intro k c hc
    simp at hc
  have hallS : allSt W1 (slotSubs U (slotsAt (stgSchedV P0 m hdrLen hostOf absOf F) Lg)) τ :=
    (stg_allSt_V U P0 m hdrLen hostOf absOf F _ _).mp
      (stg_sl_rd U hU key domain hs hL hL64 hL81 P0 Pof m hdrLen hostOf absOf (stgFAt P0 m hdrLen F _) bgaOf G _ _
        hdr core ch rs hrd (hP ch) (hgeom ch) (hgt ch) (hhost ch)
        (stgTermAt_of_V U key domain P0 Pof m hdrLen bgaOf absOf F G _ _ hP hgt hTV))
  refine csW_end W1 _ τ ?_ ((WinStS.allSt_app W1 _ _ τ).mpr ⟨hallQ, hallS⟩)
  have hslen : core.slots.length = (Pof ch).geom.slots.length := hrd.2.2.2.1.1
  have hkl : k < P0.geom.slots.length := by
    rw [(hP ch).2, ← hslen]
    exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨h1, h2'⟩ := stg_rd_slot key domain Pof m hdrLen bgaOf G _ hdr core ch rs hrd (hgt ch) k q hq
  have hpos : stgDefPos P0 m hdrLen k + (P0.draws k + 3)
      = stgDefPos (Pof ch) m hdrLen k + ((Pof ch).draws k + 3) := by
    rw [stg_stgDefPos (hP ch) m hdrLen k, (hP ch).1]
  refine ⟨(([] : List (SqX K L)).map (fun sx => sqSub U sx Lg)).length + k,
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

/-- **THE DEFINE BRANCH IS SCHEDULE `1`'S `everSt W1`** (needs only `StgDefAtV`). -/
theorem stUDf_ever (hP : ∀ ch, StgSame P0 (Pof ch))
    (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2)
    (hE : StUDf key domain P0 Pof m hdrLen bgaOf absOf Φ dg G Lg τ)
    (hDV : StgDefAtV U key domain P0 Pof m hdrLen bgaOf absOf Φ G Lg τ) :
    everSt W1 ((stgDefsV P0 m hdrLen absOf Φ dg).map (fun sx => sqSub U sx Lg)
      ++ slotSubs U (slotsAt ([] : List (SlotX K L)) Lg)) τ := by
  obtain ⟨hdr, core, ch, rs, hrd, k, hk, hn⟩ := hE
  obtain ⟨h1, h2⟩ := stDef_h12 U key domain P0 Pof m hdrLen bgaOf absOf Φ dg hP hgt hgeom G Lg τ hdr core ch rs hrd k
    hk hn hDV
  obtain ⟨hdoom, hall⟩ := Stages.RunFS.jcsf_sq_event U _ Lg τ τ rfl h1 h2
  have e0 : slotSubs U (slotsAt ([] : List (SlotX K L)) Lg) = [] := rfl
  rw [e0, List.append_nil]
  exact csW_end W1 _ τ hdoom hall

/-- **THE LOGUP BRANCH IS SCHEDULE `2`'S `everSt W1`** (needs only `StgLkAtV`). -/
theorem stULk_ever (hE : StULk key domain Pof m hdrLen bgaOf absOf e Λ G Lg τ)
    (hLV : StgLkAtV U key domain Pof m hdrLen bgaOf absOf Λ G Lg τ) :
    everSt W1 ([stgLkSqV m hdrLen e absOf Λ].map (fun sx => sqSub U sx Lg)
      ++ slotSubs U (slotsAt ([] : List (SlotX K L)) Lg)) τ := by
  obtain ⟨hdr, core, ch, rs, hrd, hn⟩ := hE
  obtain ⟨h1, h2⟩ := stLk_h12 U key domain Pof m hdrLen bgaOf e absOf Λ G Lg τ hdr core ch rs hrd hn hLV
  obtain ⟨hdoom, hall⟩ := Stages.RunFS.jcsf_sq_event U _ Lg τ τ rfl h1 h2
  have e0 : slotSubs U (slotsAt ([] : List (SlotX K L)) Lg) = [] := rfl
  rw [e0, List.append_nil]
  exact csW_end W1 _ τ hdoom hall

end Branch

/-! ## 4. The union plug-in -/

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

/-- **Window `w` IS the stage root's union window** of the three schedules (data equations only), at the run prover
`Ap`, the projection `f` and the stage's operations `ops`: its state is SOME schedule's guarded state, its error the
sum of the three charges. -/
structure IsStUWin (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kS, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s0
  St_eq : Wd.St w = fun P τ => ∃ i < 3, gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P τ
  s_eq : Wd.s w = s0
  heads_eq : Wd.heads w = fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e_eq : Wd.e w = fun τ it => ∑ i ∈ Finset.range 3, csE (fun c => Wf (c + o))
    (stCsSk U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i))
    (WinSc.scEps emax) (toTF R Ks L off o) τ it

/-- **The stage union window's bad event** at the stage prover `A`: the trace's side conditions, and ONE branch with
ONLY its own per-reading fact: a slot doomed at its start with `StgTermAtV`, a doomed define draw with `StgDefAtV`, or a
doomed LogUp run with `StgLkAtV` (each at the prover's log and the stage trace). -/
def EvStUJ (A : OC (QB L) Dig β) (ops : β → List Op) (G : QB L → Dig) : Prop :=
  Link.StpOK (fun c => Wf (c + o)) 0 (Link.opsStps (ops (A.run G))) ∧ (∀ op ∈ ops (A.run G), op.len ≤ L)
    ∧ (∀ t ∈ opItems 0 (ops (A.run G)), ¬ rekeyShaped R t) ∧ s0 ≤ (ops (A.run G)).length
    ∧ ((StUSl U kS domain P0 Pof m hdrLen bgaOf hostOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
        ∧ StgTermAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) F G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
      ∨ (StUDf kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
        ∧ StgDefAtV U kS domain P0 Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Φ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G))))
      ∨ (StULk kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) e Λ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))
        ∧ StgLkAtV U kS domain Pof m hdrLen bgaOf (Block.absOfC (chainEncB kS domain hs L hL)) Λ G
          (A.runLog G).2 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops (A.run G)))))

variable {U R Ks st hinj hst kS hk domain hs hL off o Wf hW hW64 P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F s0 emax}
variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op} {w : W}

/-- **`hround` at the stage union window**: each schedule's round (`WinStS.stCsF_round`), by the union bound. -/
theorem stUPlug_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.Rbr)
    (he : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, sx.e ≤ emax)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hw : IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  refine (union_le _ 3 (fun i b => gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P
    (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b)))).trans (Finset.sum_le_sum (fun i hi => ?_))
  have hi' := Finset.mem_range.mp hi
  exact stCsF_round U R Ks hbij kS off o Wf hW hW64 _ _ emax
    (fun sx h => hR sx (stUSx_mem kS domain hs hL P0 m hdrLen Φ dg e Λ i sx h))
    (fun sx h => he sx (stUSx_mem kS domain hs hL P0 m hdrLen Φ dg e Λ i sx h))
    (fun sl h => stSl_deg P0 m hdrLen hostOf _ F emax hd sl (stUSc_mem kS domain hs hL P0 m hdrLen hostOf F i sl h))
    _ s0 P τ it hin hbd (fun h => hns ⟨i, hi', h⟩)

/-- **The cap at the stage union window**: `3·scEps emax`. -/
theorem stUPlug_e
    (hw : IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ τ it, Wd.e w τ it ≤ ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps emax := by
  intro τ it
  rw [hw.e_eq]
  calc ∑ i ∈ Finset.range 3, csE (fun c => Wf (c + o))
        (stCsSk U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i))
        (WinSc.scEps emax) (toTF R Ks L off o) τ it
      ≤ ∑ _i ∈ Finset.range 3, WinSc.scEps emax := Finset.sum_le_sum (fun i _ => csE_le _ _ _ _ τ it)
    _ = ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps emax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`hstab` at the stage union window** (`WinStS.stCsF_stab` per schedule, from `WinSt.stDL_stab0` and
`WinStS.stSl_stab0` restricted to the schedule). -/
theorem stUPlug_stab (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h)) (hΛ : VwLoc s0 Λ)
    (hF : ∀ k sn, VwLoc s0 (fun v => F v k sn))
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  have h1 := fun i => stCsF_stab U R Ks st hinj hst kS domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64
    (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i)
    (Ap.bind (fun a => OC.ret (f a))) s0
    (fun sx h => hws sx (stUSx_mem kS domain hs hL P0 m hdrLen Φ dg e Λ i sx h))
    (stUSc_win kS domain hs hL P0 m hdrLen hostOf F s0 hwk i)
    (fun G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx h ext => stDL_stab0 kS domain hs hL P0 m hdrLen Φ dg e Λ s0 hΦ
      hΛ _ G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx (stUSx_mem kS domain hs hL P0 m hdrLen Φ dg e Λ i sx h) ext)
    (fun G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl h ext => stSl_stab0 kS domain hs hL P0 m hdrLen hostOf F s0 hF
      _ G1 P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sl (stUSc_mem kS domain hs hL P0 m hdrLen hostOf F i sl h) ext)
    H P P' τ qs hc hin hq hpre hans
  exact ⟨exists_congr (fun i => and_congr_right (fun _ => (h1 i).1)),
    fun it ds => exists_congr (fun i => and_congr_right (fun _ => (h1 i).2 it ds))⟩

/-- **`hcov` at the stage union window** (`WinCs.csW_cov`). -/
theorem stUPlug_cov
    (hw : IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s0 (Wd.heads w a) pre it post h hsw

/-- **`hEv` at the stage union window**: the stage's union event `EvStUJ` at the stage prover `Ap.bind (ret ∘ f)` is a
window event on the run log of `runF` (every schedule is not escaped at the first `s0` heads, `stUF_start`; the
branch's schedule is escaped at the end, `WinStS.stCsF_event` from `stUSl_ever` / `stUDf_ever` / `stULk_ever`). -/
theorem stUPlug_ev (hU : U ^ 2 = algebraMap GF K 7) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (hoff : off kS = o)
    (hP0 : ∀ ch, StgSame P0 (Pof ch)) (hgt : ∀ ch, (Pof ch).geom.slots.length = (Pof ch).geom.terms.length)
    (hgeom : ∀ ch k, k < (Pof ch).geom.slots.length → 1 ≤ (Block.slotShape (Pof ch) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Pof ch) k).2.2 + 1) ≤ L ∧ 55 + 16 * Block.slotTerms (Pof ch) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Pof ch).define k hist dr = .ok df →
      df.hosted = (hostOf k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hws : ∀ sx ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3))
    (hw : IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hev : EvStUJ U R kS domain hs hL o Wf P0 Pof m hdrLen bgaOf hostOf Φ dg e Λ F s0
      (Ap.bind (fun a => OC.ret (f a))) ops G) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  obtain ⟨hok, hfit, hnr, hsl, hbr⟩ := hev
  have hP := WinM.mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hr : (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
    rw [OC.run_bind]
    rfl
  have hwin : ∀ i, ∀ P, ∀ c ∈ stCs U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i)
      (stUSc kS domain hs hL P0 m hdrLen hostOf F i) (Ap.bind (fun a => OC.ret (f a))) P, s0 < c.a :=
    fun i => stCs_win U _ _ _ s0 (fun sx h => hws sx (stUSx_mem kS domain hs hL P0 m hdrLen Φ dg e Λ i sx h))
      (stUSc_win kS domain hs hL P0 m hdrLen hostOf F s0 hwk i)
  obtain ⟨j, hj, hE⟩ : ∃ j < 3, everSt W1 (stCs U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ j)
      (stUSc kS domain hs hL P0 m hdrLen hostOf F j) (Ap.bind (fun a => OC.ret (f a)))
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain kS) (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := by
    rcases hbr with ⟨hS, hTV⟩ | ⟨hD, hDV⟩ | ⟨hK, hLV⟩
    · refine ⟨0, by norm_num, ?_⟩
      unfold stCs sqAt csAt
      rw [hP]
      exact stUSl_ever U kS domain P0 Pof m hdrLen bgaOf hostOf _ F G _ _ hU hs hL hL64 hL81 hP0 hgt hgeom hhost hS
        hTV
    · refine ⟨1, by norm_num, ?_⟩
      unfold stCs sqAt csAt
      rw [hP]
      exact stUDf_ever U kS domain P0 Pof m hdrLen bgaOf _ Φ dg G _ _ hP0 hgt (fun ch k hk => (hgeom ch k hk).1) hD
        hDV
    · refine ⟨2, by norm_num, ?_⟩
      unfold stCs sqAt csAt
      rw [hP]
      exact stULk_ever U kS domain Pof m hdrLen bgaOf _ e Λ G _ _ hK hLV
  have hend := (stCsF_event R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 _ s0
    (hwin j) (Ap.bind (fun a => OC.ret (f a))) ops G _ hok hfit hnr hsl hE).2
  rw [hr] at hend hok hfit hnr hsl
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  refine ⟨fun hx => ?_, ⟨j, hj, hend⟩⟩
  obtain ⟨i, _, h⟩ := hx
  exact stUF_start R Ks hL64 st hinj hst kS hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 _ s0
    (hwin i) (ops (f (Ap.run G))) G _ hok hfit hnr hsl h

end Plug

/-! ## 5. The caps -/

section Cap

/-- **`n` per-position caps are one cap at `n` times the escape count.** -/
theorem stU_scEps_mul (n a : ℕ) : ((n : ℕ) : ℝ≥0∞) * WinSc.scEps a = WinSc.scEps (n * a) := by
  unfold WinSc.scEps
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_assoc]

/-- **The stage union caps at J are below `1`**: IN-C `3·scEps (2^19)` and OUT-C `3·scEps (2^16)` (both at most
`scEps (3·2^19) ≤ scEps (2^26) = WinCapLS.jLkCap < 1`). -/
theorem stUCap_lt_one : ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 19) < 1 ∧ ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 16) < 1 := by
  rw [stU_scEps_mul, stU_scEps_mul]
  exact ⟨lt_of_le_of_lt (WinCapLS.scEps_mono (by norm_num)) WinCapLS.jLkCap_lt_one,
    lt_of_le_of_lt (WinCapLS.scEps_mono (by norm_num)) WinCapLS.jLkCap_lt_one⟩

/-- **The stage union caps at J are positive.** -/
theorem stUCap_pos : (0 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 19)
    ∧ (0 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 16) :=
  ⟨ENNReal.mul_pos (by norm_num) WinCapLS.stCap_pos.1.ne', ENNReal.mul_pos (by norm_num) WinCapLS.stCap_pos.2.ne'⟩

end Cap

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

/-- **The one-window family built from `IsStUWin`'s data** (root `c`). -/
noncomputable def stUWd : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := fun P τ => ∃ i < 3, gSt (RlF R Ks L kS) s0 (fun c => Wf (c + o))
    (stCs U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P τ
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := fun τ it => ∑ i ∈ Finset.range 3, csE (fun c => Wf (c + o))
    (stCsSk U (stUSx kS domain hs hL P0 m hdrLen Φ dg e Λ i) (stUSc kS domain hs hL P0 m hdrLen hostOf F i))
    (WinSc.scEps emax) (toTF R Ks L off o) τ it

/-- **`IsStUWin` is inhabited** at every parameter: `stUWd`'s window at a root whose start is the stage's. -/
theorem stUWd_is (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStUWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax
      (stUWd U R Ks kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg e Λ F s0 emax Ap f ops c) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

end NonVac

section NonVacFix

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (rAll)

/-- **The union bound at three copies of `WinCs`'s one-round schedule**, at the doomed chain `tau0` and the next
squeeze: at most the sum of the three charges (`WinCs.c1Round` for each). -/
theorem stU_round3 :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 3, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 3, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  (union_le _ 3 _).trans (Finset.sum_le_sum (fun _ _ => c1Round))

/-- **The union's escape set has a member**: digest `0`, through the first copy. -/
theorem stU_mem3 :
    (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64) ∈
      {b | ∃ i < 3, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b} :=
  ⟨0, by decide, c1_set_mem⟩

/-- **The evaluated union bound is below `1`**: `3·(1/64)`. -/
theorem stU_lt_one3 : ∑ _i ∈ Finset.range 3, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : ((3 : ℕ) : ℝ≥0∞) * csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
      ≤ ((3 : ℕ) : ℝ≥0∞) * wcE1 := by
    gcongr
    exact csE_le w1 [c1.sk] wcE1 _ tau0 (sq1 1)
  refine lt_of_le_of_lt hle ?_
  rw [wcE1, ← mul_div_assoc]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [Nat.cast_one, mul_one, one_mul]
  exact_mod_cast (by decide : (3 : ℕ) < 64)

/-- The fixture's start query: the empty domain's start under the key `none`. -/
def fxStU : Unit → QB 128 := fun _ => (none, ⟨startMsg [], by decide⟩)

theorem fxLU : (startMsg []).length ≤ 128 := by decide

/-- The component's non-vacuity (gate convention): the start chain `tau0` is not escaped (premise; the failure
fixture's side), the union of three copies of the one-round schedule has a member in its escape set (digest `0`), the
union bound holds there and evaluates below `1`; `IsStUWin` is inhabited at the empty domain, key `none`, for EVERY
stage parameter `P0`, define polynomials `Φ` and slot polynomials `F`; and both stage union caps at J are strictly
between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] tau0
  honestAccepts b := b ∈ {b | ∃ i < 3, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 3, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 3, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ ∑ _i ∈ Finset.range 3, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1
    ∧ (∀ (P0 : Block.BlockParams)
      (Φ : StgVw 128 → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF)
      (F : StgVw 128 → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → GF) → GF),
      IsStUWin (K := GF) 0 rAll (· = none) fxStU none rfl [] rfl fxLU (fun _ => 0) 0 (fun _ => 1) P0 0 0 (fun _ => [])
        Φ (fun _ => 0) 0 (fun _ _ => True) F 1 5
        (stUWd (K := GF) 0 rAll (· = none) none rfl [] rfl fxLU (fun _ => 0) 0 (fun _ => 1) P0 0 0 (fun _ => []) Φ
          (fun _ => 0) 0 (fun _ _ => True) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) ())
        (OC.ret ()) (fun _ => ()) (fun _ => []) ())
    ∧ ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 19) < 1 ∧ ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 16) < 1
    ∧ (0 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 19) ∧ (0 : ℝ≥0∞) < ((3 : ℕ) : ℝ≥0∞) * WinSc.scEps (2 ^ 16)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, c1_tau0_not, stU_mem3, stU_round3, stU_lt_one3,
    fun P0 Φ F => stUWd_is (K := GF) 0 rAll (· = none) fxStU none rfl [] rfl fxLU (fun _ => 0) 0 (fun _ => 1) P0 0 0
      (fun _ => []) Φ (fun _ => 0) 0 (fun _ _ => True) F 1 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl,
    stUCap_lt_one.1, stUCap_lt_one.2, stUCap_pos.1, stUCap_pos.2⟩

end NonVacFix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU
