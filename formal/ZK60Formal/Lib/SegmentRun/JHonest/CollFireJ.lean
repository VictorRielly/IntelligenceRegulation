/-
FINDING 9 of the J8 lane record (ruling (a)): the 139 collision sites in the 28-cursor family, and their firing.

* `inCollAt P t0 c` / `outCollAt P t0 c`: the pair event `c`'s squeeze point and context, read from the sample: at the
  stage's reachable state, the cursor before slot `c.jb`, that slot's step, the transcript before round `c.kb`'s
  squeeze (`scChalTrAt` over the step's own round words); the context is the source value `c.val` of the cursor's
  records (earlier slots only, `c.below`). Site: `GroupCollJ.collExtractor` (one bad value, `boundK = 1`).
* **`siteExtractorC`**: `BlkAlphaSiteJ.siteExtractorA` with IN-C kind-1 index `32772 + q` (`q < 9`) replaced by the
  site of `CollSiteJ.specIn[q]` and OUT-C kind-1 index `24002 + q` (`q < 130`) by the site of `specOut[q]`
  (`collSlot`: an offset, so injective; no index reused). Same counts and per-kind bounds
  (`siteExtractorC_bound_le`): every replaced index already carries its kind-1 charge `kPer 1 = 1` value, so the
  28-cursor budget and the total `≤ εcTarget = 2^-40` are unchanged.
* `inOld_not_fires`, `outOld_not_fires`, **`firesC_of_firesA`**: the replaced indices' old extractors never fire
  (`incOpenZeroTr` is `none` past `32771`, `outOpenZeroTr` past `24001`), so every old firing is a new firing.
* **`inColl_fires`**, **`outColl_fires`**: at a loop that reached `cur1` from the stage's start, the event at
  `cur1.recs` fires the pair's site.
* **`inColl_cover`**, **`outColl_cover`**: two equal designated keys (`CollSiteJ.repKey` over `repsInA` / `repsInH`, `repsOutA` /
  `repsOutH`) at `cur1.recs` fire a site of `siteExtractorC`.

Non-vacuity: the replaced index ranges fit the kind-1 counts and the collision site's bound is the kind-1 charge;
failure control: an index below `32772` is not replaced.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CollSiteJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.CollFireJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield (shdVo shdP_outc_slotShape)
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open ZK60.Lib.SegmentRun.JHonest.CollLoopJ
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor extractorFires_coll)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (siteExtractorA siteExtractorA_bound_le)
open private incOpenZeroTr from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open private outOpenZeroTr from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

/-! ## 1. Slot mains -/

theorem inc_main (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e j : ℕ) (hj : j < 4) :
    (slotShape (StageV.atLog ((inInstanceV P).bp cx) e) j).1 = inMain.getD j 0 := by
  obtain ⟨-, -, -, hsl⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  change ((incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.getD j (0, 0, 0)).1 = _
  rw [hsl]
  interval_cases j <;> rfl

theorem outc_main (P : NativeWiring.ShieldInstance) (e j : ℕ) (hj : j < 8) :
    (slotShape (StageV.atLog (outInstanceV P).bp e) j).1 = outMain.getD j 0 := by
  have h := shdP_outc_slotShape P.stageTag P.statement P.weightsDigest P.outRow P.verdict j
  change (slotShape (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp j).1 = _
  rw [h]
  interval_cases j <;> rfl

/-! ## 2. The sites -/

/-- The IN-C slot head at the state `st` (after the root binding). -/
noncomputable def inHead (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : EndpointSlotHead :=
  jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
    (jBindRootC P.H P.statementDigest st.binding st.owner.sourceSeal.root st.transcript)

/-- The OUT-C slot head at the state `st`. -/
noncomputable def outHead (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : EndpointSlotHead :=
  jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript

/-- **An IN-C pair event's squeeze point and context.** -/
noncomputable def inCollAt (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAt P s t0 .inC
    let vi := inInstanceV P
    let head := inHead P s st
    let bp := vi.bp (incCtx vi.pub head.draws)
    let cur ← proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c.jb 0 (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)
    match OwnedSchedule.advance P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c.jb cur with
    | .error _ => none
    | .ok (sp, _) =>
      (scChalTrAt P.H sp.rounds
        (slotT4 P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN c.jb)) c.jb cur.tr sp.scalar) c.kb).map
        fun tr => (tr, c.val cur.recs)

/-- **An OUT-C pair event's squeeze point and context.** -/
noncomputable def outCollAt (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAt P s t0 .outC
    let vo := outInstanceV P
    let head := outHead P s st
    let bga := OutcV.bga head.draws
    let cur ← proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 c.jb 0 (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)
    match OwnedSchedule.advance P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 c.jb cur with
    | .error _ => none
    | .ok (sp, _) =>
      (scChalTrAt P.H sp.rounds
        (slotT4 P.H (StageV.atLog vo.bp vo.bp.endpointLogN) c.jb cur.tr sp.scalar) c.kb).map
        fun tr => (tr, c.val cur.recs)

/-- **The replaced indices**: IN-C kind 1 `32772 + q` (`q < 9`), OUT-C kind 1 `24002 + q` (`q < 130`). -/
def collSlot (c : Cursor) (kind : Fin 7) (v : ℕ) : Option (Bool × ℕ) :=
  if kind.val = 1 then
    match c with
    | .inC => if 32772 ≤ v ∧ v < 32781 then some (true, v - 32772) else none
    | .outC => if 24002 ≤ v ∧ v < 24132 then some (false, v - 24002) else none
    | _ => none
  else none

theorem collSlot_some {c : Cursor} {kind : Fin 7} {v : ℕ} {b : Bool} {q : ℕ} (h : collSlot c kind v = some (b, q)) :
    kind = 1 ∧ ((c = .inC ∧ 32772 ≤ v) ∨ (c = .outC ∧ 24002 ≤ v)) := by
  unfold collSlot at h
  by_cases hk : kind.val = 1
  · rw [if_pos hk] at h
    refine ⟨Fin.ext hk, ?_⟩
    cases c with
    | inC =>
      by_cases h1 : 32772 ≤ v
      · exact Or.inl ⟨rfl, h1⟩
      · simp [h1] at h
    | outC =>
      by_cases h1 : 24002 ≤ v
      · exact Or.inr ⟨rfl, h1⟩
      · simp [h1] at h
    | _ => simp at h
  · rw [if_neg hk] at h
    cases h

/-- **The 28-cursor site family with the block `α` sites and the 139 collision sites.** -/
noncomputable def siteExtractorC (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) : SiteExtractor :=
  match collSlot c kind idx.val with
  | some (true, q) => collExtractor (inCollAt P t0 (specIn.getD q none))
  | some (false, q) => collExtractor (outCollAt P t0 (specOut.getD q none))
  | none => siteExtractorA P t0 c kind idx

/-- Same per-kind bounds as the old family. -/
theorem siteExtractorC_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    (siteExtractorC P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold siteExtractorC
  cases h : collSlot c kind idx.val with
  | none => exact siteExtractorA_bound_le P t0 c kind idx
  | some bq =>
    obtain ⟨b, q⟩ := bq
    obtain ⟨rfl, -⟩ := collSlot_some h
    cases b <;> exact le_refl _

theorem inOld_not_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 1))
    (hv : 32772 ≤ idx.val) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (siteExtractorA P t0 .inC 1 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change incOpenZeroTr P s t0 idx.val = some tr at htr
  unfold incOpenZeroTr at htr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)] at htr
  cases htr

theorem outOld_not_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 1))
    (hv : 24002 ≤ idx.val) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (siteExtractorA P t0 .outC 1 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change outOpenZeroTr P s t0 idx.val = some tr at htr
  unfold outOpenZeroTr at htr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at htr
  cases htr

/-- **Old firings are new firings.** -/
theorem firesC_of_firesA (P : NativeWiring.ShieldInstance) (t0 : Tr) (c : Cursor) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (siteExtractorA P t0 c kind idx) s) :
    extractorFires P (siteExtractorC P t0 c kind idx) s := by
  unfold siteExtractorC
  cases hc : collSlot c kind idx.val with
  | none => exact h
  | some bq =>
    obtain ⟨rfl, ⟨rfl, hv⟩ | ⟨rfl, hv⟩⟩ := collSlot_some hc
    · exact absurd h (inOld_not_fires P t0 idx hv s)
    · exact absurd h (outOld_not_fires P t0 idx hv s)

theorem siteExtractorC_in (P : NativeWiring.ShieldInstance) (t0 : Tr) (q : ℕ) (hq : q < 9) :
    siteExtractorC P t0 .inC 1 ⟨32772 + q, by simp [cursorSiteCounts]; omega⟩ =
      collExtractor (inCollAt P t0 (specIn.getD q none)) := by
  have h : collSlot .inC 1 (32772 + q) = some (true, q) := by
    unfold collSlot
    rw [if_pos (show (1 : Fin 7).val = 1 from rfl)]
    dsimp only
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  unfold siteExtractorC
  rw [h]

theorem siteExtractorC_out (P : NativeWiring.ShieldInstance) (t0 : Tr) (q : ℕ) (hq : q < 130) :
    siteExtractorC P t0 .outC 1 ⟨24002 + q, by simp [cursorSiteCounts]; omega⟩ =
      collExtractor (outCollAt P t0 (specOut.getD q none)) := by
  have h : collSlot .outC 1 (24002 + q) = some (false, q) := by
    unfold collSlot
    rw [if_pos (show (1 : Fin 7).val = 1 from rfl)]
    dsimp only
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  unfold siteExtractorC
  rw [h]

/-! ## 3. Firing -/

/-- **An IN-C pair event at the final cursor fires its site.** -/
theorem inColl_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .inC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub (inHead P s st).draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot s (inHead P s st).draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0
      (OwnedSchedule.slotStart (inHead P s st) st.owner.pairs st.joint.census) = some cur1)
    (c : CollSpec) (hjb : c.jb < 4) (hkb : c.kb < inMain.getD c.jb 0) (hb : c.below = true)
    (hev : c.Event cur1.recs) :
    extractorFires P (collExtractor (inCollAt P t0 (some c))) s := by
  obtain ⟨cj, sp, nx, r, h1, hadv, -, hr, hpre, hrho⟩ := loop_slot_at P.H _ _ jIncSel _ s.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero 4 _ cur1 rfl hcur1 c.jb hjb
  obtain ⟨tr', htr', hget⟩ := hrho c.kb (by rw [inc_main P _ _ _ hjb]; exact hkb)
  have hpair : inCollAt P t0 (some c) s = some (tr', c.val cj.recs) := by
    simp only [inCollAt, htrace, Option.bind_eq_bind, Option.bind_some, h1, hadv, htr', Option.map_some]
  refine extractorFires_coll P _ s tr' _ hpair ?_
  rw [← hget, ← rhoAt_of_get _ _ r hr]
  have hev' : (rhoAt cur1.recs c.jb).getD c.kb Fp2.zero = c.val cur1.recs := hev
  rw [hev']
  exact val_congr c hb _ _ hpre

/-- **An OUT-C pair event at the final cursor fires its site.** -/
theorem outColl_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .outC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC (OutcV.bga (outHead P s st).draws).1
      (OutcV.bga (outHead P s st).draws).2.1 (OutcV.bga (outHead P s st).draws).2.2 8 0
      (OwnedSchedule.slotStart (outHead P s st) st.owner.pairs st.joint.census) = some cur1)
    (c : CollSpec) (hjb : c.jb < 8) (hkb : c.kb < outMain.getD c.jb 0) (hb : c.below = true)
    (hev : c.Event cur1.recs) :
    extractorFires P (collExtractor (outCollAt P t0 (some c))) s := by
  obtain ⟨cj, sp, nx, r, h1, hadv, -, hr, hpre, hrho⟩ := loop_slot_at P.H _ _ jOutcSel _ s.prepared .outC
    _ _ _ 8 _ cur1 rfl hcur1 c.jb hjb
  obtain ⟨tr', htr', hget⟩ := hrho c.kb (by rw [outc_main P _ _ hjb]; exact hkb)
  have hpair : outCollAt P t0 (some c) s = some (tr', c.val cj.recs) := by
    simp only [outCollAt, htrace, Option.bind_eq_bind, Option.bind_some, h1, hadv, htr', Option.map_some]
  refine extractorFires_coll P _ s tr' _ hpair ?_
  rw [← hget, ← rhoAt_of_get _ _ r hr]
  have hev' : (rhoAt cur1.recs c.jb).getD c.kb Fp2.zero = c.val cur1.recs := hev
  rw [hev']
  exact val_congr c hb _ _ hpre

/-! ## 4. Equal designated keys fire a site -/

/-- Two different designated keys of `reps` are equal at `l`. -/
def KeyColl (reps : List RepK) (l : List SlotRec) : Prop :=
  ∃ a b, a < reps.length ∧ b < reps.length ∧ a ≠ b ∧ repKey l (reps.getD a .empty) = repKey l (reps.getD b .empty)

theorem specIn_of_coll (l : List SlotRec) (h : KeyColl repsInA l ∨ KeyColl repsInH l) :
    ∃ (q : ℕ) (c : CollSpec), specIn[q]? = some (some c) ∧ c.Event l := by
  rcases h with ⟨a, b, ha, hb, hne, h⟩ | ⟨a, b, ha, hb, hne, h⟩
  · obtain ⟨q, c, hq, hev⟩ := specList_coll repsInA repsInA_ok l a b ha hb hne h
    refine ⟨q, c, ?_, hev⟩
    unfold specIn
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1]
    exact hq
  · obtain ⟨q, c, hq, hev⟩ := specList_coll repsInH repsInH_ok l a b ha hb hne h
    refine ⟨3 + q, c, ?_, hev⟩
    unfold specIn
    have hl : (specList repsInA).length = 3 := by decide
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    exact hq

theorem specOut_of_coll (l : List SlotRec) (h : KeyColl repsOutA l ∨ KeyColl repsOutH l) :
    ∃ (q : ℕ) (c : CollSpec), specOut[q]? = some (some c) ∧ c.Event l := by
  rcases h with ⟨a, b, ha, hb, hne, h⟩ | ⟨a, b, ha, hb, hne, h⟩
  · obtain ⟨q, c, hq, hev⟩ := specList_coll repsOutA repsOutA_ok l a b ha hb hne h
    refine ⟨q, c, ?_, hev⟩
    unfold specOut
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1]
    exact hq
  · obtain ⟨q, c, hq, hev⟩ := specList_coll repsOutH repsOutH_ok l a b ha hb hne h
    refine ⟨120 + q, c, ?_, hev⟩
    unfold specOut
    have hl : (specList repsOutA).length = 120 := by decide +kernel
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    exact hq

/-- **IN-C: two equal designated keys at the final cursor fire a collision site.** -/
theorem inColl_cover (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .inC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub (inHead P s st).draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot s (inHead P s st).draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0
      (OwnedSchedule.slotStart (inHead P s st) st.owner.pairs st.joint.census) = some cur1)
    (h : KeyColl repsInA cur1.recs ∨ KeyColl repsInH cur1.recs) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .inC kind idx) s := by
  obtain ⟨q, c, hq, hev⟩ := specIn_of_coll cur1.recs h
  have hq9 : q < 9 := by rw [← specIn_length]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨hjb, hkb⟩ := specIn_mem q c hq
  refine ⟨1, ⟨32772 + q, by simp [cursorSiteCounts]; omega⟩, ?_⟩
  rw [siteExtractorC_in P t0 q hq9, List.getD_eq_getElem?_getD, hq, Option.getD_some]
  exact inColl_fires P t0 s st htrace cur1 hcur1 c hjb hkb (specIn_below q c hq) hev

/-- **OUT-C: two equal designated keys at the final cursor fire a collision site.** -/
theorem outColl_cover (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .outC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC (OutcV.bga (outHead P s st).draws).1
      (OutcV.bga (outHead P s st).draws).2.1 (OutcV.bga (outHead P s st).draws).2.2 8 0
      (OwnedSchedule.slotStart (outHead P s st) st.owner.pairs st.joint.census) = some cur1)
    (h : KeyColl repsOutA cur1.recs ∨ KeyColl repsOutH cur1.recs) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .outC kind idx) s := by
  obtain ⟨q, c, hq, hev⟩ := specOut_of_coll cur1.recs h
  have hq130 : q < 130 := by rw [← specOut_length]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨hjb, hkb⟩ := specOut_mem q c hq
  refine ⟨1, ⟨24002 + q, by simp [cursorSiteCounts]; omega⟩, ?_⟩
  rw [siteExtractorC_out P t0 q hq130, List.getD_eq_getElem?_getD, hq, Option.getD_some]
  exact outColl_fires P t0 s st htrace cur1 hcur1 c hjb hkb (specOut_below q c hq) hev

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the index offsets `(32772, 24002)`; the replaced ranges fit the kind-1 counts and hold
the 9 / 130 pair events; a collision site costs the kind-1 charge. Failure control: the index just below the IN-C
range is not replaced. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (32772, 24002)
  honestAccepts x :=
    x.1 + specIn.length ≤ cursorSiteCounts .inC 1 ∧ x.2 + specOut.length ≤ cursorSiteCounts .outC 1 ∧
    collSlot .inC 1 x.1 = some (true, 0) ∧ collSlot .outC 1 (x.2 + 129) = some (false, 129) ∧
    collSlot .inC 1 (x.1 - 1) = none ∧
    (collExtractor (fun _ => none)).boundK = kPer gP (2 ^ 17) (2 ^ 20) 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [specIn_length]; decide
  · rw [specOut_length]; decide
  · decide
  · decide
  · decide

end ZK60.Lib.SegmentRun.JHonest.CollFireJ
