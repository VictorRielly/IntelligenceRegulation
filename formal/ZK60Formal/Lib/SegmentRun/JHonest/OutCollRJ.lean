/-
Order b4 of the J8 lane record (FINDING 12 ruling (a)): **the OUT-C collision family at any leaf rule.**

Twins of `CollFireJ`'s OUT-C half (FINDING 9 ruling (a)) at the corrected plan's canonical state
(`TraceStateRJ.traceStateAtRC lr`), its algorithms (`cfgAlgsRC lr`) and OUT-C record (`outInstanceVR lr`):
* `outHeadR`, `outCollAtR`: an OUT-C pair event's squeeze point and context, read from the rule-`lr` slot loop;
* **`outSiteCR`**: the OUT-C site family at rule `lr`, `OutSitesRJ.outCSiteExtractorR` with kind-1 index `24002 + q`
  (`q < 130`) replaced by the collision site of `CollSiteJ.specOut[q]` (the same replacement as v1's
  `CollFireJ.siteExtractorC` at `.outC`); `outSiteCR_bound_le`: each site within v1's `kPer`, so the site counts,
  per-site bounds and the completeness constant (`≤ 2^-40`) are v1's;
* `outOld_not_firesR`, **`outFiresCR`**: the replaced indices' old extractors never fire (`outOpenZeroTrR` is `none`
  past `24001`), so every `outCSiteExtractorR` firing is an `outSiteCR` firing;
* `outc_mainR` (slot mains through the FINDING 13 transport `OutSwapRJ.outQR_slotShape`), `outColl_firesR`,
  **`outColl_coverR`**: two equal designated keys at the final cursor fire a collision site.
The leaf-free collision bookkeeping (`CollSiteJ`, `CollLoopJ.loop_slot_at`, `GroupCollJ.collExtractor`) is used as it
is.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance and start the first replaced index is a
collision site of bound `kPer 1`; failure control: index `24001` is not replaced (it stays the twin extractor).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutSitesRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CollFireJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutCollRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.HonestClassify
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.CollLoopJ
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (collSlot collSlot_some KeyColl specOut_of_coll outc_main)
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor extractorFires_coll)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

/-! ## 1. The sites -/

/-- The OUT-C slot head at the state `st`, at rule `lr`. -/
noncomputable def outHeadR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : EndpointSlotHead :=
  jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript

/-- **An OUT-C pair event's squeeze point and context at rule `lr`.** -/
noncomputable def outCollAtR (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAtRC lr P s t0 .outC
    let vo := outInstanceVR lr P
    let head := outHeadR lr P s st
    let bga := OutcV.bga head.draws
    let cur ← proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 c.jb 0 (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)
    match OwnedSchedule.advance P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 c.jb cur with
    | .error _ => none
    | .ok (sp, _) =>
      (scChalTrAt P.H sp.rounds
        (slotT4 P.H (StageV.atLog vo.bp vo.bp.endpointLogN) c.jb cur.tr sp.scalar) c.kb).map
        fun tr => (tr, c.val cur.recs)

/-- **The OUT-C site family at rule `lr`**, with the 130 collision sites. -/
noncomputable def outSiteCR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) : SiteExtractor :=
  match collSlot .outC kind idx.val with
  | some (_, q) => collExtractor (outCollAtR lr P t0 (specOut.getD q none))
  | none => outCSiteExtractorR lr P t0 kind idx

/-- Same per-kind bounds as v1's family. -/
theorem outSiteCR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) :
    (outSiteCR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold outSiteCR
  cases h : collSlot .outC kind idx.val with
  | none => exact outCSiteExtractorR_bound_le lr P t0 kind idx
  | some bq =>
    obtain ⟨b, q⟩ := bq
    obtain ⟨rfl, -⟩ := collSlot_some h
    exact le_refl _

theorem outOld_not_firesR (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 1))
    (hv : 24002 ≤ idx.val) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (outCSiteExtractorR lr P t0 1 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change outOpenZeroTrR lr P s t0 idx.val = some tr at htr
  unfold outOpenZeroTrR at htr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at htr
  cases htr

/-- **Old firings are new firings.** -/
theorem firesCR_of_firesO (P : NativeWiring.ShieldInstance) (t0 : Tr) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts .outC kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (outCSiteExtractorR lr P t0 kind idx) s) :
    extractorFires P (outSiteCR lr P t0 kind idx) s := by
  unfold outSiteCR
  cases hc : collSlot .outC kind idx.val with
  | none => exact h
  | some bq =>
    obtain ⟨rfl, ⟨hc', -⟩ | ⟨-, hv⟩⟩ := collSlot_some hc
    · cases hc'
    · exact absurd h (outOld_not_firesR lr P t0 idx hv s)

theorem outFiresCR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s) :
    ∃ kind idx, extractorFires P (outSiteCR lr P t0 kind idx) s := by
  obtain ⟨kind, idx, hf⟩ := h
  exact ⟨kind, idx, firesCR_of_firesO lr P t0 kind idx s hf⟩

theorem outSiteCR_out (P : NativeWiring.ShieldInstance) (t0 : Tr) (q : ℕ) (hq : q < 130) :
    outSiteCR lr P t0 1 ⟨24002 + q, by simp [cursorSiteCounts]; omega⟩ =
      collExtractor (outCollAtR lr P t0 (specOut.getD q none)) := by
  have h : collSlot .outC 1 (24002 + q) = some (false, q) := by
    unfold collSlot
    rw [if_pos (show (1 : Fin 7).val = 1 from rfl)]
    dsimp only
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  unfold outSiteCR
  rw [h]

/-! ## 2. Firing -/

theorem outc_mainR (P : NativeWiring.ShieldInstance) (e j : ℕ) (hj : j < 8) :
    (slotShape (StageV.atLog (outInstanceVR lr P).bp e) j).1 = outMain.getD j 0 := by
  rw [OutSwapRJ.outQR_slotShape]
  exact outc_main P e j hj

/-- **An OUT-C pair event at the final cursor fires its site** (rule `lr`). -/
theorem outColl_firesR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lr P).outSlot s) s.prepared .outC (OutcV.bga (outHeadR lr P s st).draws).1
      (OutcV.bga (outHeadR lr P s st).draws).2.1 (OutcV.bga (outHeadR lr P s st).draws).2.2 8 0
      (OwnedSchedule.slotStart (outHeadR lr P s st) st.owner.pairs st.joint.census) = some cur1)
    (c : CollSpec) (hjb : c.jb < 8) (hkb : c.kb < outMain.getD c.jb 0) (hb : c.below = true)
    (hev : c.Event cur1.recs) :
    extractorFires P (collExtractor (outCollAtR lr P t0 (some c))) s := by
  obtain ⟨cj, sp, nx, r, h1, hadv, -, hr, hpre, hrho⟩ := loop_slot_at P.H _ _ jOutcSel _ s.prepared .outC
    _ _ _ 8 _ cur1 rfl hcur1 c.jb hjb
  obtain ⟨tr', htr', hget⟩ := hrho c.kb (by rw [outc_mainR lr P _ _ hjb]; exact hkb)
  have hpair : outCollAtR lr P t0 (some c) s = some (tr', c.val cj.recs) := by
    simp only [outCollAtR, htrace, Option.bind_eq_bind, Option.bind_some, h1, hadv, htr', Option.map_some]
  refine extractorFires_coll P _ s tr' _ hpair ?_
  rw [← hget, ← rhoAt_of_get _ _ r hr]
  have hev' : (rhoAt cur1.recs c.jb).getD c.kb Fp2.zero = c.val cur1.recs := hev
  rw [hev']
  exact val_congr c hb _ _ hpre

/-- **OUT-C at rule `lr`: two equal designated keys at the final cursor fire a collision site.** -/
theorem outColl_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lr P).outSlot s) s.prepared .outC (OutcV.bga (outHeadR lr P s st).draws).1
      (OutcV.bga (outHeadR lr P s st).draws).2.1 (OutcV.bga (outHeadR lr P s st).draws).2.2 8 0
      (OwnedSchedule.slotStart (outHeadR lr P s st) st.owner.pairs st.joint.census) = some cur1)
    (h : KeyColl repsOutA cur1.recs ∨ KeyColl repsOutH cur1.recs) :
    ∃ kind idx, extractorFires P (outSiteCR lr P t0 kind idx) s := by
  obtain ⟨q, c, hq, hev⟩ := specOut_of_coll cur1.recs h
  have hq130 : q < 130 := by rw [← specOut_length]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨hjb, hkb⟩ := specOut_mem q c hq
  refine ⟨1, ⟨24002 + q, by simp [cursorSiteCounts]; omega⟩, ?_⟩
  rw [outSiteCR_out lr P t0 q hq130, List.getD_eq_getElem?_getD, hq, Option.getD_some]
  exact outColl_firesR lr P t0 s st htrace cur1 hcur1 c hjb hkb (specOut_below q c hq) hev

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the first replaced index `24002`; at every rule, instance and start its site is a collision
site of the kind-1 charge. Failure control: index `24001` is not replaced. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises x := x = 24002
  honestAccepts x :=
    (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (hx : x < cursorSiteCounts .outC 1),
      (outSiteCR lr P t0 1 ⟨x, hx⟩).boundK = kPer gP (2 ^ 17) (2 ^ 20) 1) ∧
    collSlot .outC 1 x = some (false, 0) ∧ collSlot .outC 1 (x - 1) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(24002 : ℕ), rfl, fun lr P t0 hx => ?_, by decide, by decide⟩
  have h := outSiteCR_out lr P t0 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h]
  rfl

end ZK60.Lib.SegmentRun.JHonest.OutCollRJ
