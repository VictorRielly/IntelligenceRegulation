/-
Order b2 of the J8 lane record (FINDING 12 ruling (a)): **the IN-C collision family at any leaf rule.**

Twins of `CollFireJ`'s IN-C half (FINDING 9 ruling (a)) at the corrected plan's canonical state
(`TraceStateRJ.traceStateAtRC lr`), its algorithms (`cfgAlgsRC lr`) and IN-C record (`inInstanceVR lr`):
* `inCollAtR`: an IN-C pair event's squeeze point and context, read from the rule-`lr` slot loop;
* **`inSiteCR`**: the IN-C site family at rule `lr`, `InSitesRJ.inCSiteExtractorR` with kind-1 index `32772 + q`
  (`q < 9`) replaced by the collision site of `CollSiteJ.specIn[q]` (the same replacement as v1's
  `CollFireJ.siteExtractorC` at `.inC`); `inSiteCR_bound_le`: each site within v1's `kPer`, so the site counts,
  per-site bounds and the completeness constant (`≤ 2^-40`) are v1's;
* `inOld_not_firesR`, **`inFiresCR`**: the replaced indices' old extractors never fire (`incOpenZeroTrR` is `none`
  past `32771`), so every `inCSiteExtractorR` firing is an `inSiteCR` firing;
* `inc_mainR` (slot mains through the FINDING 13 transport `InSwapRJ.inQR_slotShape`), `inColl_firesR`,
  **`inColl_coverR`**: two equal designated keys at the final cursor fire a collision site.
The leaf-free collision bookkeeping (`CollSiteJ`, `CollLoopJ.loop_slot_at`, `GroupCollJ.collExtractor`) is used as it
is.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance and start the first replaced index is a
collision site of bound `kPer 1`; failure control: index `32771` is not replaced (it stays the twin extractor).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InSitesRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InSwapRJ
import ZK60Formal.Lib.SegmentRun.JHonest.CollFireJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCollRJ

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
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (collSlot collSlot_some KeyColl specIn_of_coll inc_main)
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor extractorFires_coll)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.InSitesRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

variable (lr : LeafRule)

/-! ## 1. The sites -/

/-- The IN-C slot head at the state `st`, at rule `lr`. -/
noncomputable def inHeadR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : EndpointSlotHead :=
  jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript

/-- **An IN-C pair event's squeeze point and context at rule `lr`.** -/
noncomputable def inCollAtR (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAtRC lr P s t0 .inC
    let vi := inInstanceVR lr P
    let head := inHeadR lr P s st
    let bp := vi.bp (incCtx vi.pub head.draws)
    let cur ← proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c.jb 0 (inSlotStartR lr P s st)
    match OwnedSchedule.advance P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c.jb cur with
    | .error _ => none
    | .ok (sp, _) =>
      (scChalTrAt P.H sp.rounds
        (slotT4 P.H (StageV.atLog bp (incElog vi.pub vi.geo.bLogN c.jb)) c.jb cur.tr sp.scalar) c.kb).map
        fun tr => (tr, c.val cur.recs)

/-- **The IN-C site family at rule `lr`**, with the nine collision sites. -/
noncomputable def inSiteCR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) : SiteExtractor :=
  match collSlot .inC kind idx.val with
  | some (_, q) => collExtractor (inCollAtR lr P t0 (specIn.getD q none))
  | none => inCSiteExtractorR lr P t0 kind idx

/-- Same per-kind bounds as v1's family. -/
theorem inSiteCR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) :
    (inSiteCR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold inSiteCR
  cases h : collSlot .inC kind idx.val with
  | none => exact inCSiteExtractorR_bound_le lr P t0 kind idx
  | some bq =>
    obtain ⟨b, q⟩ := bq
    obtain ⟨rfl, -⟩ := collSlot_some h
    exact le_refl _

theorem inOld_not_firesR (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 1))
    (hv : 32772 ≤ idx.val) (s : NativeWiring.NativeSample) :
    ¬ extractorFires P (inCSiteExtractorR lr P t0 1 idx) s := by
  rintro ⟨tr, x, htr, -, -⟩
  change incOpenZeroTrR lr P s t0 idx.val = some tr at htr
  unfold incOpenZeroTrR at htr
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)] at htr
  cases htr

/-- **Old firings are new firings.** -/
theorem firesCR_of_fires (P : NativeWiring.ShieldInstance) (t0 : Tr) (kind : Fin 7)
    (idx : Fin (cursorSiteCounts .inC kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (inCSiteExtractorR lr P t0 kind idx) s) :
    extractorFires P (inSiteCR lr P t0 kind idx) s := by
  unfold inSiteCR
  cases hc : collSlot .inC kind idx.val with
  | none => exact h
  | some bq =>
    obtain ⟨rfl, ⟨-, hv⟩ | ⟨hc', -⟩⟩ := collSlot_some hc
    · exact absurd h (inOld_not_firesR lr P t0 idx hv s)
    · cases hc'

theorem inFiresCR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s) :
    ∃ kind idx, extractorFires P (inSiteCR lr P t0 kind idx) s := by
  obtain ⟨kind, idx, hf⟩ := h
  exact ⟨kind, idx, firesCR_of_fires lr P t0 kind idx s hf⟩

theorem inSiteCR_in (P : NativeWiring.ShieldInstance) (t0 : Tr) (q : ℕ) (hq : q < 9) :
    inSiteCR lr P t0 1 ⟨32772 + q, by simp [cursorSiteCounts]; omega⟩ =
      collExtractor (inCollAtR lr P t0 (specIn.getD q none)) := by
  have h : collSlot .inC 1 (32772 + q) = some (true, q) := by
    unfold collSlot
    rw [if_pos (show (1 : Fin 7).val = 1 from rfl)]
    dsimp only
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  unfold inSiteCR
  rw [h]

/-! ## 2. Firing -/

theorem inc_mainR (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e j : ℕ) (hj : j < 4) :
    (slotShape (StageV.atLog ((inInstanceVR lr P).bp cx) e) j).1 = inMain.getD j 0 := by
  rw [InSwapRJ.inQR_slotShape]
  exact inc_main P cx e j hj

/-- **An IN-C pair event at the final cursor fires its site** (rule `lr`). -/
theorem inColl_firesR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub (inHeadR lr P s st).draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
      ((cfgAlgsRC lr P).inSlot s (inHeadR lr P s st).draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStartR lr P s st) = some cur1)
    (c : CollSpec) (hjb : c.jb < 4) (hkb : c.kb < inMain.getD c.jb 0) (hb : c.below = true)
    (hev : c.Event cur1.recs) :
    extractorFires P (collExtractor (inCollAtR lr P t0 (some c))) s := by
  obtain ⟨cj, sp, nx, r, h1, hadv, -, hr, hpre, hrho⟩ := loop_slot_at P.H _ _ jIncSel _ s.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero 4 _ cur1 rfl hcur1 c.jb hjb
  obtain ⟨tr', htr', hget⟩ := hrho c.kb (by rw [inc_mainR lr P _ _ _ hjb]; exact hkb)
  have hpair : inCollAtR lr P t0 (some c) s = some (tr', c.val cj.recs) := by
    simp only [inCollAtR, htrace, Option.bind_eq_bind, Option.bind_some, h1, hadv, htr', Option.map_some]
  refine extractorFires_coll P _ s tr' _ hpair ?_
  rw [← hget, ← rhoAt_of_get _ _ r hr]
  have hev' : (rhoAt cur1.recs c.jb).getD c.kb Fp2.zero = c.val cur1.recs := hev
  rw [hev']
  exact val_congr c hb _ _ hpre

/-- **IN-C at rule `lr`: two equal designated keys at the final cursor fire a collision site.** -/
theorem inColl_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (cur1 : SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub (inHeadR lr P s st).draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
      ((cfgAlgsRC lr P).inSlot s (inHeadR lr P s st).draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStartR lr P s st) = some cur1)
    (h : KeyColl repsInA cur1.recs ∨ KeyColl repsInH cur1.recs) :
    ∃ kind idx, extractorFires P (inSiteCR lr P t0 kind idx) s := by
  obtain ⟨q, c, hq, hev⟩ := specIn_of_coll cur1.recs h
  have hq9 : q < 9 := by rw [← specIn_length]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨hjb, hkb⟩ := specIn_mem q c hq
  refine ⟨1, ⟨32772 + q, by simp [cursorSiteCounts]; omega⟩, ?_⟩
  rw [inSiteCR_in lr P t0 q hq9, List.getD_eq_getElem?_getD, hq, Option.getD_some]
  exact inColl_firesR lr P t0 s st htrace cur1 hcur1 c hjb hkb (specIn_below q c hq) hev

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the first replaced index `32772`; at every rule, instance and start its site is a collision
site of the kind-1 charge. Failure control: index `32771` is not replaced. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises x := x = 32772
  honestAccepts x :=
    (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr) (hx : x < cursorSiteCounts .inC 1),
      (inSiteCR lr P t0 1 ⟨x, hx⟩).boundK = kPer gP (2 ^ 17) (2 ^ 20) 1) ∧
    collSlot .inC 1 x = some (true, 0) ∧ collSlot .inC 1 (x - 1) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(32772 : ℕ), rfl, fun lr P t0 hx => ?_, by decide, by decide⟩
  have h := inSiteCR_in lr P t0 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h]
  rfl

end ZK60.Lib.SegmentRun.JHonest.InCollRJ
