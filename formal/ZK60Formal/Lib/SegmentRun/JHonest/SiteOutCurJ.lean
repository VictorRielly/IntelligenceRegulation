/-
J8 completeness, the squeeze-freshness premise, part 28 (item 1 of the session-48 brief, OUT-C): **the OUT-C slot
cursor anchor and the OUT-C kind-4 and kind-2 sites**.

The OUT-C slot sites read the prover's slot cursor at a slot `i` (`OutSitesRJ.outSlotCurR`). By queries (`outCurOC`):
the `A` and `M` trees, the head absorbs from the state's transcript (`QLOutC.outcHeadOps`: frame, `A`, `M`), the two
head draws `[γ, α]`, the `H` tree at those draws, `absorb_root(H)`, then `SiteCurJ.slotCurOC` from the head's slot
start at `OutcV.bga`; it returns the cursor and the head draws.
* **`outCurOC_run`**: at every instance `P0` and oracle, the cursor at `instG P0 G` (`outCurAt`, the state-level body
  of `outSlotCurR`: `outSlotCurR_eq`) with the head's draws;
* **`disc_outCurOC`** (exact absorbs and draws, free trees), `outCurOC_key`, `outCurOC_bounded`, and at J
  **`outCurB_le`** (within the OUT-C stage budget `822,928`, for every slot `≤ 8`; `outcSB_shield`);
* the kind-4 sites (`outcNzList`, `23` entries, slots `≤ 6`, draws `≤ 22`): the cursor's transcript, then `p.2` draws;
  bad set `{0}` (no oracle). **`outC4SiteOk`**;
* the kind-2 sites (slots `0..7`): the cursor, the slot's draws and `absorb_u64("pb-slot", i)` (`SiteInSlotJ.slotT2OC`);
  the budget fits the cursor budget at slot `i + 1 ≤ 8`. **`outC2SiteOk`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C kind-4 list has `23` entries, every slot `≤ 6` and draw
`≤ 22`, and the kind-2 count is `8`; failure control: entry `23` does not exist.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInSlotJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteHeadsJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteOutCurJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield (outcNzList)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_bounded tableTree_root)
open ZK60.HonestOpen (mTab)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outShape outcHeadOps jOutcSlotHead_eq outP)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (rootOf_mask)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB slotPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt proveSlotCursor unitZeroExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC disc_bind_free disc_mono_e disc_obind discX_jOpsOC
  discX_jcChVecOC)
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_post)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteCurJ (slotCurOC slotCurOC_run slotCurOC_bounded proveSlotCursor_key)
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ (discX_slotCurOC' run_retL loopB_mono disc_omap pairE_unitZero)
open ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ (slotT2OC slotT2OC_run slotT2OC_bounded disc_slotT2OC loopB_snoc)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The cursor at the state -/

section At

variable (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)

/-- The OUT-C slot head at the state (rule `lrV2`). -/
noncomputable def outHeadAt : EndpointSlotHead :=
  jOutcSlotHead P.H (outInstanceVR lrV2 P) ((cfgAlgsRC lrV2 P).outRoots s) st.transcript

/-- **The OUT-C slot cursor at slot `i` at the state** (the body of `OutSitesRJ.outSlotCurR`). -/
noncomputable def outCurAt (i : ℕ) : Option SlotCursor :=
  proveSlotCursor P.H (outInstanceVR lrV2 P).bp (fun _ => (outInstanceVR lrV2 P).bp.endpointLogN) jOutcSel
    ((cfgAlgsRC lrV2 P).outSlot s) st.owner.sourceSeal.prepared .outC (OutcV.bga (outHeadAt P s st).draws).1
    (OutcV.bga (outHeadAt P s st).draws).2.1 (OutcV.bga (outHeadAt P s st).draws).2.2 i 0
    (slotStart (outHeadAt P s st) st.owner.pairs st.joint.census)

theorem outSlotCurR_eq (t0 : Tr) (i : ℕ) :
    OutSitesRJ.outSlotCurR lrV2 P s t0 i = (traceStateAtRC lrV2 P s t0 .outC).bind fun st => outCurAt P s st i :=
  rfl

end At

/-! ## 2. The cursor by queries -/

section Model

variable {L : ℕ}

theorem algOut_withH (C : NativeConfig) (h : HIn → Dig) :
    (algorithmsR lrV2 { C with H := h } shdP_U shdP_hbij).output = C.output := rfl

theorem algOutSlot_withH (C : NativeConfig) (h : HIn → Dig) :
    (algorithmsR lrV2 { C with H := h } shdP_U shdP_hbij).outSlot
      = (algorithmsR lrV2 C shdP_U shdP_hbij).outSlot := rfl

theorem outShape_withH (C : NativeConfig) (h : HIn → Dig) : outShape { C with H := h } = outShape C := rfl

/-- The OUT-C slot cursor from a slot start, at the head draws `d` (a plain argument). -/
noncomputable def outLoopOC (C : NativeConfig) (s : NativeSample) (prep : PreparedPairSource) (d : List Fp2) (i : ℕ)
    (cur : SlotCursor) : OC (QB L) Dig (Option SlotCursor) :=
  slotCurOC C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s)
    prep .outC (OutcV.bga d).1 (OutcV.bga d).2.1 (OutcV.bga d).2.2 i 0 cur

theorem outLoopOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (prep : PreparedPairSource)
    (d : List Fp2) (i : ℕ) (cur : SlotCursor) :
    (outLoopOC C s prep d i cur).run G
      = proveSlotCursor (liftH G) C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s) prep .outC (OutcV.bga d).1 (OutcV.bga d).2.1
        (OutcV.bga d).2.2 i 0 cur :=
  slotCurOC_run _ _ _ _ _ _ _ _ _ G i 0 cur

/-- **The OUT-C slot cursor at slot `i` by queries**, with the head's draws (irreducible). -/
@[irreducible] noncomputable def outCurOC (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) : OC (QB L) Dig (Option (SlotCursor × List Fp2)) :=
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (outShape C).depth s.output.a).bind fun lvA =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)).bind fun lvM =>
  (jOpsOC st.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).bind
    fun t1 =>
  (jcChVecOC t1 2).bind fun p =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (outShape C).depth (s.output.h p.1)).bind fun lvH =>
  (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.output.bp.hRows C.output.bp.logCols)).bind fun tH =>
  (outLoopOC C s st.owner.sourceSeal.prepared p.1 i (slotStart ⟨(readRoot lvA).getD zeroDig,
      (readRoot lvM).getD zeroDig, (readRoot lvH).getD zeroDig, p.1, tH⟩ st.owner.pairs st.joint.census)).bind
    fun o => .ret (o.map fun c => (c, p.1))

theorem outCurOC_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) :
    (outCurOC (shieldConfigR lrV2 P0) s st i).run G
      = (outCurAt (instG P0 G) s st i).map fun c => (c, (outHeadAt (instG P0 G) s st).draws) := by
  unfold outCurOC
  simp only [OC.run_bind, tableTree_root, Option.getD_some, jOpsOC_run, run_retL, jcChVecOC_run, outLoopOC_run]
  rw [rootOf_mask]
  unfold outCurAt outHeadAt outInstanceVR cfgAlgsRC
  dsimp only
  rw [shieldConfigR_withH lrV2 P0 (liftH G), (QLOutC.algorithmsR_outc (lr := lrV2) shdP_U shdP_hbij _ s).2.1,
    jOutcSlotHead_eq]
  dsimp only [QLOutC.outRoots, outP, algOut_withH, algOutSlot_withH, outShape_withH]

variable (G : QB L → Dig) (kk : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The cursor model is disciplined from the state's counter** (exact absorbs, draws and slot steps; free trees). -/
theorem disc_outCurOC (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed) (i : ℕ)
    (hl : C.stageTag.leaf ≠ kk) (hn : C.stageTag.node ≠ kk) :
    Disc kk G (tcS st) 0 (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat) (outCurOC C s st i) := by
  unfold outCurOC
  refine disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _)
    (disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _) ?_)
  have hpost : ∀ (A : OC (QB L) Dig (Option SlotCursor)) (d : List Fp2) (n e : ℕ),
      DiscX kk G n e (oC fun c : SlotCursor => c.tr.counter.toNat) A →
      DiscX kk G n e (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat)
        (A.bind fun o => .ret (o.map fun c => (c, d))) := fun A d n e hA =>
    discX_post _ hA fun m hm => by
      revert hm
      generalize A.run G = o
      cases o with
      | none => intro hm; cases hm
      | some c => intro hm; exact hm
  unfold outLoopOC
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 st.transcript _).disc) fun t1 => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun p : List Fp2 × Tr => p.2.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jcChVecOC G kk h47 _ _).disc) fun p => ?_
  refine FreshBlkJ.disc_bind_freeV (fun m => logBelow_tableTreeOC G _ hl hn _ _) fun lvH => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 _ _).disc) fun tH => ?_
  exact disc_mono_e (Nat.zero_le _) (hpost _ _ _ _ (discX_slotCurOC' _ _ _ _ _ _ _ _ _ G kk h47 i 0 _ rfl)).disc

/-- **The cursor keeps the state's key.** -/
theorem outCurOC_key (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) (i : ℕ)
    (a : SlotCursor × List Fp2) (h : (outCurOC (shieldConfigR lrV2 P0) s st i).run G = some a) :
    a.1.tr.key = st.transcript.key := by
  rw [outCurOC_run] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  refine (proveSlotCursor_key _ _ _ _ _ _ _ _ _ _ i 0 _ c hc).trans ?_
  unfold outHeadAt
  rw [jOutcSlotHead_eq]
  dsimp only [slotStart, outP]
  rw [CommitTotal.runOps_key, RunReadyInv.challengeFp2Vec_key, CommitTotal.runOps_key]

/-- The cursor model's budget at slot `i` (trees, `6` absorbs, `2` draws, `absorb_root(H)`, `i` slots). -/
def outCurB (C : NativeConfig) (i : ℕ) : ℕ :=
  (2 ^ (outShape C).depth * 1 + 2 ^ (outShape C).depth) + ((2 ^ 12 * 1 + 2 ^ 12) + (6 +
    (2 + ((2 ^ (outShape C).depth * 1 + 2 ^ (outShape C).depth) + (3 +
    (loopB C.output.bp (fun _ => C.output.bp.endpointLogN) i 0 + 0))))))

theorem outCurOC_bounded (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed) (i : ℕ) :
    (outCurOC (L := L) C s st i).Bounded (outCurB C i) := by
  unfold outCurOC outCurB
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ _ _) fun lvA => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [outcHeadOps, rootAbsOps, QLOutC.outcFrameOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ _ _) fun lvH => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [rootAbsOps])) fun tH => ?_
  unfold outLoopOC
  exact OC.Bounded.bind (slotCurOC_bounded _ _ _ _ _ _ _ _ _ i 0 _) fun o =>
    QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

theorem outNs (P : ShieldInstance) : (shieldConfigR lrV2 P).output.lay.ns = 8 := rfl

/-- At J's configuration the OUT-C stage budget fits `822,928`. -/
theorem outcSB_shield (P : ShieldInstance) : QLStageB.outcSB 1 (shieldConfigR lrV2 P) 76 38 2 256 ≤ 822928 := by
  rw [← QLTopB.outJB_const_eq, ← QLTopB.outJB_shield P]
  unfold QLDriveB.outJB
  omega

/-- **At J the cursor model fits the OUT-C stage budget** at every slot `≤ 8`. -/
theorem outCurB_le (P : ShieldInstance) (i : ℕ) (hi : i ≤ 8) : outCurB (shieldConfigR lrV2 P) i ≤ 822928 := by
  have hS := outcSB_shield P
  have hm := loopB_mono (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN) i
    (shieldConfigR lrV2 P).output.lay.ns 0 (by rw [outNs]; exact hi)
  unfold outCurB
  unfold QLStageB.outcSB at hS
  generalize 2 ^ (outShape (shieldConfigR lrV2 P)).depth = a at hS ⊢
  generalize loopB (shieldConfigR lrV2 P).output.bp (fun _ => (shieldConfigR lrV2 P).output.bp.endpointLogN) i 0
    = b at hm ⊢
  omega

/-- **The kind-2 anchor fits the cursor budget at the next slot.** -/
theorem outCurB_step (C : NativeConfig) (i : ℕ) :
    outCurB C i + ((atLog C.output.bp C.output.bp.endpointLogN).draws i + (1 + 0)) ≤ outCurB C (i + 1) := by
  unfold outCurB
  rw [loopB_snoc]
  unfold jStPB slotPB
  rw [Nat.zero_add]
  omega

end Model

/-! ## 3. The sites at S -/

theorem outNz_bound : ∀ q ∈ outcNzList, q.1 ≤ 6 ∧ q.2 ≤ 22 := by decide

theorem outNz_length : outcNzList.length = 23 := by decide

/-- **The kind-4 OUT-C site's pair** (a nonzero-list index) is a map of the cursor at its slot. -/
theorem pairE_outC4 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 4))
    (hnz : idx.val < outcNzList.length) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 4 idx) s
      = (OutSitesRJ.outSlotCurR lrV2 P s t0 (outcNzList[idx.val]).1).map fun cur =>
        (drawTrAt P.H cur.tr (outcNzList[idx.val]).2, badDigs ({0} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .outC 4 idx.val = none := rfl
  show pairE (OutCollRJ.outSiteCR lrV2 P t0 4 idx) s = _
  unfold OutCollRJ.outSiteCR
  rw [hc]
  simp only [OutSitesRJ.outCSiteExtractorR]
  rw [dif_pos hnz, pairE_unitZero]
  cases OutSitesRJ.outSlotCurR lrV2 P s t0 (outcNzList[idx.val]).1 <;> rfl

/-- **The kind-2 OUT-C site's pair** is a map of the cursor at its slot. -/
theorem pairE_outC2 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 2)) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 2 idx) s
      = (traceStateAtRC lrV2 P s t0 .outC).bind fun st => (outCurAt P s st idx.val).map fun cur =>
        (slotT2 P.H (atLog (outInstanceVR lrV2 P).bp (outInstanceVR lrV2 P).bp.endpointLogN) idx.val cur.tr,
          badDigs ({0} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .outC 2 idx.val = none := rfl
  show pairE (OutCollRJ.outSiteCR lrV2 P t0 2 idx) s = _
  unfold OutCollRJ.outSiteCR
  rw [hc]
  show pairE (InstalledCover28Base.unitZeroExtractor _) s = _
  rw [pairE_unitZero]
  dsimp only
  rw [outSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases outCurAt P s st idx.val <;> rfl

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The OUT-C cursor at slot `i` at S (with the head draws). -/
noncomputable def outCurS (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (SlotCursor × List Fp2)) :=
  outCurOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st i

theorem outCurS_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (i : ℕ) (st : WireRun.RunState Committed) :
    (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
      = (outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st
          i).map fun c => (c, (outHeadAt (dInstS Lq hL20 R cfg tok v G cs)
            (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st).draws) := by
  unfold outCurS
  rw [outCurOC_run, dSampleS_eq]
  rfl

theorem outCurS_bounded (i : ℕ) (hi : i ≤ 8) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) :
    (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).Bounded 822928 := by
  unfold outCurS
  exact OC.Bounded.mono (outCurOC_bounded _ _ st i) (outCurB_le _ i hi)

include hL20 in
theorem disc_outCurS (hd : (startMsg cfg.domain).length ≠ 47) (G : QB Lq → Dig) (i : ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat)
      (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) := by
  have pins := jFreshPinsS_of cfg v hd
  unfold outCurS
  exact disc_outCurOC G cfg.key (le_trans (by norm_num) hL20) _ _ st i (pins.stageLeaf _) (pins.stageNode _)

theorem outCurS_key (G : QB Lq → Dig) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) (a : SlotCursor × List Fp2)
    (h : (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).run G = some a) :
    a.1.tr.key = st.transcript.key :=
  outCurOC_key G _ _ st i a h

/-! ### OUT-C kind 4 -/

/-- The kind-4 anchor: the cursor's transcript. -/
noncomputable def outC4F (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).bind fun o => .ret (o.map fun a => (a.1.tr, ()))

theorem outC4_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .outC 4))
    (hnz : idx.val < outcNzList.length) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (outC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (outcNzList[idx.val]).1)
        (fun _ => some (outcNzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs .outC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC 4 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hF : ∀ st, (outC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (outcNzList[idx.val]).1 cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
        = (outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          st (outcNzList[idx.val]).1).map fun c => (c.tr, ()) := fun st => by
    unfold outC4F
    rw [OC.run_bind, outCurS_run]
    cases outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (outcNzList[idx.val]).1 <;> rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .outC (by decide), pairE_outC4 _ _ idx hnz,
    outSlotCurR_eq]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (outcNzList[idx.val]).1 <;> rfl

/-- **Each kind-4 OUT-C site has a model meeting `SiteOkS`** (nonzero-list indices through the cursor anchor; the
others are padding, `SiteNoneJ`; public pins: the domain pin and `cfg.key.isSome`). -/
theorem outC4SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 4)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .outC 4 idx M := by
  by_cases hnz : idx.val < outcNzList.length
  · have hb := outNz_bound _ (List.getElem_mem hnz)
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (outC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (outcNzList[idx.val]).1)
      (fun _ => some (outcNzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks .outC 4 idx
      (by decide) (fun cs G => outC4_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx hnz) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 822928 + 0) (bS := 22)
      (fun cs x st => OC.Bounded.bind (outCurS_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv _
        (le_trans hb.1 (by norm_num)) cs x st) fun _ => QLBase.ret_bounded (I := QB Lq) (O := Dig) _ 0)
      (by norm_num) (fun _ j hj => by cases hj; exact hb.2) (by norm_num)⟩
    · exact disc_omap _ (fun _ => rfl) (disc_outCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
    · unfold outC4F at h
      rw [OC.run_bind] at h
      revert h
      generalize hr : (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv (outcNzList[idx.val]).1 cs
        (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = o
      cases o with
      | none => intro h; cases h
      | some a =>
        intro h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact outCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a hr
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .outC 4 idx
      (Or.inr (Or.inr ⟨rfl, by rw [outNz_length] at hnz; omega⟩))

/-! ### OUT-C kind 2 -/

/-- The kind-2 anchor at slot `i`: the cursor, then the slot's draws and `pb-slot`. -/
noncomputable def outC2F (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) fun a =>
    slotT2OC (atLog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp
      (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp.endpointLogN) i a.1.tr

theorem outC2_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .outC 2)) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (outC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val)
        (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs .outC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC 2 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .outC (by decide), pairE_outC2]
  unfold outC2F
  simp only [obind_run, outCurS_run, slotT2OC_run]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st idx.val <;> rfl

/-- **Each kind-2 OUT-C site has a model meeting `SiteOkS`** (public pins: the domain pin and `cfg.key.isSome`). -/
theorem outC2SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 2)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .outC 2 idx M := by
  have hi : idx.val < 8 := idx.isLt
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (outC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val)
    (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks .outC 2 idx (by decide)
    (fun cs G => outC2_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx) (e := 0)
    (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 822928) (bS := 0) (fun cs x st => ?_)
    (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
  · unfold outC2F
    exact disc_obind (disc_outCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
      fun a _ => disc_slotT2OC G cfg.key (le_trans (by norm_num) hL20) _ _ _
  · unfold outC2F at h
    rw [obind_run] at h
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [slotT2OC_run] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    exact (RunReadyInv.challengeFp2Vec_key _ _ _).trans
      (outCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a ha)
  · have h1 := outCurB_step (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) idx.val
    have h2 := outCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (idx.val + 1) (by omega)
    have hA : (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val cs x st).Bounded
        (outCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) idx.val) := by
      unfold outCurS
      exact outCurOC_bounded _ _ st idx.val
    unfold outC2F
    exact OC.Bounded.mono (obind_bounded hA fun a => slotT2OC_bounded _ _ _) (le_trans h1 h2)

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a list; premise: it is the OUT-C kind-4 list `outcNzList`; conclusion: it has `23` entries,
each at a slot `≤ 6` and draw `≤ 22`, and the OUT-C kind-2 count is `8`; failure control: entry `23` does not exist. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises l := l = outcNzList
  honestAccepts l := l.length = 23 ∧ (∀ q ∈ l, q.1 ≤ 6 ∧ q.2 ≤ 22) ∧ cursorSiteCounts .outC 2 = 8 ∧ l[23]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨outcNzList, rfl, outNz_length, outNz_bound, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteOutCurJ
