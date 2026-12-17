/-
J8 completeness, the squeeze-freshness premise, part 29 (item 1 of the session-48 brief, the blocks): **the block slot
cursor anchor and the block kind-4 and kind-2 sites**.

Block `k`'s slot sites read the prover's slot cursor at a slot `i` (`BlkSitesRJ.blkSlotCurR`). By queries
(`blkCurOC`): the `A` source commitment (`QLBlock.nwCommitAOC`), the mask tree, the stage absorbs and
`absorb_source(A)`, `absorb(M)` from the state's transcript (`jStageOps`, `jRootOpsA jSrcAV2`), the three squeezes
`β`, `γ`, `α`, the `H` source commitment at those draws (`QLBlock.nwCommitHOC`), `absorb_source(H)`
(`jRootOpsH jSrcHV2`), then `SiteCurJ.slotCurOC` from the header's first cursor (`BlkSitesRJ.blkStartR`); it returns
the cursor and `(β, γ, α)`.
* **`blkCurOC_run`**: at every instance `P0` and oracle, the cursor at `instG P0 G` (`blkCurAt`, the state-level body
  of `blkSlotCurR`: `blkSlotCurR_eq`) with the block's `(β, γ, α)` (`BlkSitesRJ.blkBgaR`);
* **`disc_blkCurOC`** (exact absorbs and squeezes; free trees under the stage tag and tower tag keys),
  `blkCurOC_key`, `blkCurOC_bounded`, and at J **`blkCurB_le`** (within the block stage budget `9,368,081`, for every
  slot `≤ 23`; `SiteStateJ.blockSB_shield`);
* the kind-4 sites (`blkU1NzList`, `16` entries, slots `≤ 19`, draws `≤ 31`): the cursor's transcript, then `p.2`
  draws; bad set `{0}` (no oracle). **`blkC4SiteOk`**;
* the kind-2 sites (slots `0..22`): the cursor, the slot's draws and `absorb_u64("pb-slot", i)`; the budget fits the
  cursor budget at slot `i + 1 ≤ 23`. **`blkC2SiteOk`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the block kind-4 list has `16` entries, every slot `≤ 19` and draw
`≤ 31`, and the block kind-2 count is `23`; failure control: entry `16` does not exist.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInSlotJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteHeadsJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteBlkCurJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (RoleK)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShieldU1 (blkU1NzList)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_bounded tableTree_root)
open ZK60.HonestOpen (mTab)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (nwCommitAOC nwCommitAOC_run nwCommitAOC_bounded nwCommitHOC
  nwCommitHOC_run nwCommitHOC_bounded rootOf_mask jBga_sq jHdr_sq bvR_P bvR_srcA bvR_srcH)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB slotPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts blockCore)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt proveSlotCursor unitZeroExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC disc_bind_free disc_mono_e disc_obind discX_jOpsOC
  discX_jcSqOC)
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_post)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshBlkJ (logBelow_nwCommitAOC logBelow_nwCommitHOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteCurJ (slotCurOC slotCurOC_run slotCurOC_bounded proveSlotCursor_key)
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ (discX_slotCurOC' run_retL loopB_mono disc_omap pairE_unitZero)
open ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ (slotT2OC slotT2OC_run slotT2OC_bounded disc_slotT2OC loopB_snoc)
open ZK60.Lib.SegmentRun.JHonest.SiteHeadsJ (jPreA_ops block_mem)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. The cursor at the state -/

section At

variable (P : ShieldInstance) (s : NativeSample) (k : Fin blocks) (st : WireRun.RunState Committed)

/-- **Block `k`'s slot cursor at slot `i` at the state** (the body of `BlkSitesRJ.blkSlotCurR`). -/
noncomputable def blkCurAt (i : ℕ) : Option SlotCursor :=
  proveSlotCursor P.H ((cfgAlgsRC lrV2 P).middle k).P (fun _ => ((cfgAlgsRC lrV2 P).middle k).P.endpointLogN)
    (selected k.val) ((cfgAlgsRC lrV2 P).blockSlot s k) st.owner.sourceSeal.prepared (.block k.val)
    (BlkSitesRJ.blkBgaR lrV2 P s k st).1 (BlkSitesRJ.blkBgaR lrV2 P s k st).2.1 (BlkSitesRJ.blkBgaR lrV2 P s k st).2.2
    i 0 (BlkSitesRJ.blkStartR lrV2 P s k st)

theorem blkSlotCurR_eq (t0 : Tr) (i : ℕ) :
    BlkSitesRJ.blkSlotCurR lrV2 P s t0 k i
      = (traceStateAtRC lrV2 P s t0 (.block k)).bind fun st => blkCurAt P s k st i := rfl

end At

/-! ## 2. The cursor by queries -/

section Model

variable {L : ℕ}

/-- `absorb_source(A)` and `M` read only the core's `A` and mask roots. -/
theorem jRootOpsA_core (sA : SrcShape) (a h m : Dig) :
    jRootOpsA sA (blockCore a h m) = srcOps labA a sA ++ [.absorb labM m.toList] := rfl

theorem jRootOpsH_core (sH : SrcShape) (a h m : Dig) : jRootOpsH sH (blockCore a h m) = srcOps labH h sH := rfl

/-- Block `k`'s slot data (the native witness algorithm's, written without the hash). -/
noncomputable def blkD (C : NativeConfig) (s : NativeSample) (k : Fin blocks) :
    (s' : ℕ) → Fp2 → SlotData (atLog (C.middle k) (C.middle k).endpointLogN) :=
  fun _ => ConcreteSlots.slotData shdP_U shdP_hbij (atLog (C.middle k) (C.middle k).endpointLogN)
    (readBlock shdP_U (s.middle k)) (selected k.val) (ConcreteSlots.scheduledPlane s.prepared (.block k.val))
    (s.middle k).mask

/-- The block parameters of the native algorithms are the configuration's (no `rfl` across two hashes). -/
theorem midP (P : ShieldInstance) (k : Fin blocks) : ((cfgAlgsRC lrV2 P).middle k).P = (shieldConfigR lrV2 P).middle k := by
  unfold cfgAlgsRC
  dsimp only [LeafRuleRun.algorithmsR, bvR_P]

/-- Block `k`'s slot cursor from a slot start, at the draws `bga` (a plain argument). -/
noncomputable def blkLoopOC (C : NativeConfig) (s : NativeSample) (k : Fin blocks) (prep : PreparedPairSource)
    (bga : Fp2 × Fp2 × Fp2) (i : ℕ) (cur : SlotCursor) : OC (QB L) Dig (Option SlotCursor) :=
  slotCurOC (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val) (blkD C s k) prep (.block k.val)
    bga.1 bga.2.1 bga.2.2 i 0 cur

theorem blkLoopOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (k : Fin blocks)
    (prep : PreparedPairSource) (bga : Fp2 × Fp2 × Fp2) (i : ℕ) (cur : SlotCursor) :
    (blkLoopOC C s k prep bga i cur).run G
      = proveSlotCursor (liftH G) (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val) (blkD C s k)
        prep (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 cur :=
  slotCurOC_run _ _ _ _ _ _ _ _ _ G i 0 cur

/-- **Block `k`'s slot cursor at slot `i` by queries**, with `(β, γ, α)` (irreducible). -/
@[irreducible] noncomputable def blkCurOC (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (i : ℕ) : OC (QB L) Dig (Option (SlotCursor × (Fp2 × Fp2 × Fp2))) :=
  (nwCommitAOC (lrV2OC (L := L)) C (s.middle k)).bind fun ca =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).bind fun lvM =>
  (jOpsOC st.transcript (jStageOps k.val (bd k.val) ++ jRootOpsA jSrcAV2
    (blockCore ((ca.map fun r => r.oracle.root).getD C.blockKey) ((ca.map fun r => r.oracle.root).getD C.blockKey)
      ((readRoot lvM).getD zeroDig)))).bind fun t1 =>
  (jcSqOC t1).bind fun b =>
  (jcSqOC b.2).bind fun g =>
  (jcSqOC g.2).bind fun a =>
  (nwCommitHOC (lrV2OC (L := L)) C (s.middle k) (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)).bind
    fun ch =>
  (jOpsOC a.2 (jRootOpsH jSrcHV2 (blockCore ((ca.map fun r => r.oracle.root).getD C.blockKey)
    ((ch.map fun r => r.oracle.root).getD C.blockKey) ((readRoot lvM).getD zeroDig)))).bind fun tH =>
  (blkLoopOC C s k st.owner.sourceSeal.prepared (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1) i
    ⟨[], {}, [], tH, st.owner.pairs, st.joint.census⟩).bind fun o =>
  .ret (o.map fun c => (c, (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)))

theorem blkCurOC_run (G : QB L → Dig) (P0 : ShieldInstance) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (i : ℕ) :
    (blkCurOC (shieldConfigR lrV2 P0) P0.blockDigest k s st i).run G
      = (blkCurAt (instG P0 G) s k st i).map fun c => (c, BlkSitesRJ.blkBgaR lrV2 (instG P0 G) s k st) := by
  unfold blkCurOC
  simp only [OC.run_bind, nwCommitAOC_run, tableTree_root, Option.getD_some, jOpsOC_run, run_retL, jcSqOC_run,
    nwCommitHOC_run, blkLoopOC_run]
  rw [rootOf_mask, runOps_append, ← jStageAbsC_ops]
  unfold blkCurAt BlkSitesRJ.blkStartR BlkSitesRJ.blkBgaR BlkSitesRJ.inBlockOf cfgAlgsRC
  dsimp only
  rw [jHdr_sq, jBga_sq, shieldConfigR_withH lrV2 P0 (liftH G)]
  dsimp only [LeafRuleRun.algorithmsR, bvR_srcA, bvR_srcH, bvR_P, blkD, jRootOpsA_core, jRootOpsH_core]
  unfold blkD
  rfl

variable (G : QB L → Dig) (kk : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The cursor model is disciplined from the state's counter** (exact absorbs, squeezes and slot steps; free
commitments and trees). -/
theorem disc_blkCurOC (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (i : ℕ) (hl : C.stageTag.leaf ≠ kk) (hn : C.stageTag.node ≠ kk)
    (hR : ∀ k', RoleK C.towerTags k' → k' ≠ kk) :
    Disc kk G (tcS st) 0 (oC fun a : SlotCursor × (Fp2 × Fp2 × Fp2) => a.1.tr.counter.toNat)
      (blkCurOC C bd k s st i) := by
  unfold blkCurOC
  refine disc_bind_free (fun m => logBelow_nwCommitAOC C.towerTags hR C rfl _ m)
    (disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _) ?_)
  have hpost : ∀ (A : OC (QB L) Dig (Option SlotCursor)) (d : Fp2 × Fp2 × Fp2) (n e : ℕ),
      DiscX kk G n e (oC fun c : SlotCursor => c.tr.counter.toNat) A →
      DiscX kk G n e (oC fun a : SlotCursor × (Fp2 × Fp2 × Fp2) => a.1.tr.counter.toNat)
        (A.bind fun o => .ret (o.map fun c => (c, d))) := fun A d n e hA =>
    discX_post _ hA fun m hm => by
      revert hm
      generalize A.run G = o
      cases o with
      | none => intro hm; cases hm
      | some c => intro hm; exact hm
  unfold blkLoopOC
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 st.transcript _).disc) fun t1 => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun p : Dig × Tr => p.2.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jcSqOC G kk h47 _).disc) fun b => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun p : Dig × Tr => p.2.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jcSqOC G kk h47 _).disc) fun g => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun p : Dig × Tr => p.2.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jcSqOC G kk h47 _).disc) fun a => ?_
  refine FreshBlkJ.disc_bind_freeV (fun m => logBelow_nwCommitHOC C.towerTags hR C rfl _ _ m) fun ch => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 _ _).disc) fun tH => ?_
  exact disc_mono_e (Nat.zero_le _) (hpost _ _ _ _ (discX_slotCurOC' _ _ _ _ _ _ _ _ _ G kk h47 i 0 _ rfl)).disc

/-- **The cursor keeps the state's key.** -/
theorem blkCurOC_key (P0 : ShieldInstance) (k : Fin blocks) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) (a : SlotCursor × (Fp2 × Fp2 × Fp2))
    (h : (blkCurOC (shieldConfigR lrV2 P0) P0.blockDigest k s st i).run G = some a) :
    a.1.tr.key = st.transcript.key := by
  rw [blkCurOC_run] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  refine (proveSlotCursor_key _ _ _ _ _ _ _ _ _ _ i 0 _ c hc).trans ?_
  unfold BlkSitesRJ.blkStartR BlkSitesRJ.inBlockOf
  dsimp only
  rw [jHdr_eq, CommitTotal.runOps_key, jStageAbsC_ops, CommitTotal.runOps_key]

/-- The cursor model's budget at slot `i` (the `A` commitment, the mask tree, `9` absorbs, `3` squeezes, the `H`
commitment, `6` absorbs, `i` slots). -/
def blkCurB (C : NativeConfig) (k : Fin blocks) (i : ℕ) : ℕ :=
  ((QLBlock.bG C).a.domain * 1 + (QLBlock.bG C).a.domain) + ((2 ^ 12 * 1 + 2 ^ 12) + (9 + (1 + (1 + (1 +
    (((QLBlock.bG C).h.domain * 1 + (QLBlock.bG C).h.domain) + (6 +
    (loopB (C.middle k) (fun _ => (C.middle k).endpointLogN) i 0 + 0))))))))

theorem blkCurOC_bounded (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (i : ℕ) : (blkCurOC (L := L) C bd k s st i).Bounded (blkCurB C k i) := by
  unfold blkCurOC blkCurB
  refine OC.Bounded.bind (nwCommitAOC_bounded (lrV2OC (L := L)) _ _) fun ca => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 9 (le_of_eq rfl)) fun t1 => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun b => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun g => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun a => ?_
  refine OC.Bounded.bind (nwCommitHOC_bounded (lrV2OC (L := L)) _ _ _) fun ch => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (le_of_eq rfl)) fun tH => ?_
  unfold blkLoopOC
  exact OC.Bounded.bind (slotCurOC_bounded _ _ _ _ _ _ _ _ _ i 0 _) fun o =>
    QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

theorem blkSlots (P : ShieldInstance) (k : Fin blocks) : ((shieldConfigR lrV2 P).middle k).geom.slots.length = 23 := by
  have hg : ((shieldConfigR lrV2 P).middle k).geom = QLTopB.cBlkGeom := QLTopB.topBlk_geom lrV2 _ _ _ _ _ k.val
  rw [hg]
  rfl

/-- **At J the cursor model fits the block stage budget** at every slot `≤ 23`. -/
theorem blkCurB_le (P : ShieldInstance) (k : Fin blocks) (i : ℕ) (hi : i ≤ 23) :
    blkCurB (shieldConfigR lrV2 P) k i ≤ 9368081 := by
  have hS := SiteStateJ.blockSB_shield P k
  have hm := loopB_mono ((shieldConfigR lrV2 P).middle k) (fun _ => ((shieldConfigR lrV2 P).middle k).endpointLogN) i
    ((shieldConfigR lrV2 P).middle k).geom.slots.length 0 (by rw [blkSlots]; exact hi)
  unfold blkCurB
  unfold QLBlockC.blockSB at hS
  generalize (QLBlock.bG (shieldConfigR lrV2 P)).a.domain = a at hS ⊢
  generalize (QLBlock.bG (shieldConfigR lrV2 P)).h.domain = b at hS ⊢
  generalize loopB ((shieldConfigR lrV2 P).middle k) (fun _ => ((shieldConfigR lrV2 P).middle k).endpointLogN) i 0
    = c at hm ⊢
  omega

/-- **The kind-2 anchor fits the cursor budget at the next slot.** -/
theorem blkCurB_step (C : NativeConfig) (k : Fin blocks) (i : ℕ) :
    blkCurB C k i + ((atLog (C.middle k) (C.middle k).endpointLogN).draws i + (1 + 0)) ≤ blkCurB C k (i + 1) := by
  unfold blkCurB
  rw [loopB_snoc]
  unfold jStPB slotPB
  rw [Nat.zero_add]
  omega

end Model

/-! ## 3. The sites at S -/

theorem blkNz_bound : ∀ q ∈ blkU1NzList, q.1 ≤ 19 ∧ q.2 ≤ 31 := by decide

theorem blkNz_length : blkU1NzList.length = 16 := by decide

/-- **The kind-4 block site's pair** (a nonzero-list index) is a map of the cursor at its slot. -/
theorem pairE_blkC4 (P : ShieldInstance) (t0 : Tr) (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 4))
    (hnz : idx.val < blkU1NzList.length) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 (.block k) 4 idx) s
      = (BlkSitesRJ.blkSlotCurR lrV2 P s t0 k (blkU1NzList[idx.val]).1).map fun cur =>
        (drawTrAt P.H cur.tr (blkU1NzList[idx.val]).2, badDigs ({0} : Finset shdP_K)) := by
  have hc : BlkAlphaSiteJ.alphaSlot (.block k) 4 idx.val = none := rfl
  show pairE (BlkSitesRJ.blkSiteAR lrV2 P t0 k 4 idx) s = _
  unfold BlkSitesRJ.blkSiteAR
  rw [hc]
  simp only [BlkSitesRJ.blkSiteExtractorR]
  rw [dif_pos hnz, pairE_unitZero]
  cases BlkSitesRJ.blkSlotCurR lrV2 P s t0 k (blkU1NzList[idx.val]).1 <;> rfl

/-- **The kind-2 block site's pair** is a map of the cursor at its slot. -/
theorem pairE_blkC2 (P : ShieldInstance) (t0 : Tr) (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 2))
    (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 (.block k) 2 idx) s
      = (traceStateAtRC lrV2 P s t0 (.block k)).bind fun st => (blkCurAt P s k st idx.val).map fun cur =>
        (slotT2 P.H (atLog ((cfgAlgsRC lrV2 P).middle k).P ((cfgAlgsRC lrV2 P).middle k).P.endpointLogN) idx.val
          cur.tr, badDigs ({0} : Finset shdP_K)) := by
  have hc : BlkAlphaSiteJ.alphaSlot (.block k) 2 idx.val = none := rfl
  show pairE (BlkSitesRJ.blkSiteAR lrV2 P t0 k 2 idx) s = _
  unfold BlkSitesRJ.blkSiteAR
  rw [hc]
  show pairE (InstalledCover28Base.unitZeroExtractor _) s = _
  rw [pairE_unitZero]
  dsimp only
  rw [blkSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 (.block k) with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases blkCurAt P s k st idx.val <;> rfl

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- Block `k`'s cursor at slot `i` at S (with `(β, γ, α)`). -/
noncomputable def blkCurS (k : Fin blocks) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (SlotCursor × (Fp2 × Fp2 × Fp2))) :=
  blkCurOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).blockDigest k
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st i

theorem blkCurS_run (G : QB Lq → Dig) (k : Fin blocks) (cs : JFullSaltedCoins rJ tJ rB tB) (i : ℕ)
    (st : WireRun.RunState Committed) :
    (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
      = (blkCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k
          st i).map fun c => (c, BlkSitesRJ.blkBgaR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
            (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k st) := by
  unfold blkCurS
  rw [blkCurOC_run, dSampleS_eq]
  rfl

theorem blkCurS_bounded (k : Fin blocks) (i : ℕ) (hi : i ≤ 23) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) :
    (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st).Bounded 9368081 := by
  unfold blkCurS
  exact OC.Bounded.mono (blkCurOC_bounded _ _ k _ st i) (blkCurB_le _ k i hi)

include hL20 in
theorem disc_blkCurS (hd : (startMsg cfg.domain).length ≠ 47) (G : QB Lq → Dig) (k : Fin blocks) (i : ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : SlotCursor × (Fp2 × Fp2 × Fp2) => a.1.tr.counter.toNat)
      (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st) := by
  have pins := jFreshPinsS_of cfg v hd
  unfold blkCurS
  exact disc_blkCurOC G cfg.key (le_trans (by norm_num) hL20) _ _ k _ st i (pins.stageLeaf _) (pins.stageNode _)
    (pins.towerKeys _)

theorem blkCurS_key (G : QB Lq → Dig) (k : Fin blocks) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) (a : SlotCursor × (Fp2 × Fp2 × Fp2))
    (h : (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st).run G = some a) :
    a.1.tr.key = st.transcript.key :=
  blkCurOC_key G _ k _ st i a h

/-! ### Block kind 4 -/

/-- The kind-4 anchor: the cursor's transcript. -/
noncomputable def blkC4F (k : Fin blocks) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Unit)) :=
  (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st).bind fun o =>
    .ret (o.map fun a => (a.1.tr, ()))

theorem blkC4_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 4)) (hnz : idx.val < blkU1NzList.length) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (blkC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv k (blkU1NzList[idx.val]).1)
        (fun _ => some (blkU1NzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs (.block k)).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) 4 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hF : ∀ st, (blkC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv k (blkU1NzList[idx.val]).1 cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
        = (blkCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          k st (blkU1NzList[idx.val]).1).map fun c => (c.tr, ()) := fun st => by
    unfold blkC4F
    rw [OC.run_bind, blkCurS_run]
    cases blkCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      k st (blkU1NzList[idx.val]).1 <;> rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs (.block k) (block_mem k),
    pairE_blkC4 _ _ k idx hnz, blkSlotCurR_eq]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases blkCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      k st (blkU1NzList[idx.val]).1 <;> rfl

/-- **Each kind-4 block site has a model meeting `SiteOkS`**, at every block (nonzero-list indices through the cursor
anchor; the others are padding, `SiteNoneJ`; public pins: the domain pin and `cfg.key.isSome`). -/
theorem blkC4SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 4)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      (.block k) 4 idx M := by
  by_cases hnz : idx.val < blkU1NzList.length
  · have hb := blkNz_bound _ (List.getElem_mem hnz)
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (blkC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv k (blkU1NzList[idx.val]).1)
      (fun _ => some (blkU1NzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks (.block k) 4 idx
      (block_mem k) (fun cs G => blkC4_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k idx hnz) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 9368081 + 0) (bS := 31)
      (fun cs x st => OC.Bounded.bind (blkCurS_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv k _
        (le_trans hb.1 (by norm_num)) cs x st) fun _ => QLBase.ret_bounded (I := QB Lq) (O := Dig) _ 0)
      (by norm_num) (fun _ j hj => by cases hj; exact hb.2) (by norm_num)⟩
    · exact disc_omap _ (fun _ => rfl)
        (disc_blkCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G k _ cs _ st)
    · unfold blkC4F at h
      rw [OC.run_bind] at h
      revert h
      generalize hr : (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k (blkU1NzList[idx.val]).1 cs
        (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = o
      cases o with
      | none => intro h; cases h
      | some a =>
        intro h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact blkCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G k _ cs _ st a hr
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (.block k) 4 idx
      (Or.inr (Or.inl ⟨rfl, by rw [blkNz_length] at hnz; omega⟩))

/-! ### Block kind 2 -/

/-- The kind-2 anchor at slot `i`: the cursor, then the slot's draws and `pb-slot`. -/
noncomputable def blkC2F (k : Fin blocks) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k i cs x st) fun a =>
    slotT2OC (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k)
      ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).middle k).endpointLogN) i a.1.tr

theorem blkC2_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 2)) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (blkC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv k idx.val)
        (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs (.block k)).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) 2 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs (.block k) (block_mem k), pairE_blkC2]
  unfold blkC2F
  simp only [obind_run, blkCurS_run, slotT2OC_run, midP]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases blkCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      k st idx.val <;> rfl

/-- **Each kind-2 block site has a model meeting `SiteOkS`**, at every block (public pins: the domain pin and
`cfg.key.isSome`). -/
theorem blkC2SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 2)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      (.block k) 2 idx M := by
  have hi : idx.val < 23 := idx.isLt
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (blkC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv k idx.val)
    (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks (.block k) 2 idx (block_mem k)
    (fun cs G => blkC2_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k idx) (e := 0)
    (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 9368081) (bS := 0) (fun cs x st => ?_)
    (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
  · unfold blkC2F
    exact disc_obind (disc_blkCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G k _ cs _ st)
      fun a _ => disc_slotT2OC G cfg.key (le_trans (by norm_num) hL20) _ _ _
  · unfold blkC2F at h
    rw [obind_run] at h
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [slotT2OC_run] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    exact (RunReadyInv.challengeFp2Vec_key _ _ _).trans
      (blkCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G k _ cs _ st a ha)
  · have h1 := blkCurB_step (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) k idx.val
    have h2 := blkCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) k (idx.val + 1) (by omega)
    have hA : (blkCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv k idx.val cs x st).Bounded
        (blkCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) k idx.val) := by
      unfold blkCurS
      exact blkCurOC_bounded _ _ k _ st idx.val
    unfold blkC2F
    exact OC.Bounded.mono (obind_bounded hA fun a => slotT2OC_bounded _ _ _) (le_trans h1 h2)

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a list; premise: it is the block kind-4 list `blkU1NzList`; conclusion: it has `16`
entries, each at a slot `≤ 19` and draw `≤ 31`, and the block kind-2 count is `23`; failure control: entry `16` does
not exist. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises l := l = blkU1NzList
  honestAccepts l := l.length = 16 ∧ (∀ q ∈ l, q.1 ≤ 19 ∧ q.2 ≤ 31) ∧ (∀ k : Fin blocks, cursorSiteCounts (.block k) 2 = 23) ∧
    l[16]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨blkU1NzList, rfl, blkNz_length, blkNz_bound, fun _ => rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteBlkCurJ
