/-
J8 completeness, the squeeze-freshness premise, part 26 (item 3 of the session-47 brief, IN-C): **the IN-C slot
cursor anchor and the IN-C kind-4 sites**.

The IN-C slot sites read the prover's slot cursor at a slot `i` (`InSitesRJ.inSlotCurR`). By queries (`inCurOC`): the
`A` and `M` trees, the bind and head absorbs from the state's transcript, the head draws, the `H` tree at those draws,
`absorb_root(H)`, then `SiteCurJ.slotCurOC` from the head's slot start; it returns the cursor and the head draws.
* **`inCurOC_run`**: at every instance `P0` and oracle, the cursor at `instG P0 G` (`inCurAt`, the state-level body of
  `inSlotCurR`: `inSlotCurR_eq`) with the head's draws;
* **`disc_inCurOC`** (exact absorbs and draws, free trees), `inCurOC_key` (`SiteCurJ.proveSlotCursor_key`),
  `inCurOC_bounded`, and at J **`inCurB_le`** (within the IN-C stage budget, `≤ 104,952`, for every slot `≤ 4`);
* the kind-4 sites (`incNzList`, eight entries: slot `1` draws `12..16`, slot `2` draws `17..19`): the cursor's
  transcript, then `p.2` draws; bad set `{0}` (no oracle). **`inC4SiteOk`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the kind-4 list has `8` entries, every slot `≤ 4`; failure control: entry
`8` does not exist.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteCurJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInHeadJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteNoneJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteInCurJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield (incNzList)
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
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incShape incHeadOps rootAbsOps jIncSlotHead_eq headP)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (rootOf_mask)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt proveSlotCursor unitZeroExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC disc_bind_free disc_mono_e discX_bindT discX_bind_free
  discX_ret discX_jOpsOC discX_jcChVecOC)
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_post loopSq)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteCurJ (slotCurOC slotCurOC_run discX_slotCurOC slotCurOC_bounded
  proveSlotCursor_key)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

/-! ## 1. The cursor at the state -/

section At

variable (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)

/-- The IN-C slot head at the state (rule `lrV2`). -/
noncomputable def inHeadAt : EndpointSlotHead :=
  jIncSlotHead P.H (inInstanceVR lrV2 P) ((cfgAlgsRC lrV2 P).inRoots s) (inEnteredState P st).transcript

/-- **The IN-C slot cursor at slot `i` at the state** (the body of `InSitesRJ.inSlotCurR`). -/
noncomputable def inCurAt (i : ℕ) : Option SlotCursor :=
  proveSlotCursor P.H ((inInstanceVR lrV2 P).bp (incCtx (inInstanceVR lrV2 P).pub (inHeadAt P s st).draws))
    (incElog (inInstanceVR lrV2 P).pub (inInstanceVR lrV2 P).geo.bLogN) jIncSel
    ((cfgAlgsRC lrV2 P).inSlot s (inHeadAt P s st).draws) (inEnteredState P st).owner.sourceSeal.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero i 0 (InSitesRJ.inSlotStartR lrV2 P s st)

theorem inSlotCurR_eq (t0 : Tr) (i : ℕ) :
    InSitesRJ.inSlotCurR lrV2 P s t0 i = (traceStateAtRC lrV2 P s t0 .inC).bind fun st => inCurAt P s st i := rfl

end At

/-! ## 2. The cursor by queries -/

section Model

variable {L : ℕ}

theorem discX_bindV {α β : Type} {k : Option Dig} {G : QB L → Dig} {n d1 d2 : ℕ} {c : α → ℕ} {cB : β → Option ℕ}
    {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} (hA : DiscX k G n d1 (fun a => some (c a)) A)
    (hf : ∀ a, DiscX k G (c a) d2 cB (f a)) : DiscX k G n (d1 + d2) cB (A.bind f) :=
  discX_bindT hA (hf _)

theorem discX_bind_freeV {α β : Type} {k : Option Dig} {G : QB L → Dig} {n d : ℕ} {cB : β → Option ℕ}
    {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} (hA : ∀ m, FreshLogJ.LogBelow k m G A)
    (hf : ∀ a, DiscX k G n d cB (f a)) : DiscX k G n d cB (A.bind f) :=
  discX_bind_free hA (hf _)

theorem discX_slotCurOC' (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) (i s : ℕ) (cur : SlotCursor) {n : ℕ}
    (hn : cur.tr.counter.toNat = n) :
    DiscX k G n (loopSq P elog i s) (oC fun c : SlotCursor => c.tr.counter.toNat)
      (slotCurOC P elog sel D prepared stage beta gamma alpha i s cur) :=
  hn ▸ discX_slotCurOC P elog sel D prepared stage beta gamma alpha G k h47 i s cur

theorem run_retL {α : Type} (a : α) (G : QB L → Dig) : (OC.ret a : OC (QB L) Dig α).run G = a := rfl

theorem algIn_withH (C : NativeConfig) (h : HIn → Dig) :
    (algorithmsR lrV2 { C with H := h } shdP_U shdP_hbij).input = C.input := rfl

theorem algSlot_withH (C : NativeConfig) (h : HIn → Dig) :
    (algorithmsR lrV2 { C with H := h } shdP_U shdP_hbij).inSlot = (algorithmsR lrV2 C shdP_U shdP_hbij).inSlot := rfl

theorem incShape_withH (C : NativeConfig) (h : HIn → Dig) : incShape { C with H := h } = incShape C := rfl

/-- The IN-C slot cursor from a slot start, at the head draws `d` (a plain argument, so runs rewrite under it). -/
noncomputable def inLoopOC (C : NativeConfig) (s : NativeSample) (prep : PreparedPairSource) (d : List Fp2) (i : ℕ)
    (cur : SlotCursor) : OC (QB L) Dig (Option SlotCursor) :=
  slotCurOC (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
    ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s d) prep .inC Fp2.zero Fp2.zero Fp2.zero i 0 cur

theorem inLoopOC_run (G : QB L → Dig) (C : NativeConfig) (s : NativeSample) (prep : PreparedPairSource)
    (d : List Fp2) (i : ℕ) (cur : SlotCursor) :
    (inLoopOC C s prep d i cur).run G
      = proveSlotCursor (liftH G) (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
        ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s d) prep .inC Fp2.zero Fp2.zero Fp2.zero i 0 cur :=
  slotCurOC_run _ _ _ _ _ _ _ _ _ G i 0 cur

/-- **The IN-C slot cursor at slot `i` by queries**, with the head's draws (irreducible). -/
@[irreducible] noncomputable def inCurOC (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample)
    (st : WireRun.RunState Committed) (i : ℕ) : OC (QB L) Dig (Option (SlotCursor × List Fp2)) :=
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (incShape C).depth s.input.a).bind fun lvA =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)).bind fun lvM =>
  (jOpsOC st.transcript (jBindOps (sd st.binding) st.owner.sourceSeal.root ++
    incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).bind fun t1 =>
  (jcChVecOC t1 (incHeadDraws C.input.pub)).bind fun p =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (incShape C).depth (s.input.h p.1)).bind fun lvH =>
  (jOpsOC p.2 (rootAbsOps labH ((readRoot lvH).getD zeroDig) C.input.lay.hRows C.input.lay.logN)).bind fun tH =>
  (inLoopOC C s st.owner.sourceSeal.prepared p.1 i (slotStart ⟨(readRoot lvA).getD zeroDig, (readRoot lvM).getD zeroDig, (readRoot lvH).getD zeroDig,
      p.1, tH⟩ st.owner.pairs st.joint.census)).bind fun o => .ret (o.map fun c => (c, p.1))

theorem inCurOC_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) :
    (inCurOC (shieldConfigR lrV2 P0) P0.statementDigest s st i).run G
      = (inCurAt (instG P0 G) s st i).map fun c => (c, (inHeadAt (instG P0 G) s st).draws) := by
  unfold inCurOC
  simp only [OC.run_bind, tableTree_root, Option.getD_some, jOpsOC_run, run_retL, jcChVecOC_run, inLoopOC_run]
  rw [rootOf_mask, runOps_append, ← jBindRootC_ops]
  unfold inCurAt inHeadAt InSitesRJ.inSlotStartR inInstanceVR cfgAlgsRC
  dsimp only
  rw [shieldConfigR_withH lrV2 P0 (liftH G),
    (QLInC.algorithmsR_inc (lr := lrV2) shdP_U shdP_hbij _ s).2.1, jIncSlotHead_eq]
  dsimp only [QLInC.incRoots, inEnteredState, headP, algIn_withH, algSlot_withH, incShape_withH]

variable (G : QB L → Dig) (kk : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The cursor model is disciplined from the state's counter** (exact absorbs, draws and slot steps; free trees). -/
theorem disc_inCurOC (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed) (i : ℕ)
    (hl : C.stageTag.leaf ≠ kk) (hn : C.stageTag.node ≠ kk) :
    Disc kk G (tcS st) 0 (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat) (inCurOC C sd s st i) := by
  unfold inCurOC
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
  unfold inLoopOC
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 st.transcript _).disc) fun t1 => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun p : List Fp2 × Tr => p.2.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jcChVecOC G kk h47 _ _).disc) fun p => ?_
  refine FreshBlkJ.disc_bind_freeV (fun m => logBelow_tableTreeOC G _ hl hn _ _) fun lvH => ?_
  refine FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0) (c := fun t : Tr => t.counter.toNat)
    (disc_mono_e (Nat.zero_le _) (discX_jOpsOC G kk h47 _ _).disc) fun tH => ?_
  exact disc_mono_e (Nat.zero_le _) (hpost _ _ _ _ (discX_slotCurOC' _ _ _ _ _ _ _ _ _ G kk h47 i 0 _ rfl)).disc


/-- **The cursor keeps the state's key.** -/
theorem inCurOC_key (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) (i : ℕ)
    (a : SlotCursor × List Fp2) (h : (inCurOC (shieldConfigR lrV2 P0) P0.statementDigest s st i).run G = some a) :
    a.1.tr.key = st.transcript.key := by
  rw [inCurOC_run] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  refine (proveSlotCursor_key _ _ _ _ _ _ _ _ _ _ i 0 _ c hc).trans ?_
  unfold InSitesRJ.inSlotStartR
  dsimp only
  rw [jIncSlotHead_eq]
  dsimp only [slotStart, headP]
  rw [CommitTotal.runOps_key, RunReadyInv.challengeFp2Vec_key, CommitTotal.runOps_key]
  show (jBindRootC _ _ _ _ st.transcript).key = _
  rw [jBindRootC_ops]
  exact CommitTotal.runOps_key _ _ _

/-- The cursor model's budget at slot `i` (trees, `8` absorbs, the head draws, `absorb_root(H)`, `i` slots). -/
def inCurB (C : NativeConfig) (i : ℕ) : ℕ :=
  (2 ^ (incShape C).depth * 1 + 2 ^ (incShape C).depth) + ((2 ^ 12 * 1 + 2 ^ 12) + (8 +
    (incHeadDraws C.input.pub + ((2 ^ (incShape C).depth * 1 + 2 ^ (incShape C).depth) + (3 +
    (loopB (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN) i 0 + 0))))))

theorem inCurOC_bounded (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) : (inCurOC (L := L) C sd s st i).Bounded (inCurB C i) := by
  unfold inCurOC inCurB
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ _ _) fun lvA => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 8 (by simp [jBindOps, incHeadOps, jIncFrameOps, rootAbsOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded _ _ _ _) fun lvH => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [rootAbsOps])) fun tH => ?_
  unfold inLoopOC
  refine OC.Bounded.bind (OC.Bounded.mono (slotCurOC_bounded _ _ _ _ _ _ _ _ _ i 0 _)
    (le_of_eq (QLStageB.loopB_bp C.input _ _ (incCtx C.input.pub []) i 0))) fun o =>
      QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

/-- The cursor model's budget is monotone in the slot count. -/
theorem loopB_mono (P : BlockParams) (elog : ℕ → ℕ) : ∀ (i n s : ℕ), i ≤ n → loopB P elog i s ≤ loopB P elog n s
  | 0, _, _, _ => Nat.zero_le _
  | i + 1, 0, _, h => absurd h (by omega)
  | i + 1, n + 1, s, h => by
    simp only [loopB]
    have := loopB_mono P elog i n (s + 1) (by omega)
    omega

theorem inNs (P : ShieldInstance) : (shieldConfigR lrV2 P).input.lay.ns = 4 := rfl

/-- **At J the cursor model fits the IN-C stage budget** at every slot `≤ 4`. -/
theorem inCurB_le (P : ShieldInstance) (i : ℕ) (hi : i ≤ 4) : inCurB (shieldConfigR lrV2 P) i ≤ 104954 := by
  have hS := SiteStateJ.incSB_shield P
  have hm := loopB_mono ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub []))
    (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN) i
    (shieldConfigR lrV2 P).input.lay.ns 0 (by rw [inNs]; exact hi)
  unfold inCurB
  unfold QLStageB.incSB at hS
  generalize 2 ^ (incShape (shieldConfigR lrV2 P)).depth = a at hS ⊢
  generalize loopB ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub []))
    (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN) i 0 = b at hm ⊢
  omega

/-- A pure map of an optional result keeps the (lower) discipline when the new counter is the old one. -/
theorem disc_omap {α β : Type} {k : Option Dig} {G : QB L → Dig} {n e : ℕ} {c : α → ℕ} {c' : β → ℕ}
    {A : OC (QB L) Dig (Option α)} (f : α → β) (hf : ∀ a, c' (f a) = c a) (h : Disc k G n e (oC c) A) :
    Disc k G n e (oC c') (A.bind fun o => .ret (o.map f)) := by
  intro m hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  have hq : (OC.queries G (OC.ret ((A.run G).map f) : OC (QB L) Dig (Option β))).length = 0 := rfl
  rw [hq] at hw ⊢
  have hm' : oC c (A.run G) = some m := by
    revert hm
    cases A.run G with
    | none => intro hm; cases hm
    | some a => intro hm; change some (c' (f a)) = some m at hm; rw [hf] at hm; exact hm
  obtain ⟨h1, h2, h3⟩ := h m hm' (by omega)
  exact ⟨h1, by omega, FreshLogJ.logBelow_bind h3 (FreshLogJ.logBelow_ret _)⟩

end Model

/-! ## 3. The kind-4 sites at S -/

theorem pairE_unitZero (f : NativeSample → Option Tr) (s : NativeSample) :
    pairE (unitZeroExtractor f) s = (f s).map fun tr => (tr, badDigs ({0} : Finset shdP_K)) := by
  unfold pairE
  cases h : f s <;> simp [unitZeroExtractor, h]

theorem incNz_bound : ∀ q ∈ incNzList, q.1 ≤ 4 ∧ q.2 ≤ 19 := by decide

theorem incNz_length : incNzList.length = 8 := by decide

/-- **The kind-4 IN-C site's pair** (a nonzero-list index) is a map of the cursor at its slot. -/
theorem pairE_inC4 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 4)) (hnz : idx.val < incNzList.length)
    (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 4 idx) s
      = (InSitesRJ.inSlotCurR lrV2 P s t0 (incNzList[idx.val]).1).map fun cur =>
        (drawTrAt P.H cur.tr (incNzList[idx.val]).2, badDigs ({0} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .inC 4 idx.val = none := rfl
  show pairE (InCollRJ.inSiteCR lrV2 P t0 4 idx) s = _
  unfold InCollRJ.inSiteCR
  rw [hc]
  simp only [InSitesRJ.inCSiteExtractorR]
  rw [dif_pos hnz, pairE_unitZero]
  cases InSitesRJ.inSlotCurR lrV2 P s t0 (incNzList[idx.val]).1 <;> rfl

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The IN-C cursor at slot `i` at S (with the head draws). -/
noncomputable def inCurS (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (SlotCursor × List Fp2)) :=
  inCurOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).statementDigest
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st i

theorem inCurS_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (i : ℕ) (st : WireRun.RunState Committed) :
    (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
      = (inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st
          i).map fun c => (c, (inHeadAt (dInstS Lq hL20 R cfg tok v G cs)
            (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st).draws) := by
  unfold inCurS
  rw [inCurOC_run, dSampleS_eq]
  rfl

theorem inCurS_bounded (i : ℕ) (hi : i ≤ 4) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) :
    (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).Bounded 104954 := by
  unfold inCurS
  exact OC.Bounded.mono (inCurOC_bounded _ _ _ st i) (inCurB_le _ i hi)

include hL20 in
theorem disc_inCurS (hd : (startMsg cfg.domain).length ≠ 47) (G : QB Lq → Dig) (i : ℕ)
    (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : SlotCursor × List Fp2 => a.1.tr.counter.toNat)
      (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) := by
  have pins := jFreshPinsS_of cfg v hd
  unfold inCurS
  exact disc_inCurOC G cfg.key (le_trans (by norm_num) hL20) _ _ _ st i (pins.stageLeaf _) (pins.stageNode _)

theorem inCurS_key (G : QB Lq → Dig) (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) (a : SlotCursor × List Fp2)
    (h : (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).run G = some a) :
    a.1.tr.key = st.transcript.key :=
  inCurOC_key G _ _ st i a h

/-- The kind-4 anchor: the cursor's transcript. -/
noncomputable def inC4F (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st).bind fun o => .ret (o.map fun a => (a.1.tr, ()))

theorem inC4_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .inC 4))
    (hnz : idx.val < incNzList.length) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (inC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (incNzList[idx.val]).1)
        (fun _ => some (incNzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs .inC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC 4 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hF : ∀ st, (inC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (incNzList[idx.val]).1 cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G
        = (inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          st (incNzList[idx.val]).1).map fun c => (c.tr, ()) := fun st => by
    unfold inC4F
    rw [OC.run_bind, inCurS_run]
    cases inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (incNzList[idx.val]).1 <;> rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .inC (by decide), pairE_inC4 _ _ idx hnz,
    inSlotCurR_eq]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (incNzList[idx.val]).1 <;> rfl

/-- **Each kind-4 IN-C site has a model meeting `SiteOkS`** (nonzero-list indices through the cursor anchor; the
others are padding, `SiteNoneJ`). -/
theorem inC4SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 4)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .inC 4 idx M := by
  by_cases hnz : idx.val < incNzList.length
  · have hb := incNz_bound _ (List.getElem_mem hnz)
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (inC4F Lq R hR hWeights hIn hOut cfg dBase tok v hv (incNzList[idx.val]).1)
      (fun _ => some (incNzList[idx.val]).2) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks .inC 4 idx (by decide)
      (fun cs G => inC4_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx hnz) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 104954 + 0) (bS := 19)
      (fun cs x st => OC.Bounded.bind (inCurS_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv _ hb.1 cs x st)
        fun _ => QLBase.ret_bounded (I := QB Lq) (O := Dig) _ 0)
      (by norm_num) (fun _ j hj => by cases hj; exact hb.2) (by norm_num)⟩
    · exact disc_omap _ (fun _ => rfl) (disc_inCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
    · unfold inC4F at h
      rw [OC.run_bind] at h
      revert h
      generalize hr : (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv (incNzList[idx.val]).1 cs
        (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = o
      cases o with
      | none => intro h; cases h
      | some a =>
        intro h
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact inCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a hr
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .inC 4 idx
      (Or.inr (Or.inr ⟨rfl, by rw [incNz_length] at hnz; omega⟩))

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a list; premise: it is the IN-C kind-4 list `incNzList`; conclusion: it has `8` entries,
each at a slot `≤ 4` and draw `≤ 19`; failure control: entry `8` does not exist. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises l := l = incNzList
  honestAccepts l := l.length = 8 ∧ (∀ q ∈ l, q.1 ≤ 4 ∧ q.2 ≤ 19) ∧ l[8]? = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨incNzList, rfl, incNz_length, incNz_bound, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteInCurJ
