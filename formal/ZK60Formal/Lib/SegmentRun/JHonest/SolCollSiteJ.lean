/-
Collision prefixes at the deployed salted instance. The model reads only
through its named round and carries the earlier value as its singleton bad set.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SolCollCoreJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteSumIOJ
import ZK60Formal.Lib.SegmentRun.JHonest.SolCollCoverJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SolCollSiteJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_obind disc_mono_e)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ (inCurAt inHeadAt inSlotCurR_eq inCurS inCurS_run inCurS_key disc_inCurS
  inCurB inCurOC_bounded inCurB_le)
open ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ (loopB_snoc)
open ZK60.Lib.SegmentRun.JHonest.SiteOutCurJ (outCurAt outHeadAt outSlotCurR_eq outCurS outCurS_run outCurS_key
  disc_outCurS outCurB outCurOC_bounded outCurB_le)
open ZK60.Lib.SegmentRun.JHonest.SiteSumJ (scSiteAt scSiteOC scSiteOC_run scSiteOC_bounded disc_scSiteOC
  scSiteOC_key pairE_unitDeg)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

open ZK60.Lib.SegmentRun.JHonest.SolCollCoreJ
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (CollSpec)
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor)
open ZK60.Lib.SegmentRun.JHonest.SiteSumIOJ (inCurB_step3 outCurB_step3 jStPB_ctx)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

/-- The singleton bad set contains exactly the earlier value. -/
noncomputable def collisionBad (a : Fp2) (_ : List Fp2) : Finset Dig := badDigs ({a.toK shdP_U} : Finset shdP_K)

theorem pairE_coll (f : NativeSample → Option (Tr × Fp2)) (s : NativeSample) :
    pairE (collExtractor f) s = (f s).map fun a => (a.1, collisionBad a.2 []) := by
  unfold pairE collExtractor
  dsimp only
  cases f s <;> rfl

/-- The prefix at a reached IN-C cursor, with its earlier collision value. -/
noncomputable def inBody (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (c : CollSpec) : Option (Tr × Fp2) := do
  let cur ← inCurAt P s st c.jb
  let vi := inInstanceVR lrV2 P
  let d := (inHeadAt P s st).draws
  let bp := atLog (vi.bp (incCtx vi.pub d)) (incElog vi.pub vi.geo.bLogN c.jb)
  (scSiteAt P.H bp (prefixData bp ((cfgAlgsRC lrV2 P).inSlot s d c.jb) (jIncSel c.jb) cur)
    c.jb (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr c.kb).map fun t => (t, c.val cur.recs)

/-- The prefix at a reached OUT-C cursor, with its earlier collision value. -/
noncomputable def outBody (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (c : CollSpec) : Option (Tr × Fp2) := do
  let cur ← outCurAt P s st c.jb
  let vo := outInstanceVR lrV2 P
  let d := (outHeadAt P s st).draws
  let bp := atLog vo.bp vo.bp.endpointLogN
  (scSiteAt P.H bp (prefixData bp ((cfgAlgsRC lrV2 P).outSlot s c.jb) (jOutcSel c.jb) cur)
    c.jb (histOf (OutcV.bga d).1 (OutcV.bga d).2.1 (OutcV.bga d).2.2 cur.recs)
    cur.acc cur.tr c.kb).map fun t => (t, c.val cur.recs)

theorem inBody_eq_prefix (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (c : CollSpec) :
    inBody P s st c = prefixAt P.H ((inInstanceVR lrV2 P).bp (incCtx (inInstanceVR lrV2 P).pub (InCollRJ.inHeadR lrV2 P s st).draws))
      (incElog (inInstanceVR lrV2 P).pub (inInstanceVR lrV2 P).geo.bLogN) jIncSel
      ((cfgAlgsRC lrV2 P).inSlot s (InCollRJ.inHeadR lrV2 P s st).draws) st.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero c (InSitesRJ.inSlotStartR lrV2 P s st) := by
  dsimp only [inBody, prefixAt, inCurAt, inHeadAt, InCollRJ.inHeadR, inEnteredState]

theorem inPrefix_body (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (c : CollSpec)
    (hkey : t0.key.isSome = true) (hcoins : CommitTotal.JointCoinsOk s) :
    inPrefixAtR lrV2 P t0 (some c) s =
      (traceStateAtRC lrV2 P s t0 .inC).bind fun st => inBody P s st c := by
  unfold inPrefixAtR
  dsimp only
  apply Option.bind_congr
  intro st hst
  have hp := named_state_prepared lrV2 P s t0 .inC st hkey hcoins hst
  rw [inBody_eq_prefix]
  exact congrArg (fun prep => prefixAt P.H ((inInstanceVR lrV2 P).bp (incCtx (inInstanceVR lrV2 P).pub (InCollRJ.inHeadR lrV2 P s st).draws))
      (incElog (inInstanceVR lrV2 P).pub (inInstanceVR lrV2 P).geo.bLogN) jIncSel
      ((cfgAlgsRC lrV2 P).inSlot s (InCollRJ.inHeadR lrV2 P s st).draws) prep .inC Fp2.zero Fp2.zero Fp2.zero c (InSitesRJ.inSlotStartR lrV2 P s st)) hp.symm

theorem outBody_eq_prefix (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (c : CollSpec) :
    outBody P s st c = prefixAt P.H (outInstanceVR lrV2 P).bp (fun _ => (outInstanceVR lrV2 P).bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lrV2 P).outSlot s) st.owner.sourceSeal.prepared .outC (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).1
      (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).2.1
      (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).2.2 c
      (OwnedSchedule.slotStart (OutCollRJ.outHeadR lrV2 P s st) st.owner.pairs st.joint.census) := by
  dsimp only [outBody, prefixAt, outCurAt, outHeadAt, OutCollRJ.outHeadR, inEnteredState]

theorem outPrefix_body (P : ShieldInstance) (s : NativeSample) (t0 : Tr) (c : CollSpec)
    (hkey : t0.key.isSome = true) (hcoins : CommitTotal.JointCoinsOk s) :
    outPrefixAtR lrV2 P t0 (some c) s =
      (traceStateAtRC lrV2 P s t0 .outC).bind fun st => outBody P s st c := by
  unfold outPrefixAtR
  dsimp only
  apply Option.bind_congr
  intro st hst
  have hp := named_state_prepared lrV2 P s t0 .outC st hkey hcoins hst
  rw [outBody_eq_prefix]
  exact congrArg (fun prep => prefixAt P.H (outInstanceVR lrV2 P).bp (fun _ => (outInstanceVR lrV2 P).bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lrV2 P).outSlot s) prep .outC (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).1
      (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).2.1
      (OutcV.bga (OutCollRJ.outHeadR lrV2 P s st).draws).2.2 c
      (OwnedSchedule.slotStart (OutCollRJ.outHeadR lrV2 P s st) st.owner.pairs st.joint.census)) hp.symm

theorem prefixRound_key {L : ℕ} (G : QB L → Dig) (Q : BlockParams) (D : SlotData Q)
    (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) (value : Fp2) (tr : Tr) (v : Fp2)
    (h : (prefixRoundOC Q D s hist acc t n value).run G = some (tr, v)) : tr.key = t.key := by
  unfold prefixRoundOC at h
  rw [OC.run_bind] at h
  change ((scSiteOC Q D s hist acc t n).run G).map (fun a => (a.1, value)) = some (tr, v) at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨heT, _⟩ := Prod.mk.inj he
  rw [← heT]
  exact scSiteOC_key G Q D s hist acc t n a.1 a.2 ha


theorem prefixSite_noncollision (lr : LeafRuleExec.LeafRule) (P : ShieldInstance) (t0 : Tr)
    (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hn : CollFireJ.collSlot c kind idx.val = none) :
    prefixSiteCR lr P t0 c kind idx = SealedCoverRJ.siteCR lr P t0 c kind idx := by
  cases c with
  | inC => change inPrefixSiteR _ _ _ _ _ = InCollRJ.inSiteCR _ _ _ _ _
           unfold inPrefixSiteR InCollRJ.inSiteCR
           rw [hn]
  | outC => change outPrefixSiteR _ _ _ _ _ = OutCollRJ.outSiteCR _ _ _ _ _
            unfold outPrefixSiteR OutCollRJ.outSiteCR
            rw [hn]
  | block k => rfl
  | done => exact absurd idx.isLt (by simp [cursorSiteCounts])

theorem lookup_of_getD {α : Type} (l : List (Option α)) (q : ℕ) (a : α)
    (h : l.getD q none = some a) : l[q]? = some (some a) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases ht : l[q]? with
  | none => simp only [ht, Option.getD_none] at h; cases h
  | some o =>
    simp only [ht, Option.getD_some] at h
    simp only [h]

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-! The four freshness obligations for the corrected family. -/
def SiteOkPrefixS (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (M : JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig))) : Prop :=
  (∀ cs G, (M cs).run G = pairE (prefixSiteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)) ∧
  (∀ cs (G : QB Lq → Dig), Disc cfg.key G 0 0 (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (M cs)) ∧
  (∀ cs G tr B, (M cs).run G = some (tr, B) → tr.key = cfg.key) ∧
  (∀ cs (G : QB Lq → Dig), (OC.queries G (M cs)).length < 2 ^ 64)

theorem siteOkPrefix_noneS (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hnone : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig),
      pairE (prefixSiteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) = none) :
    SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx
      (fun (_ : JFullSaltedCoins rJ tJ rB tB) => noneS Lq) :=
  ⟨fun cs G => (hnone cs G).symm, fun _ G => disc_noneS Lq G cfg.key, fun _ G tr B h => noneS_key Lq G cfg.key tr B h,
    fun _ G => noneS_budget Lq G⟩

/-- Existing models apply unchanged outside the collision indices. -/
theorem siteOkPrefix_noncollision (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hn : CollFireJ.collSlot c kind idx.val = none)
    (M : JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig)))
    (h : SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx M) :
    SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx M := by
  unfold SiteOkPrefixS SiteOkS at *
  simpa only [prefixSite_noncollision lrV2 _ _ c kind idx hn] using h

theorem siteOkPrefix_siteS {Y : Type}
    (F : JFullSaltedCoins rJ tJ rB tB → Dig → WireRun.RunState Committed → OC (QB Lq) Dig (Option (Tr × Y)))
    (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (hks : cfg.key.isSome = true) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hc : c ∈ orderedCursors)
    (hrun : ∀ cs G, (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c).run G
      = pairE (prefixSiteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    {e : ℕ}
    (hF : ∀ cs (G : QB Lq → Dig) st, traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c = some st →
      Disc cfg.key G (tcS st) e (oC fun a : Tr × Y => a.1.counter.toNat)
        (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st))
    (hFk : ∀ cs (G : QB Lq → Dig) st t y, (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = some (t, y) →
      t.key = st.transcript.key)
    {bF bS : ℕ} (hFb : ∀ cs x st, (F cs x st).Bounded bF) (hbF : bF < 2 ^ 40)
    (hs : ∀ y j, step y = some j → j ≤ bS) (hbS : bS < 2 ^ 40) :
    SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx
      (fun cs => siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c) :=
  ⟨hrun, fun cs G => disc_mono_e (Nat.zero_le _)
      (disc_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g G hd cs c hc (hF cs G)),
    fun cs G tr B h => siteS_key Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g hks G cs c hc (hFk cs G)
      tr B h,
    fun cs G => siteS_budget Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g hFb hbF hs hbS G cs c⟩

/-- IN-C's collision anchor: the prior cursor, then only the named round. -/
noncomputable def inF (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Fp2)) :=
  obind (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv c.jb cs x st) fun a =>
    let C := shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))
    let sm := sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)
    let bp := atLog (C.input.bp (incCtx C.input.pub a.2)) (incElog C.input.pub C.input.geo.bLogN c.jb)
    prefixRoundOC bp (prefixData bp ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sm a.2 c.jb) (jIncSel c.jb) a.1)
      c.jb (histOf Fp2.zero Fp2.zero Fp2.zero a.1.recs) a.1.acc a.1.tr c.kb (c.val a.1.recs)

/-- OUT-C's collision anchor: the prior cursor, then only the named round. -/
noncomputable def outF (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Fp2)) :=
  obind (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv c.jb cs x st) fun a =>
    let C := shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))
    let sm := sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)
    let bp := atLog C.output.bp C.output.bp.endpointLogN
    prefixRoundOC bp (prefixData bp ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sm c.jb) (jOutcSel c.jb) a.1)
      c.jb (histOf (OutcV.bga a.2).1 (OutcV.bga a.2).2.1 (OutcV.bga a.2).2.2 a.1.recs)
      a.1.acc a.1.tr c.kb (c.val a.1.recs)

theorem inF_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (st : WireRun.RunState Committed)
    (c : CollSpec) :
    (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G =
      inBody (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c := by
  unfold inF
  rw [obind_run, inCurS_run]
  unfold inBody
  cases inCurAt (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c.jb with
  | none => rfl
  | some cur =>
    simp only [Option.map_some, Option.bind_some]
    rw [prefixRoundOC_run, dSampleS_eq]
    rfl

theorem outF_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (st : WireRun.RunState Committed)
    (c : CollSpec) :
    (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G =
      outBody (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c := by
  unfold outF
  rw [obind_run, outCurS_run]
  unfold outBody
  cases outCurAt (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c.jb with
  | none => rfl
  | some cur =>
    simp only [Option.map_some, Option.bind_some]
    rw [prefixRoundOC_run, dSampleS_eq]
    rfl

include hL20 in
theorem inF_disc (hd : (startMsg cfg.domain).length ≠ 47) (G : QB Lq → Dig)
    (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : Tr × Fp2 => a.1.counter.toNat)
      (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st) := by
  unfold inF
  exact disc_obind (disc_inCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G c.jb cs x st)
    fun a _ => prefixRoundOC_disc G cfg.key (le_trans (by norm_num) hL20) _ _ _ _ _ _ _ _

theorem inF_key (G : QB Lq → Dig) (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) (t : Tr) (value : Fp2)
    (h : (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st).run G = some (t, value)) :
    t.key = st.transcript.key := by
  unfold inF at h
  rw [obind_run] at h
  obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (prefixRound_key G _ _ _ _ _ _ _ _ t value h2).trans
    (inCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G c.jb cs x st a ha)


theorem inF_bounded (c : CollSpec) (hc : c.jb < 4) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) :
    (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st).Bounded 104954 := by
  have hA : (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv c.jb cs x st).Bounded
      (inCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) c.jb) := by
    unfold inCurS
    exact inCurOC_bounded _ _ _ st _
  have h2 := inCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (c.jb + 1) (by omega)
  unfold inF
  exact OC.Bounded.mono (obind_bounded hA fun a => OC.Bounded.mono (prefixRoundOC_bounded _ _ _ _ _ _ _ _)
    (le_of_eq (jStPB_ctx _ a.2 _))) (le_trans (inCurB_step3 _ [] _) h2)

include hL20 in
theorem outF_disc (hd : (startMsg cfg.domain).length ≠ 47) (G : QB Lq → Dig)
    (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    Disc cfg.key G (tcS st) 0 (oC fun a : Tr × Fp2 => a.1.counter.toNat)
      (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st) := by
  unfold outF
  exact disc_obind (disc_outCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G c.jb cs x st)
    fun a _ => prefixRoundOC_disc G cfg.key (le_trans (by norm_num) hL20) _ _ _ _ _ _ _ _

theorem outF_key (G : QB Lq → Dig) (c : CollSpec) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) (t : Tr) (value : Fp2)
    (h : (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st).run G = some (t, value)) :
    t.key = st.transcript.key := by
  unfold outF at h
  rw [obind_run] at h
  obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (prefixRound_key G _ _ _ _ _ _ _ _ t value h2).trans
    (outCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G c.jb cs x st a ha)


theorem outF_bounded (c : CollSpec) (hc : c.jb < 8) (cs : JFullSaltedCoins rJ tJ rB tB)
    (x : Dig) (st : WireRun.RunState Committed) :
    (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c cs x st).Bounded 822928 := by
  have hA : (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv c.jb cs x st).Bounded
      (outCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) c.jb) := by
    unfold outCurS
    exact outCurOC_bounded _ _ st _
  have h2 := outCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (c.jb + 1) (by omega)
  unfold outF
  exact OC.Bounded.mono (obind_bounded hA fun a => prefixRoundOC_bounded _ _ _ _ _ _ _ _)
    (le_trans (outCurB_step3 _ _) h2)

theorem inCollision_run (hks : cfg.key.isSome = true) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : CollSpec) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c) (fun _ => some 0) collisionBad cs .inC).run G =
    pairE (collExtractor (inPrefixAtR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (some c)))
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hk : (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)).key.isSome = true := by
    rw [SampleSJ.dT0R_key]; exact hks
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .inC (by decide),
    pairE_coll, inPrefix_body _ _ _ c hk
      (SampleSJ.dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some, inF_run]
    cases inBody (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c <;> rfl

theorem inCollisionSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) (b : Bool) (q : ℕ)
    (hcoll : CollFireJ.collSlot .inC kind idx.val = some (b, q))
    (c : CollSpec) (hc : c.jb < 4) (hspec : CollSiteJ.specIn.getD q none = some c) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .inC kind idx M := by
  refine ⟨_, siteOkPrefix_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (inF Lq R hR hWeights hIn hOut cfg dBase tok v hv c) (fun _ => some 0) collisionBad hd hks
    .inC kind idx (by decide) (fun cs G => ?_) (e := 0) (fun cs G st _ => ?_)
    (fun cs G st t y h => ?_) (bF := 104954) (bS := 0) (fun cs x st => ?_)
    (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
  · change _ = pairE (inPrefixSiteR lrV2 _ _ kind idx) _
    unfold inPrefixSiteR
    simp only [hcoll, hspec]
    exact inCollision_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hks G cs c
  · exact inF_disc Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G c cs _ st
  · exact inF_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G c cs _ st t y h
  · exact inF_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv c hc cs x st

theorem outCollision_run (hks : cfg.key.isSome = true) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : CollSpec) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c) (fun _ => some 0) collisionBad cs .outC).run G =
    pairE (collExtractor (outPrefixAtR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (some c)))
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hk : (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)).key.isSome = true := by
    rw [SampleSJ.dT0R_key]; exact hks
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .outC (by decide),
    pairE_coll, outPrefix_body _ _ _ c hk
      (SampleSJ.dSampleS_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some, outF_run]
    cases outBody (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st c <;> rfl

theorem outCollisionSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) (b : Bool) (q : ℕ)
    (hcoll : CollFireJ.collSlot .outC kind idx.val = some (b, q))
    (c : CollSpec) (hc : c.jb < 8) (hspec : CollSiteJ.specOut.getD q none = some c) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .outC kind idx M := by
  refine ⟨_, siteOkPrefix_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (outF Lq R hR hWeights hIn hOut cfg dBase tok v hv c) (fun _ => some 0) collisionBad hd hks
    .outC kind idx (by decide) (fun cs G => ?_) (e := 0) (fun cs G st _ => ?_)
    (fun cs G st t y h => ?_) (bF := 822928) (bS := 0) (fun cs x st => ?_)
    (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
  · change _ = pairE (outPrefixSiteR lrV2 _ _ kind idx) _
    unfold outPrefixSiteR
    simp only [hcoll, hspec]
    exact outCollision_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hks G cs c
  · exact outF_disc Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G c cs _ st
  · exact outF_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G c cs _ st t y h
  · exact outF_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv c hc cs x st

/-- Every designated INC collision index has a fresh prefix model. -/
theorem inCollisionSites (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) (b : Bool) (q : ℕ)
    (hcoll : CollFireJ.collSlot .inC kind idx.val = some (b, q)) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .inC kind idx M := by
  cases hs : CollSiteJ.specIn.getD q none with
  | none =>
    refine ⟨_, siteOkPrefix_noneS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .inC kind idx ?_⟩
    intro cs G
    change pairE (inPrefixSiteR lrV2 _ _ kind idx) _ = none
    unfold inPrefixSiteR
    simp only [hcoll, hs]
    rw [pairE_coll]
    rfl
  | some c =>
    have hc := (CollSiteJ.specIn_mem q c (lookup_of_getD _ q c hs)).1
    exact inCollisionSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks kind idx b q hcoll c hc hs

/-- Every designated OUTC collision index has a fresh prefix model. -/
theorem outCollisionSites (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) (b : Bool) (q : ℕ)
    (hcoll : CollFireJ.collSlot .outC kind idx.val = some (b, q)) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .outC kind idx M := by
  cases hs : CollSiteJ.specOut.getD q none with
  | none =>
    refine ⟨_, siteOkPrefix_noneS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .outC kind idx ?_⟩
    intro cs G
    change pairE (outPrefixSiteR lrV2 _ _ kind idx) _ = none
    unfold outPrefixSiteR
    simp only [hcoll, hs]
    rw [pairE_coll]
    rfl
  | some c =>
    have hc := (CollSiteJ.specOut_mem q c (lookup_of_getD _ q c hs)).1
    exact outCollisionSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks kind idx b q hcoll c hc hs

/-- The designated collision indices are modeled with no extra runtime premise. -/
theorem inDesignatedSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (q : Fin 9) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .inC 1
      ⟨32772 + q.val, by simp [cursorSiteCounts]; omega⟩ M := by
  apply inCollisionSites Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks
    1 ⟨32772 + q.val, by simp [cursorSiteCounts]; omega⟩ true q.val
  unfold CollFireJ.collSlot
  rw [ite_eq_left (show (1 : Fin 7).val = 1 from rfl)]
  dsimp only
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The designated collision indices are modeled with no extra runtime premise. -/
theorem outDesignatedSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (q : Fin 130) :
    ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv .outC 1
      ⟨24002 + q.val, by simp [cursorSiteCounts]; omega⟩ M := by
  apply outCollisionSites Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd hks
    1 ⟨24002 + q.val, by simp [cursorSiteCounts]; omega⟩ false q.val
  unfold CollFireJ.collSlot
  rw [ite_eq_left (show (1 : Fin 7).val = 1 from rfl)]
  dsimp only
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- S's site context for the prefix family, at its actual instance and sample. -/
noncomputable def prefixDeployedCtx (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) : Option (QB Lq × Finset Dig) :=
  SolCollCoverJ.prefixCtx lrV2 Lq (dInstS Lq hL20 R cfg tok v G cs)
    (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx
    (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)

/-- The four obligations give the original reprogramming invariant, with no exception event. -/
theorem siteOkPrefix_reprog (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (M : JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig)))
    (h : SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx M)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    InstalledCover28Fresh.ReprogInvariant
      (fun G => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
      (fun _ => False) := by
  let A : OC (QB Lq) Dig (Option (QB Lq × Finset Dig)) :=
    (M cs).bind fun o => .ret (FreshLogJ.ctxOfTB Lq o)
  have hr (G : QB Lq → Dig) :
      prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs = A.run G := by
    unfold prefixDeployedCtx
    rw [SolCollCoverJ.prefixCtx_pair, ← h.1 cs G]
    dsimp only [A]
    rw [OC.run_bind]
    rfl
  have hf : ∀ G q B, A.run G = some (q, B) → q ∉ OC.queries G A := by
    intro G q B hq
    dsimp only [A] at hq ⊢
    rw [OC.run_bind] at hq
    change FreshLogJ.ctxOfTB Lq ((M cs).run G) = some (q, B) at hq
    rw [OC.queries_bind, List.mem_append, not_or]
    refine ⟨?_, by rw [QLBase.queries_ret]; simp⟩
    unfold FreshLogJ.ctxOfTB at hq
    cases he : (M cs).run G with
    | none => simp only [he, Option.bind_none] at hq; cases hq
    | some p =>
      obtain ⟨tr, B'⟩ := p
      simp only [he, Option.bind_some] at hq
      obtain ⟨y, hy, hyq⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨rfl, _⟩ := Prod.mk.inj hyq
      have hl : FreshLogJ.LogBelow tr.key tr.counter.toNat G (M cs) := by
        rw [h.2.2.1 cs G tr B' he]
        refine FreshStepJ.logBelow_of_disc (h.2.1 cs G) ?_ ?_
        · rw [he]; rfl
        · rw [Nat.zero_add]; exact h.2.2.2 cs G
      exact FreshLogJ.squeezeIn_not_mem tr y hy hl
  have hinv := InstalledCover28Fresh.reprogInvariant_of_oc A hf
  intro G q B d hn hc
  dsimp only at hc ⊢
  rw [hr] at hc ⊢
  exact hinv G q B d hn hc

/-- Assembly consumes one proved model at every site of the corrected family. -/
theorem prefixSqueezeFresh_of_siteOk
    (h : ∀ c kind idx, ∃ M, SiteOkPrefixS Lq hL20 R hR hWeights hIn hOut cfg dBase
      (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv c kind idx M) :
    ∀ c kind idx (cs : JFullSaltedCoins rJ tJ rB tB), InstalledCover28Fresh.ReprogInvariant
      (fun G => prefixDeployedCtx Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx G cs)
      (fun _ => False) := by
  intro c kind idx cs
  obtain ⟨M, hM⟩ := h c kind idx
  exact siteOkPrefix_reprog Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx M hM cs

end S

/-- The prefix regression also supplies this model layer's concrete witness. -/
def nonVacuitySpec := SolCollCoreJ.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := SolCollCoreJ.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.SolCollSiteJ
