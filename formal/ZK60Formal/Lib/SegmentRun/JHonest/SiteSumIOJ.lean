/-
J8 completeness, the squeeze-freshness premise, part 31 (item 2 of the session-48 brief, IN-C and OUT-C): **the
kind-3 sites (sumcheck round points) at IN-C and OUT-C**.

An IN-C kind-3 site `idx < 144` is slot `i = idx / 36`, round `m + j` (`j = idx % 36`, `m` the slot's first round
count); an OUT-C one `idx < 144` is slot `i = idx / 18`, round `m + idx % 18`. Each reads the prover's cursor at slot
`i` (`SiteInCurJ.inCurAt`, `SiteOutCurJ.outCurAt`), then the generic tail `SiteSumJ.scSiteAt` with the extractor's
slot data (`inSD`, `outSD`: the stage's native slot data, owned on the selected slot) and history (IN-C: zero
`(β, γ, α)`; OUT-C: `OutcV.bga` of the head draws).
* **`pairE_inC3`**, **`pairE_outC3`**: the extractors' pairs are maps of the state-level bodies `inC3At`, `outC3At`;
* the anchors `inC3F`, `outC3F` (the cursor, then `SiteSumJ.scSiteOC`); **`inC3SiteOk`**, **`outC3SiteOk`**: every
  kind-3 site has a model meeting `SiteOkS` (padding indices `≥ 144` through `SiteNoneJ`); the anchor's budget fits
  the cursor budget at the next slot (`inCurB_step3`, `outCurB_step3`), bad set `{0, 1}` (no oracle).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): every IN-C kind-3 index below `144` names a slot `< 4` and a round
offset `< 36`, every OUT-C one a slot `< 8` and an offset `< 18`; failure control: index `144` names slot `4` at
IN-C (no slot).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteSumJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteOutCurJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteSumIOJ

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
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_obind)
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

/-! ## 1. The slot data and the state-level bodies -/

section At

/-- The IN-C slot data the kind-3 extractor uses at slot `i` after the cursor `cur` (owned on the selected slot). -/
noncomputable def inSD (C : NativeConfig) (s : NativeSample) (d : List Fp2) (i : ℕ) (cur : SlotCursor) :
    SlotData (atLog (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN i)) :=
  match jIncSel i with
  | none => (algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s d i Fp2.zero
  | some lane => OwnedSlot.ownSlotData _ ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot s d i) lane
      (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
      { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
        c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }

/-- The OUT-C slot data the kind-3 extractor uses at slot `i` after the cursor `cur`. -/
noncomputable def outSD (C : NativeConfig) (s : NativeSample) (i : ℕ) (cur : SlotCursor) :
    SlotData (atLog C.output.bp C.output.bp.endpointLogN) :=
  match jOutcSel i with
  | none => (algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s i Fp2.zero
  | some lane => OwnedSlot.ownSlotData _ ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot s i) lane
      (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
      { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
        c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }

variable (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)

/-- **The IN-C kind-3 site at slot `i`, round offset `j`, at the state.** -/
noncomputable def inC3At (i j : ℕ) : Option Tr :=
  (inCurAt P s st i).bind fun cur =>
    scSiteAt P.H (atLog ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub
        (inHeadAt P s st).draws)) (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN i))
      (inSD (shieldConfigR lrV2 P) s (inHeadAt P s st).draws i cur) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
      cur.acc cur.tr
      ((slotShape (atLog ((shieldConfigR lrV2 P).input.bp (incCtx (shieldConfigR lrV2 P).input.pub
        (inHeadAt P s st).draws)) (incElog (shieldConfigR lrV2 P).input.pub (shieldConfigR lrV2 P).input.geo.bLogN i))
        i).1 + j)

/-- **The OUT-C kind-3 site at slot `i`, round offset `j`, at the state.** -/
noncomputable def outC3At (i j : ℕ) : Option Tr :=
  (outCurAt P s st i).bind fun cur =>
    scSiteAt P.H (atLog (shieldConfigR lrV2 P).output.bp (shieldConfigR lrV2 P).output.bp.endpointLogN)
      (outSD (shieldConfigR lrV2 P) s i cur) i
      (histOf (OutcV.bga (outHeadAt P s st).draws).1 (OutcV.bga (outHeadAt P s st).draws).2.1
        (OutcV.bga (outHeadAt P s st).draws).2.2 cur.recs) cur.acc cur.tr
      ((slotShape (atLog (shieldConfigR lrV2 P).output.bp (shieldConfigR lrV2 P).output.bp.endpointLogN) i).1 + j)

end At

/-- **The kind-3 IN-C site's pair** is a map of the state-level body. -/
theorem pairE_inC3 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 3)) (hi : idx.val / 36 < 4)
    (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 3 idx) s
      = ((traceStateAtRC lrV2 P s t0 .inC).bind fun st => inC3At P s st (idx.val / 36) (idx.val % 36)).map fun tr =>
        (tr, badDigs ({0, 1} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .inC 3 idx.val = none := rfl
  show pairE (InCollRJ.inSiteCR lrV2 P t0 3 idx) s = _
  unfold InCollRJ.inSiteCR
  rw [hc]
  show pairE (InstalledCover28Base.unitDegExtractor _) s = _
  rw [pairE_unitDeg]
  dsimp only
  rw [dif_pos hi, inSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold inC3At
    cases inCurAt P s st (idx.val / 36) <;> rfl

/-- **The kind-3 OUT-C site's pair** is a map of the state-level body. -/
theorem pairE_outC3 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 3)) (hi : idx.val / 18 < 8)
    (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 3 idx) s
      = ((traceStateAtRC lrV2 P s t0 .outC).bind fun st => outC3At P s st (idx.val / 18) (idx.val % 18)).map fun tr =>
        (tr, badDigs ({0, 1} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .outC 3 idx.val = none := rfl
  show pairE (OutCollRJ.outSiteCR lrV2 P t0 3 idx) s = _
  unfold OutCollRJ.outSiteCR
  rw [hc]
  show pairE (InstalledCover28Base.unitDegExtractor _) s = _
  rw [pairE_unitDeg]
  dsimp only
  rw [dif_pos hi, outSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold outC3At
    cases outCurAt P s st (idx.val / 18) <;> rfl

/-! ## 2. Budgets -/

/-- **A kind-3 IN-C anchor fits the cursor budget at the next slot.** -/
theorem inCurB_step3 (C : NativeConfig) (d : List Fp2) (i : ℕ) :
    inCurB C i + jStPB (atLog (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN i)) i
      ≤ inCurB C (i + 1) := by
  have h1 := loopB_snoc (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN) i 0
  rw [QLStageB.loopB_bp C.input _ (incCtx C.input.pub d) (incCtx C.input.pub []) (i + 1) 0,
    QLStageB.loopB_bp C.input _ (incCtx C.input.pub d) (incCtx C.input.pub []) i 0, Nat.zero_add] at h1
  unfold inCurB
  omega

/-- **A kind-3 OUT-C anchor fits the cursor budget at the next slot.** -/
theorem outCurB_step3 (C : NativeConfig) (i : ℕ) :
    outCurB C i + jStPB (atLog C.output.bp C.output.bp.endpointLogN) i ≤ outCurB C (i + 1) := by
  have h1 := loopB_snoc C.output.bp (fun _ => C.output.bp.endpointLogN) i 0
  rw [Nat.zero_add] at h1
  unfold outCurB
  omega

/-- The tail's pair map at a zero-draw step is the extractor's (the site squeeze is the counted one). -/
theorem map_deg {L : ℕ} (G : QB L → Dig) (o : Option Tr) :
    ((o.map fun t' => (t', ())).bind fun a =>
      some (InstalledCover28Base.drawTrAt (liftH G) a.1 0, badDigs ({0, 1} : Finset shdP_K)))
      = o.map fun tr => (tr, badDigs ({0, 1} : Finset shdP_K)) := by
  cases o <;> rfl

/-- One IN-C slot's budget does not read the head's draws. -/
theorem jStPB_ctx (C : NativeConfig) (d : List Fp2) (i : ℕ) :
    jStPB (atLog (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN i)) i
      = jStPB (atLog (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN i)) i := by
  have h1 := loopB_snoc (C.input.bp (incCtx C.input.pub d)) (incElog C.input.pub C.input.geo.bLogN) i 0
  have h2 := loopB_snoc (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN) i 0
  rw [QLStageB.loopB_bp C.input _ (incCtx C.input.pub d) (incCtx C.input.pub []) (i + 1) 0,
    QLStageB.loopB_bp C.input _ (incCtx C.input.pub d) (incCtx C.input.pub []) i 0, Nat.zero_add] at h1
  rw [Nat.zero_add] at h2
  omega

/-! ## 3. The sites at S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-! ### IN-C kind 3 -/

/-- The IN-C kind-3 anchor at slot `i`, round offset `j`: the cursor, then the tail. -/
noncomputable def inC3F (i j : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) fun a =>
    scSiteOC (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.bp
        (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2))
        (incElog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub
          (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.geo.bLogN i))
      (inSD (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs))
        a.2 i a.1) i (histOf Fp2.zero Fp2.zero Fp2.zero a.1.recs) a.1.acc a.1.tr
      ((slotShape (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.bp
        (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2))
        (incElog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub
          (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.geo.bLogN i)) i).1 + j)

theorem inC3_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .inC 3))
    (hi : idx.val / 36 < 4) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (inC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 36) (idx.val % 36))
        (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) cs .inC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC 3 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .inC (by decide), pairE_inC3 _ _ idx hi]
  unfold inC3F
  simp only [obind_run, inCurS_run, scSiteOC_run]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold inC3At
    cases inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (idx.val / 36) with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      rw [map_deg, dSampleS_eq]
      rfl

/-- **Each kind-3 IN-C site has a model meeting `SiteOkS`** (public pins: the domain pin and `cfg.key.isSome`). -/
theorem inC3SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 3)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .inC 3 idx M := by
  by_cases h144 : idx.val < 144
  · have hi : idx.val / 36 < 4 := by omega
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (inC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 36) (idx.val % 36))
      (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) hd hks .inC 3 idx (by decide)
      (fun cs G => inC3_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx hi) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 104954) (bS := 0) (fun cs x st => ?_)
      (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
    · unfold inC3F
      exact disc_obind (disc_inCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
        fun a _ => disc_scSiteOC G cfg.key (le_trans (by norm_num) hL20) _ _ _ _ _ _ _
    · unfold inC3F at h
      rw [obind_run] at h
      obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
      exact (scSiteOC_key G _ _ _ _ _ _ _ t y h2).trans
        (inCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a ha)
    · have hA : (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 36) cs x st).Bounded
          (inCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) (idx.val / 36)) := by
        unfold inCurS
        exact inCurOC_bounded _ _ _ st _
      have h2 := inCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (idx.val / 36 + 1) (by omega)
      unfold inC3F
      exact OC.Bounded.mono (obind_bounded hA fun a => OC.Bounded.mono (scSiteOC_bounded _ _ _ _ _ _ _)
        (le_of_eq (jStPB_ctx _ a.2 _))) (le_trans (inCurB_step3 _ [] _) h2)
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .inC 3 idx
      (Or.inr (Or.inl ⟨rfl, by omega⟩))

/-! ### OUT-C kind 3 -/

/-- The OUT-C kind-3 anchor at slot `i`, round offset `j`: the cursor, then the tail. -/
noncomputable def outC3F (i j : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) fun a =>
    scSiteOC (atLog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp
        (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp.endpointLogN)
      (outSD (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs))
        i a.1) i (histOf (OutcV.bga a.2).1 (OutcV.bga a.2).2.1 (OutcV.bga a.2).2.2 a.1.recs) a.1.acc a.1.tr
      ((slotShape (atLog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp
        (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).output.bp.endpointLogN) i).1 + j)

theorem outC3_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .outC 3))
    (hi : idx.val / 18 < 8) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (outC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 18) (idx.val % 18))
        (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) cs .outC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC 3 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .outC (by decide),
    pairE_outC3 _ _ idx hi]
  unfold outC3F
  simp only [obind_run, outCurS_run, scSiteOC_run]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    unfold outC3At
    cases outCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st (idx.val / 18) with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      rw [map_deg, dSampleS_eq]
      rfl

/-- **Each kind-3 OUT-C site has a model meeting `SiteOkS`** (public pins: the domain pin and `cfg.key.isSome`). -/
theorem outC3SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 3)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .outC 3 idx M := by
  by_cases h144 : idx.val < 144
  · have hi : idx.val / 18 < 8 := by omega
    refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
      (outC3F Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 18) (idx.val % 18))
      (fun _ => some 0) (fun _ _ => badDigs ({0, 1} : Finset shdP_K)) hd hks .outC 3 idx (by decide)
      (fun cs G => outC3_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx hi) (e := 0)
      (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 822928) (bS := 0) (fun cs x st => ?_)
      (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
    · unfold outC3F
      exact disc_obind (disc_outCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
        fun a _ => disc_scSiteOC G cfg.key (le_trans (by norm_num) hL20) _ _ _ _ _ _ _
    · unfold outC3F at h
      rw [obind_run] at h
      obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
      exact (scSiteOC_key G _ _ _ _ _ _ _ t y h2).trans
        (outCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a ha)
    · have hA : (outCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv (idx.val / 18) cs x st).Bounded
          (outCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) (idx.val / 18)) := by
        unfold outCurS
        exact outCurOC_bounded _ _ st _
      have h2 := outCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (idx.val / 18 + 1) (by omega)
      unfold outC3F
      exact OC.Bounded.mono (obind_bounded hA fun a => scSiteOC_bounded _ _ _ _ _ _ _)
        (le_trans (outCurB_step3 _ _) h2)
  · exact SiteNoneJ.noneSiteOk Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv .outC 3 idx
      (Or.inr (Or.inl ⟨rfl, by omega⟩))

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a pair of round-offset strides; premise: they are IN-C's `36` and OUT-C's `18`;
conclusion: every IN-C kind-3 index below `144` names a slot `< 4`, every OUT-C one a slot `< 8`; failure control:
index `144` names slot `4` at IN-C (there is no slot `4`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p = (36, 18)
  honestAccepts p := (∀ n < 144, n / p.1 < 4) ∧ (∀ n < 144, n / p.2 < 8) ∧ ¬ (144 / p.1 < 4)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(36, 18), rfl, fun n hn => by dsimp only; omega, fun n hn => by dsimp only; omega, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteSumIOJ
