/-
J8 completeness, the squeeze-freshness premise, part 24 (item 2 of the session-47 brief): **the OUT-C head base and
the block `α` anchors** (OUT-C kind 5, block kind 5 index 0).

Both follow `SiteInHeadJ`'s pattern: the stage's tables' trees (free under the run key: stage and tower tag keys), then
one replay of the head absorbs from the state's transcript, irreducible.
* OUT-C (`outBaseOC`): the `A` and `M` trees, the frame, `absorb_root(A)`, `absorb(M)` (`QLOutC.outcHeadOps`);
  **`outBaseOC_run`** is `OutSitesRJ.outHeadBaseTrR lrV2 (instG P0 G)`; the 24 kind-5 sites draw `γ` (one draw) and
  their bad set `outcAlphaChunkAt γ idx` reads only `γ` (no oracle). **`outAlphaSiteOk`**.
* block `k` (`blkBaseOC`): the `A` source commitment (`QLBlock.nwCommitAOC`), the mask tree, the stage absorbs and
  `absorb_source(A)`, `absorb(M)` (`jStageOps`, `jRootOpsA jSrcAV2`); **`blkBaseOC_run`** is
  `BlkSitesRJ.blkPreAR lrV2 (instG P0 G)`; the `α` site draws `β`, `γ` (two draws) and its bad set
  `blkAlphaBadJ P k β γ` reads only the statement (no oracle). **`blkAlphaSiteOk`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C kind-5 site count is `24` and both anchors ask fewer than
`2^40` queries; failure control: index `24` is not an OUT-C kind-5 site.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInHeadJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSitesRJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshBlkJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteHeadsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (RoleK)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_bounded tableTree_root)
open ZK60.HonestOpen (mTab)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outShape outcHeadOps outcHeadOps_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (nwCommitAOC nwCommitAOC_run nwCommitAOC_bounded rootOf_mask)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts blockCore)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_bind_free disc_mono_e discX_bindT discX_ret discX_jOpsOC)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshBlkJ (logBelow_nwCommitAOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaBadJ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The two head bases by queries -/

section Model

variable {L : ℕ}

/-- **The OUT-C head base by queries**: the `A` and `M` trees, then the head absorbs from the state (irreducible). -/
@[irreducible] noncomputable def outBaseOC (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed) :
    OC (QB L) Dig (Option (Tr × Unit)) :=
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (outShape C).depth s.output.a).bind fun lvA =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m)).bind fun lvM =>
  (jOpsOC st.transcript (outcHeadOps C.output ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).bind
    fun t => .ret (some (t, ()))

theorem outBaseOC_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) :
    (outBaseOC (shieldConfigR lrV2 P0) s st).run G
      = some (OutSitesRJ.outHeadBaseTrR lrV2 (instG P0 G) s st, ()) := by
  unfold outBaseOC
  simp only [OC.run_bind, tableTree_root, Option.getD_some, jOpsOC_run]
  rw [rootOf_mask, outcHeadOps_run]
  unfold OutSitesRJ.outHeadBaseTrR TraceStateRJ.outInstanceVR TraceStateRJ.cfgAlgsRC
  rw [shieldConfigR_withH lrV2 P0 (liftH G), (QLOutC.algorithmsR_outc (lr := lrV2) shdP_U shdP_hbij _ s).1,
    (QLOutC.algorithmsR_outc (lr := lrV2) shdP_U shdP_hbij _ s).2.1]
  dsimp only [QLOutC.outRoots]
  rfl

/-- `jPreA` is `jRootOpsA` replayed. -/
theorem jPreA_ops (H : HIn → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    jPreA H J core t = runOps H t (jRootOpsA J.srcA core) := by
  simp only [jPreA, absorbSource, absorbRoot, Tr.absorbU64, jRootOpsA, srcOps, List.cons_append, List.nil_append,
    runOps]

/-- **The block `k` `α` anchor by queries**: the `A` source commitment, the mask tree, then the stage absorbs and
`absorb_source(A)`, `absorb(M)` from the state (irreducible). -/
@[irreducible] noncomputable def blkBaseOC (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) : OC (QB L) Dig (Option (Tr × Unit)) :=
  (nwCommitAOC (lrV2OC (L := L)) C (s.middle k)).bind fun ca =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).bind fun lvM =>
  (jOpsOC st.transcript (jStageOps k.val (bd k.val) ++ jRootOpsA jSrcAV2
    (blockCore ((ca.map fun r => r.oracle.root).getD C.blockKey) ((ca.map fun r => r.oracle.root).getD C.blockKey)
      ((readRoot lvM).getD zeroDig)))).bind fun t => .ret (some (t, ()))

theorem blkBaseOC_run (G : QB L → Dig) (P0 : ShieldInstance) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) :
    (blkBaseOC (shieldConfigR lrV2 P0) P0.blockDigest k s st).run G
      = some (BlkSitesRJ.blkPreAR lrV2 (instG P0 G) s k st, ()) := by
  unfold blkBaseOC
  simp only [OC.run_bind, nwCommitAOC_run, tableTree_root, Option.getD_some, jOpsOC_run]
  rw [rootOf_mask, runOps_append, ← jStageAbsC_ops]
  unfold BlkSitesRJ.blkPreAR BlkSitesRJ.inBlockOf TraceStateRJ.cfgAlgsRC
  rw [jPreA_ops, shieldConfigR_withH lrV2 P0 (liftH G)]
  dsimp only [LeafRuleRun.algorithmsR]
  rfl

variable (G : QB L → Dig) (kk : Option Dig) (h47 : 47 ≤ L)

include h47 in
theorem disc_outBaseOC (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed)
    (hl : C.stageTag.leaf ≠ kk) (hn : C.stageTag.node ≠ kk) :
    Disc kk G (tcS st) 0 (oC fun a : Tr × Unit => a.1.counter.toNat) (outBaseOC C s st) := by
  unfold outBaseOC
  refine disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _)
    (disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _) ?_)
  exact disc_mono_e (Nat.zero_le _) (discX_bindT (c := fun t : Tr => t.counter.toNat)
    (cB := oC fun a : Tr × Unit => a.1.counter.toNat) (discX_jOpsOC G kk h47 st.transcript _)
    (discX_ret (G := G) _ fun _ hm => (Option.some.inj hm).symm)).disc

include h47 in
theorem disc_blkBaseOC (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (hl : C.stageTag.leaf ≠ kk) (hn : C.stageTag.node ≠ kk)
    (hR : ∀ k', RoleK C.towerTags k' → k' ≠ kk) :
    Disc kk G (tcS st) 0 (oC fun a : Tr × Unit => a.1.counter.toNat) (blkBaseOC C bd k s st) := by
  unfold blkBaseOC
  refine disc_bind_free (fun m => logBelow_nwCommitAOC C.towerTags hR C rfl _ m)
    (disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _) ?_)
  exact disc_mono_e (Nat.zero_le _) (discX_bindT (c := fun t : Tr => t.counter.toNat)
    (cB := oC fun a : Tr × Unit => a.1.counter.toNat) (discX_jOpsOC G kk h47 st.transcript _)
    (discX_ret (G := G) _ fun _ hm => (Option.some.inj hm).symm)).disc

theorem outBaseOC_key (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed)
    (t : Tr) (y : Unit) (h : (outBaseOC C s st).run G = some (t, y)) : t.key = st.transcript.key := by
  unfold outBaseOC at h
  simp only [OC.run_bind, jOpsOC_run] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  exact CommitTotal.runOps_key _ _ _

theorem blkBaseOC_key (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) (t : Tr) (y : Unit) (h : (blkBaseOC C bd k s st).run G = some (t, y)) :
    t.key = st.transcript.key := by
  unfold blkBaseOC at h
  simp only [OC.run_bind, jOpsOC_run] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  exact CommitTotal.runOps_key _ _ _

theorem outBaseOC_bounded (C : NativeConfig) (s : NativeSample) (st : WireRun.RunState Committed) :
    (outBaseOC (L := L) C s st).Bounded ((2 ^ (outShape C).depth * 1 + 2 ^ (outShape C).depth)
      + ((2 ^ 12 * 1 + 2 ^ 12) + (6 + 0))) := by
  unfold outBaseOC
  refine OC.Bounded.bind (tableTreeOC_bounded (lrV2OC (L := L)) _ _ _) fun lvA =>
    OC.Bounded.bind (tableTreeOC_bounded (lrV2OC (L := L)) _ _ _) fun lvM => ?_
  exact OC.Bounded.bind (jOpsOC_bounded _ _ _ (le_of_eq rfl)) fun _ =>
    QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

theorem blkBaseOC_bounded (C : NativeConfig) (bd : ℕ → Dig) (k : Fin blocks) (s : NativeSample)
    (st : WireRun.RunState Committed) :
    (blkBaseOC (L := L) C bd k s st).Bounded (((QLBlock.bG C).a.domain * 1 + (QLBlock.bG C).a.domain)
      + ((2 ^ 12 * 1 + 2 ^ 12) + (9 + 0))) := by
  unfold blkBaseOC
  refine OC.Bounded.bind (nwCommitAOC_bounded (lrV2OC (L := L)) _ _) fun ca =>
    OC.Bounded.bind (tableTreeOC_bounded (lrV2OC (L := L)) _ _ _) fun lvM => ?_
  exact OC.Bounded.bind (jOpsOC_bounded _ _ _ (le_of_eq rfl)) fun _ =>
    QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

end Model

/-! ## 2. The sites at S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The OUT-C head base anchor at S. -/
noncomputable def outBaseF (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  outBaseOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st

/-- The block `k` `α` anchor at S. -/
noncomputable def blkBaseF (k : Fin blocks) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) : OC (QB Lq) Dig (Option (Tr × Unit)) :=
  blkBaseOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).blockDigest k
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st

theorem outDepth (x : Dig) :
    (outShape (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))).depth = 14 := rfl

theorem blkDomain (C : NativeConfig) : (QLBlock.bG C).a.domain = 2 ^ 21 := rfl

/-- The OUT-C head base's budget at J (the `A` tree at depth `14`, the mask tree, six absorbs). -/
def outBaseB : ℕ := (2 ^ 14 * 1 + 2 ^ 14) + ((2 ^ 12 * 1 + 2 ^ 12) + (6 + 0))

/-- The block `α` anchor's budget at J (the `A` source commitment's `2^21` leaves, the mask tree, nine absorbs). -/
def blkBaseB : ℕ := (2 ^ 21 * 1 + 2 ^ 21) + ((2 ^ 12 * 1 + 2 ^ 12) + (9 + 0))

theorem outBaseF_bounded (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    (outBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv cs x st).Bounded outBaseB := by
  unfold outBaseF
  refine OC.Bounded.mono (outBaseOC_bounded (L := Lq) _ _ st) ?_
  rw [outDepth R cfg v x]
  exact le_refl _

theorem blkBaseF_bounded (k : Fin blocks) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig)
    (st : WireRun.RunState Committed) :
    (blkBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv k cs x st).Bounded blkBaseB := by
  unfold blkBaseF
  refine OC.Bounded.mono (blkBaseOC_bounded (L := Lq) _ _ k _ st) ?_
  rw [blkDomain]
  exact le_refl _

/-! ### OUT-C kind 5 -/

/-- The OUT-C kind-5 site's bad digests: `outcAlphaChunkAt γ idx` at the drawn `γ` (no oracle). -/
noncomputable def outAlphaG (idx : ℕ) (_y : Unit) (dr : List Fp2) : Finset Dig :=
  badDigs (InstalledCover28Base.outcAlphaChunkAt (dr.getD 0 Fp2.zero) idx)

theorem outC5_count : cursorSiteCounts .outC 5 = 24 := rfl

/-- **The kind-5 OUT-C site's pair** is a map of the OUT-C state. -/
theorem pairE_outAlpha (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .outC 5)) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .outC 5 idx) s
      = (traceStateAtRC lrV2 P s t0 .outC).map fun st =>
        (drawTrAt P.H (OutSitesRJ.outHeadBaseTrR lrV2 P s st) 1,
          badDigs (InstalledCover28Base.outcAlphaChunkAt
            (HonestOpen.drawAt P.H (OutSitesRJ.outHeadBaseTrR lrV2 P s st) 0) idx.val)) :=
  pairE_map (SealedCoverRJ.siteCR lrV2 P t0 .outC 5 idx) s (traceStateAtRC lrV2 P s t0 .outC)
    (fun st => drawTrAt P.H (OutSitesRJ.outHeadBaseTrR lrV2 P s st) 1)
    (fun st => HonestOpen.drawAt P.H (OutSitesRJ.outHeadBaseTrR lrV2 P s st) 0) rfl rfl

/-- **The kind-5 OUT-C site's run** is the extractor's pair at S's objects. -/
theorem outAlpha_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .outC 5)) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (outBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv)
        (fun _ => some 1) (outAlphaG idx.val) cs .outC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC 5 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hF : ∀ st, (outBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot
      st).run G = some (OutSitesRJ.outHeadBaseTrR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st, ()) := fun st => by
    unfold outBaseF
    rw [outBaseOC_run, dSampleS_eq]
    rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .outC (by decide), pairE_outAlpha]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .outC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some, Option.map_some]
    unfold outAlphaG
    rw [HonestOpen.chalVec_getD_drawAt (liftH G) 1 0 _ (by norm_num)]
    rfl

/-- **Each kind-5 OUT-C site has a model meeting `SiteOkS`** at the run key (public pins: the domain pin and
`cfg.key.isSome`). -/
theorem outAlphaSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .outC 5)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .outC 5 idx M := by
  have pins := jFreshPinsS_of cfg v hd
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (outBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv) (fun _ => some 1) (outAlphaG idx.val)
    hd hks .outC 5 idx (by decide) (fun cs G => outAlpha_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx)
    (e := 0) (fun cs G st _ => ?_) (fun cs G st t y h => outBaseOC_key G _ _ st t y h)
    (bF := outBaseB) (bS := 1) (fun cs x st => outBaseF_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv cs x st)
    (by unfold outBaseB; norm_num) (fun _ j hj => by cases hj; omega) (by norm_num)⟩
  exact disc_outBaseOC G cfg.key (le_trans (by norm_num) hL20) _ _ st (pins.stageLeaf _) (pins.stageNode _)

/-! ### Block `α` (kind 5, index 0) -/

/-- The block `α` site's bad digests: `blkAlphaBadJ` at the configuration's instance and the drawn `(β, γ)` (no
oracle). -/
noncomputable def blkAlphaG (k : Fin blocks) (_y : Unit) (dr : List Fp2) : Finset Dig :=
  badDigs (blkAlphaBadJ cfg.P₀ k (dr.getD 0 Fp2.zero) (dr.getD 1 Fp2.zero))

/-- **The bad set reads no oracle**: at S's instance it is the configuration's. -/
theorem blkAlphaBadJ_dInst (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    blkAlphaBadJ (dInstS Lq hL20 R cfg tok v G cs) k = blkAlphaBadJ cfg.P₀ k := rfl

theorem block_mem (k : Fin blocks) : Cursor.block k ∈ orderedCursors := by
  unfold orderedCursors
  simp

/-- **The block `α` site's pair** is a map of the block's state. -/
theorem pairE_blkAlpha (P : ShieldInstance) (t0 : Tr) (k : Fin blocks) (idx : Fin (cursorSiteCounts (.block k) 5))
    (hidx : idx.val = 0) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 (.block k) 5 idx) s
      = (traceStateAtRC lrV2 P s t0 (.block k)).map fun st =>
        (drawTrAt P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2,
          badDigs (blkAlphaBadJ P k ((Tr.challengeFp2Vec P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2).1.getD 0 Fp2.zero)
            ((Tr.challengeFp2Vec P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2).1.getD 1 Fp2.zero))) := by
  obtain rfl : idx = BlkAlphaSiteJ.alphaIdx k := Fin.ext hidx
  show pairE (BlkSitesRJ.blkAlphaExtractorR lrV2 P t0 k) s = _
  exact pairE_map (BlkSitesRJ.blkAlphaExtractorR lrV2 P t0 k) s (traceStateAtRC lrV2 P s t0 (.block k))
    (fun st => drawTrAt P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2)
    (fun st => ((Tr.challengeFp2Vec P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2).1.getD 0 Fp2.zero,
      (Tr.challengeFp2Vec P.H (BlkSitesRJ.blkPreAR lrV2 P s k st) 2).1.getD 1 Fp2.zero)) rfl rfl

/-- **The block `α` site's run** is the extractor's pair at S's objects. -/
theorem blkAlpha_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 5)) (hidx : idx.val = 0) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (blkBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv k)
        (fun _ => some 2) (blkAlphaG R cfg k) cs (.block k)).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) 5 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hF : ∀ st, (blkBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv k cs
      (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = some (BlkSitesRJ.blkPreAR lrV2
        (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) k st, ()) :=
    fun st => by
      unfold blkBaseF
      rw [blkBaseOC_run, dSampleS_eq]
      rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs (.block k) (block_mem k),
    pairE_blkAlpha _ _ k idx hidx]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) (.block k) with
  | none => rfl
  | some st => rfl

/-- **The block `α` site has a model meeting `SiteOkS`** at the run key, at every block (public pins: the domain pin
and `cfg.key.isSome`). -/
theorem blkAlphaSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true) (k : Fin blocks)
    (idx : Fin (cursorSiteCounts (.block k) 5)) (hidx : idx.val = 0) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      (.block k) 5 idx M := by
  have pins := jFreshPinsS_of cfg v hd
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (blkBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv k) (fun _ => some 2) (blkAlphaG R cfg k)
    hd hks (.block k) 5 idx (block_mem k)
    (fun cs G => blkAlpha_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs k idx hidx)
    (e := 0) (fun cs G st _ => ?_) (fun cs G st t y h => blkBaseOC_key G _ _ k _ st t y h)
    (bF := blkBaseB) (bS := 2) (fun cs x st => blkBaseF_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv k cs x st)
    (by unfold blkBaseB; norm_num) (fun _ j hj => by cases hj; omega) (by norm_num)⟩
  exact disc_blkBaseOC G cfg.key (le_trans (by norm_num) hL20) _ _ k _ st (pins.stageLeaf _) (pins.stageNode _)
    (pins.towerKeys _)

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site count; premise: it is the OUT-C kind-5 count; conclusion: it is `24`, each OUT-C
kind-5 site's and the block `α` site's anchors ask fewer than `2^40` queries; failure control: index `24` is not an
OUT-C kind-5 site (the count is exact). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = cursorSiteCounts .outC 5
  honestAccepts n := n = 24 ∧ outBaseB < 2 ^ 40 ∧ blkBaseB < 2 ^ 40 ∧ ¬ n < cursorSiteCounts .outC 5

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨cursorSiteCounts .outC 5, rfl, rfl, by unfold outBaseB; norm_num, by unfold blkBaseB; norm_num, lt_irrefl _⟩

end ZK60.Lib.SegmentRun.JHonest.SiteHeadsJ
