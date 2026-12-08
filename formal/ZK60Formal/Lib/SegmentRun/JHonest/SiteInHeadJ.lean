/-
J8 completeness, the squeeze-freshness premise, part 22 (item 2 of the session-46 brief, IN-C, first anchor): **the
IN-C head base and its thirteen `α`-prefix sites** (kind 5).

The IN-C head base (`InSitesRJ.inHeadBaseTrR`) is the entered IN-C transcript after the frame and the `A` and `M`
roots. By queries (`inBaseOC`): the `A` and `M` tables' trees (free under the run key: stage tag keys), then one replay
of the bind absorbs and the head absorbs from the state's transcript.

* **`inBaseOC_run`**: at every instance `P0` and oracle its run is the head base at `instG P0 G` (the oracle-free
  configuration `shieldConfigR lrV2 P0`, kept abstract);
* **`disc_inBaseOC`**: disciplined from the state's counter (absorbs only) when the stage tag's leaf and node keys
  differ from `k`; `inBaseOC_key` (the state's key), `inBaseOC_bounded`;
* the kind-5 sites: `incAlphaBadAt` reads only the statement and the embedding digest (configuration fields, NO oracle:
  checked here, no FINDING), and the prefix context reads draws below the site (`challengeFp2Vec_getD_eq_squeeze`);
  **`inAlphaSiteOk`**: each of the 13 sites has a model meeting `SiteAtJ.SiteOkS` at the run key.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the kind-5 site count is `13` and its largest prefix (`14` draws) is
within the `15` the extractor reads; failure control: a `16`-draw prefix would not be.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteAtJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCollRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteInHeadJ

open ZK60 ZK60.Exec ZK60.Circuit ZK60.J ZK60.J.Run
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
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incShape incHeadOps incHeadOps_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD shieldConfigR_withH)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (dSampleS_eq)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (instG)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (drawTrAt incAlphaBadAt challengeFp2Vec_getD_eq_squeeze)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_bind_free disc_mono_e discX_bindT discX_ret discX_jOpsOC)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

/-! ## 1. The head base by queries -/

section Model

variable {L : ℕ}

/-- **The IN-C head base by queries**: the `A` and `M` trees, then the bind and head absorbs from the state
(irreducible: keeps `OC.Bounded` from unfolding the trees when a bound is matched). -/
@[irreducible] noncomputable def inBaseOC (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed) :
    OC (QB L) Dig (Option (Tr × Unit)) :=
  (tableTreeOC (lrV2OC (L := L)) C.stageTag (incShape C).depth s.input.a).bind fun lvA =>
  (tableTreeOC (lrV2OC (L := L)) C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m)).bind fun lvM =>
  (jOpsOC st.transcript (jBindOps (sd st.binding) st.owner.sourceSeal.root ++
    incHeadOps C.input ((readRoot lvA).getD zeroDig) ((readRoot lvM).getD zeroDig))).bind fun t =>
  .ret (some (t, ()))

/-- **The model's run is the head base** at `instG P0 G`. -/
theorem inBaseOC_run (G : QB L → Dig) (P0 : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed) :
    (inBaseOC (shieldConfigR lrV2 P0) P0.statementDigest s st).run G
      = some (InSitesRJ.inHeadBaseTrR lrV2 (instG P0 G) s st, ()) := by
  unfold inBaseOC
  simp only [OC.run_bind, tableTree_root, Option.getD_some, jOpsOC_run]
  rw [runOps_append, ← jBindRootC_ops, ZK60.Lib.SegmentRun.JPrivacy.QLBlock.rootOf_mask]
  unfold InSitesRJ.inHeadBaseTrR TraceStateRJ.inInstanceVR TraceStateRJ.cfgAlgsRC
  rw [shieldConfigR_withH lrV2 P0 (liftH G), (QLInC.algorithmsR_inc (lr := lrV2) shdP_U shdP_hbij _ s).1,
    (QLInC.algorithmsR_inc (lr := lrV2) shdP_U shdP_hbij _ s).2.1, ← incHeadOps_run]
  dsimp only [QLInC.incRoots, inEnteredState, EndpointSlotHead.slotCore, incShape]
  rfl

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The head base is disciplined from the state's counter** (absorbs only). -/
theorem disc_inBaseOC (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed)
    (hl : C.stageTag.leaf ≠ k) (hn : C.stageTag.node ≠ k) :
    Disc k G (tcS st) 0 (oC fun a : Tr × Unit => a.1.counter.toNat) (inBaseOC C sd s st) := by
  unfold inBaseOC
  refine disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _)
    (disc_bind_free (fun m => logBelow_tableTreeOC G _ hl hn _ _) ?_)
  exact disc_mono_e (Nat.zero_le _) (discX_bindT (c := fun t : Tr => t.counter.toNat)
    (cB := oC fun a : Tr × Unit => a.1.counter.toNat) (discX_jOpsOC G k h47 st.transcript _)
    (discX_ret (G := G) _ fun _ hm => (Option.some.inj hm).symm)).disc

/-- **The head base keeps the state's key.** -/
theorem inBaseOC_key (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed)
    (t : Tr) (y : Unit) (h : (inBaseOC C sd s st).run G = some (t, y)) : t.key = st.transcript.key := by
  unfold inBaseOC at h
  simp only [OC.run_bind, jOpsOC_run] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
  exact CommitTotal.runOps_key _ _ _

/-- **The head base's budget.** -/
theorem inBaseOC_bounded (C : NativeConfig) (sd : Dig → Dig) (s : NativeSample) (st : WireRun.RunState Committed) :
    (inBaseOC (L := L) C sd s st).Bounded ((2 ^ (incShape C).depth * 1 + 2 ^ (incShape C).depth)
      + ((2 ^ 12 * 1 + 2 ^ 12) + (2 + ((jIncFrameOps C.input).length + 4)))) := by
  unfold inBaseOC
  refine OC.Bounded.bind (tableTreeOC_bounded (lrV2OC (L := L)) _ _ _) fun lvA =>
    OC.Bounded.bind (tableTreeOC_bounded (lrV2OC (L := L)) _ _ _) fun lvM => ?_
  refine OC.Bounded.mono (OC.Bounded.bind (jOpsOC_bounded _ _ _ le_rfl) fun _ =>
    QLBase.ret_bounded (I := QB L) (O := Dig) _ 0) ?_
  simp [jBindOps, incHeadOps, QLInC.rootAbsOps]
  omega

end Model

/-! ## 2. The kind-5 sites at S -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The head base anchor at S: the statement root `x` names the instance and the honest sample. -/
noncomputable def inBaseF (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  inBaseOC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
    (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).statementDigest
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs)) st

/-- The head base's budget at J (the `A` tree at depth `14`, the mask tree at depth `12`, the frame and head absorbs). -/
def inBaseB : ℕ := (2 ^ 14 * 1 + 2 ^ 14) + ((2 ^ 12 * 1 + 2 ^ 12) + (2 + (2 + 4)))

theorem inBaseF_bounded (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    (inBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv cs x st).Bounded inBaseB := by
  unfold inBaseF
  refine OC.Bounded.mono (inBaseOC_bounded (L := Lq) _ _ _ st) ?_
  have hdep : (incShape (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))).depth = 14 := rfl
  have hfr : (jIncFrameOps (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input).length = 2 := rfl
  rw [hdep, hfr]
  unfold inBaseB
  exact le_refl _

/-- The kind-5 site's bad digests: `incAlphaBadAt` at the configuration's instance (no oracle). -/
noncomputable def inAlphaG (idx : ℕ) (_y : Unit) (dr : List Fp2) : Finset Dig :=
  badDigs (incAlphaBadAt cfg.P₀ idx fun j : Fin (2 + idx) => dr.getD j.val Fp2.zero)

/-- **The bad set reads no oracle**: at S's instance it is the configuration's. -/
theorem incAlphaBadAt_dInst (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : ℕ) :
    incAlphaBadAt (dInstS Lq hL20 R cfg tok v G cs) idx = incAlphaBadAt cfg.P₀ idx := rfl

theorem inC5_count : cursorSiteCounts .inC 5 = 13 := rfl

/-- **The kind-5 IN-C site's pair** is a map of the IN-C state. -/
theorem pairE_inAlpha (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 5)) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 5 idx) s
      = (traceStateAtRC lrV2 P s t0 .inC).map fun st =>
        (drawTrAt P.H (InSitesRJ.inHeadBaseTrR lrV2 P s st) (2 + idx.val),
          badDigs (incAlphaBadAt P idx.val fun j : Fin (2 + idx.val) =>
            (Tr.challengeFp2Vec P.H (InSitesRJ.inHeadBaseTrR lrV2 P s st) 15).1.getD j.val Fp2.zero)) :=
  pairE_map (SealedCoverRJ.siteCR lrV2 P t0 .inC 5 idx) s (traceStateAtRC lrV2 P s t0 .inC)
    (fun st => drawTrAt P.H (InSitesRJ.inHeadBaseTrR lrV2 P s st) (2 + idx.val))
    (fun st => fun j : Fin (2 + idx.val) =>
      (Tr.challengeFp2Vec P.H (InSitesRJ.inHeadBaseTrR lrV2 P s st) 15).1.getD j.val Fp2.zero) rfl rfl

/-- **The kind-5 IN-C site's run** is the extractor's pair at S's objects. -/
theorem inAlpha_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .inC 5)) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv (inBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv)
        (fun _ => some (2 + idx.val)) (inAlphaG R cfg idx.val) cs .inC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC 5 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  have hidx : idx.val < 13 := idx.isLt
  have hF : ∀ st, (inBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot
      st).run G = some (InSitesRJ.inHeadBaseTrR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st, ()) := fun st => by
    unfold inBaseF
    rw [inBaseOC_run, dSampleS_eq]
    rfl
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .inC (by decide), pairE_inAlpha]
  simp only [hF]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some, Option.map_some]
    have hfun : (fun j : Fin (2 + idx.val) =>
        ((InSitesRJ.inHeadBaseTrR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st).challengeFp2Vec (liftH G)
            (2 + idx.val)).1.getD j.val Fp2.zero)
        = fun j : Fin (2 + idx.val) => (Tr.challengeFp2Vec (liftH G) (InSitesRJ.inHeadBaseTrR lrV2
          (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st)
            15).1.getD j.val Fp2.zero := by
      funext j
      rw [challengeFp2Vec_getD_eq_squeeze _ _ _ _ j.isLt,
        challengeFp2Vec_getD_eq_squeeze _ _ _ _ (by have := j.isLt; omega)]
    exact congrArg (fun f => some (drawTrAt (liftH G) (InSitesRJ.inHeadBaseTrR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st) (2 + idx.val),
        badDigs (incAlphaBadAt cfg.P₀ idx.val f))) hfun

/-- **Each kind-5 IN-C site has a model meeting `SiteOkS`** at the run key (public pins: the domain pin and
`cfg.key.isSome`). -/
theorem inAlphaSiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 5)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .inC 5 idx M := by
  have hidx : idx.val < 13 := idx.isLt
  have pins := jFreshPinsS_of cfg v hd
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (inBaseF Lq R hR hWeights hIn hOut cfg dBase tok v hv) (fun _ => some (2 + idx.val)) (inAlphaG R cfg idx.val)
    hd hks .inC 5 idx (by decide) (fun cs G => inAlpha_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx)
    (e := 0) (fun cs G st _ => ?_) (fun cs G st t y h => inBaseOC_key G _ _ _ st t y h)
    (bF := inBaseB) (bS := 14) (fun cs x st => inBaseF_bounded Lq R hR hWeights hIn hOut cfg dBase tok v hv cs x st)
    (by unfold inBaseB; norm_num) (fun _ j hj => by cases hj; omega) (by norm_num)⟩
  exact disc_inBaseOC G cfg.key (le_trans (by norm_num) hL20) _ _ _ st (pins.stageLeaf _) (pins.stageNode _)

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site count; premise: it is the IN-C kind-5 count; conclusion: it is `13` and the largest
prefix (`2 + 12 = 14` draws) is below the `15` draws the extractor reads; failure control: `16` is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = cursorSiteCounts .inC 5
  honestAccepts n := n = 13 ∧ 2 + (n - 1) < 15 ∧ ¬ (16 < 15)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨cursorSiteCounts .inC 5, rfl, rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteInHeadJ
