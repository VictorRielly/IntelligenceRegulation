/-
J8 completeness, the squeeze-freshness premise, part 27 (item 3 of the session-47 brief, IN-C): **the IN-C kind-2
sites** (the four slot `pb-slot` absorbs).

Each IN-C kind-2 site `i < 4` is the slot-`i` transcript after the slot's draws and `absorb_u64("pb-slot", i)`
(`slotT2`), read from the prover's cursor at slot `i` (`SiteInCurJ`). By queries (`slotT2OC`): the draws, then one
absorb; **`slotT2OC_run`**, exact discipline (`discX_slotT2OC`), key, budget. The anchor `inC2F` is the cursor then
`slotT2OC`; its budget fits the cursor budget at slot `i + 1` (`loopB_snoc`: a slot asks at least its draws and one
more query), so at J every kind-2 anchor fits `104,954`. Bad set `{0}` (no oracle). **`inC2SiteOk`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C kind-2 count is `4` and every slot `< 4` has a successor
`≤ 4` (the cursor budget applies); failure control: slot `4` is not a kind-2 site.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInCurJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ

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
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (loopB jStPB slotPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC disc_mono_e disc_obind discX_bindT discX_ret discX_jOpsOC
  discX_jcChVecOC)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib.SegmentRun.JHonest.SiteAtJ
open ZK60.Lib.SegmentRun.JHonest.SiteInCurJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The `pb-slot` absorb by queries -/

section Model

variable {L : ℕ}

/-- **A slot's draws and `absorb_u64("pb-slot", s)` by queries.** -/
def slotT2OC (Q : BlockParams) (s : ℕ) (t : Tr) : OC (QB L) Dig (Option (Tr × Unit)) :=
  (jcChVecOC t (Q.draws s)).bind fun p =>
  (jOpsOC p.2 [.absorb labPbSlot (le64 (UInt64.ofNat s))]).bind fun t' => .ret (some (t', ()))

theorem slotT2OC_run (G : QB L → Dig) (Q : BlockParams) (s : ℕ) (t : Tr) :
    (slotT2OC Q s t).run G = some (slotT2 (liftH G) Q s t, ()) := by
  unfold slotT2OC
  rw [OC.run_bind, jcChVecOC_run, OC.run_bind, jOpsOC_run]
  rfl

theorem slotT2OC_bounded (Q : BlockParams) (s : ℕ) (t : Tr) :
    (slotT2OC (L := L) Q s t).Bounded (Q.draws s + (1 + 0)) := by
  unfold slotT2OC
  exact OC.Bounded.bind (jcChVecOC_bounded _ _) fun p =>
    OC.Bounded.bind (jOpsOC_bounded _ _ 1 le_rfl) fun _ => QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

theorem discX_slotT2OC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) (Q : BlockParams) (s : ℕ) (t : Tr) :
    DiscX k G t.counter.toNat (Q.draws s + (FreshLogJ.opSq [.absorb labPbSlot (le64 (UInt64.ofNat s))] + 0))
      (oC fun a : Tr × Unit => a.1.counter.toNat) (slotT2OC Q s t) := by
  unfold slotT2OC
  refine discX_bindT (c := fun p : List Fp2 × Tr => p.2.counter.toNat) (discX_jcChVecOC G k h47 t _) ?_
  refine discX_bindT (c := fun t : Tr => t.counter.toNat) (discX_jOpsOC G k h47 _ _) ?_
  exact discX_ret (G := G) _ fun _ hm => (Option.some.inj hm).symm

theorem disc_slotT2OC (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) (Q : BlockParams) (s : ℕ) (t : Tr) :
    Disc k G t.counter.toNat 0 (oC fun a : Tr × Unit => a.1.counter.toNat) (slotT2OC Q s t) :=
  disc_mono_e (Nat.zero_le _) (discX_slotT2OC G k h47 Q s t).disc

/-- The cursor budget grows by a whole slot at the end. -/
theorem loopB_snoc (P : BlockParams) (elog : ℕ → ℕ) : ∀ (i s : ℕ),
    loopB P elog (i + 1) s = loopB P elog i s + jStPB (atLog P (elog (s + i))) (s + i)
  | 0, s => by simp [loopB]
  | i + 1, s => by
    show jStPB (atLog P (elog s)) s + loopB P elog (i + 1) (s + 1)
      = (jStPB (atLog P (elog s)) s + loopB P elog i (s + 1)) + jStPB (atLog P (elog (s + (i + 1)))) (s + (i + 1))
    rw [loopB_snoc P elog i (s + 1), show s + 1 + i = s + (i + 1) by omega]
    omega

/-- **The kind-2 anchor fits the cursor budget at the next slot.** -/
theorem inCurB_step (C : NativeConfig) (i : ℕ) :
    inCurB C i + (incDraws C.input.pub i + (1 + 0)) ≤ inCurB C (i + 1) := by
  unfold inCurB
  rw [loopB_snoc]
  have hd : (atLog (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN (0 + i))).draws (0 + i)
      = incDraws C.input.pub i := by
    rw [Nat.zero_add]
    exact congrFun (QLStageB.bp_draws C.input (incCtx C.input.pub [])) i
  unfold jStPB slotPB
  rw [hd]
  omega

end Model

/-! ## 2. The kind-2 sites -/

/-- **The kind-2 IN-C site's pair** is a map of the cursor at its slot. -/
theorem pairE_inC2 (P : ShieldInstance) (t0 : Tr) (idx : Fin (cursorSiteCounts .inC 2)) (s : NativeSample) :
    pairE (SealedCoverRJ.siteCR lrV2 P t0 .inC 2 idx) s
      = (traceStateAtRC lrV2 P s t0 .inC).bind fun st => (inCurAt P s st idx.val).map fun cur =>
        (slotT2 P.H (atLog ((inInstanceVR lrV2 P).bp (incCtx (inInstanceVR lrV2 P).pub (inHeadAt P s st).draws))
          (incElog (inInstanceVR lrV2 P).pub (inInstanceVR lrV2 P).geo.bLogN idx.val)) idx.val cur.tr,
          badDigs ({0} : Finset shdP_K)) := by
  have hc : CollFireJ.collSlot .inC 2 idx.val = none := rfl
  show pairE (InCollRJ.inSiteCR lrV2 P t0 2 idx) s = _
  unfold InCollRJ.inSiteCR
  rw [hc]
  show pairE (InstalledCover28Base.unitZeroExtractor _) s = _
  rw [pairE_unitZero]
  dsimp only
  rw [inSlotCurR_eq]
  cases traceStateAtRC lrV2 P s t0 .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases inCurAt P s st idx.val <;> rfl

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- The kind-2 anchor at slot `i`: the cursor, then the slot's draws and `pb-slot`. -/
noncomputable def inC2F (i : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (x : Dig) (st : WireRun.RunState Committed) :
    OC (QB Lq) Dig (Option (Tr × Unit)) :=
  obind (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv i cs x st) fun a =>
    slotT2OC (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.bp
      (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2))
      (incElog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub
        (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.geo.bLogN i)) i a.1.tr

theorem inC2_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (idx : Fin (cursorSiteCounts .inC 2)) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
        (inC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val)
        (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) cs .inC).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC 2 idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  rw [siteS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv _ _ _ G cs .inC (by decide), pairE_inC2]
  unfold inC2F
  simp only [obind_run, inCurS_run, slotT2OC_run]
  cases traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) .inC with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases inCurAt (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
      st idx.val <;> rfl

/-- **Each kind-2 IN-C site has a model meeting `SiteOkS`** (public pins: the domain pin and `cfg.key.isSome`). -/
theorem inC2SiteOk (hd : (startMsg cfg.domain).length ≠ 47) (hks : cfg.key.isSome = true)
    (idx : Fin (cursorSiteCounts .inC 2)) :
    ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB) tok v hv
      .inC 2 idx M := by
  have hi : idx.val < 4 := idx.isLt
  refine ⟨_, siteOk_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv
    (inC2F Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val)
    (fun _ => some 0) (fun _ _ => badDigs ({0} : Finset shdP_K)) hd hks .inC 2 idx (by decide)
    (fun cs G => inC2_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs idx) (e := 0)
    (fun cs G st _ => ?_) (fun cs G st t y h => ?_) (bF := 104954) (bS := 0) (fun cs x st => ?_)
    (by norm_num) (fun _ j hj => by cases hj; exact le_rfl) (by norm_num)⟩
  · unfold inC2F
    exact disc_obind (disc_inCurS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hd G _ cs _ st)
      fun a _ => disc_slotT2OC G cfg.key (le_trans (by norm_num) hL20) _ _ _
  · unfold inC2F at h
    rw [obind_run] at h
    obtain ⟨a, ha, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [slotT2OC_run] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    exact (RunReadyInv.challengeFp2Vec_key _ _ _).trans
      (inCurS_key Lq R hR hWeights hIn hOut cfg dBase tok v hv G _ cs _ st a ha)
  · have h1 := inCurB_step (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) idx.val
    have h2 := inCurB_le (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (idx.val + 1) (by omega)
    have hA : (inCurS Lq R hR hWeights hIn hOut cfg dBase tok v hv idx.val cs x st).Bounded
        (inCurB (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))) idx.val) := by
      unfold inCurS
      exact inCurOC_bounded _ _ _ st idx.val
    unfold inC2F
    refine OC.Bounded.mono (obind_bounded hA fun a => ?_) (le_trans h1 h2)
    have hb := slotT2OC_bounded (L := Lq) (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.bp
      (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2))
      (incElog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub
        (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.geo.bLogN idx.val)) idx.val a.1.tr
    have hd' : (atLog ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.bp
        (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2))
        (incElog (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub
          (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.geo.bLogN idx.val)).draws idx.val
        = incDraws (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub idx.val :=
      congrFun (QLStageB.bp_draws _ (incCtx (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).input.pub a.2)) idx.val
    rw [hd'] at hb
    exact hb

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site count; premise: it is the IN-C kind-2 count; conclusion: it is `4` and every slot
below it has a successor `≤ 4` (so the cursor budget at J applies); failure control: slot `4` is not a kind-2 site. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = cursorSiteCounts .inC 2
  honestAccepts n := n = 4 ∧ (∀ i < n, i + 1 ≤ 4) ∧ ¬ (4 < n)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨cursorSiteCounts .inC 2, rfl, rfl, fun i hi => by change i < 4 at hi; omega, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.SiteInSlotJ
