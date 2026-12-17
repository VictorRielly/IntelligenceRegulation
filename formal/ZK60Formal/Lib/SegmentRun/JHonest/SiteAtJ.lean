/-
J8 completeness, the squeeze-freshness premise, part 21 (item 1 of the session-46 brief): **sites read from the state
at S**.

Every per-site model of `SiteTailJ.squeezeFreshSR_of_disc` starts with the tag-free state at its cursor
(`TagFreeStateSJ.stateAtS`), names an anchor transcript from that state (`F`), then draws (`SiteTailJ.anchorTail`).
This file composes state, anchor and draws once, so a per-cursor anchor model only proves its own four facts.

* **`stateAtSI_bounded`**: the state (behind the irreducible wrapper `stateAtSI`) asks at most `SiteStateJ.stateBudgetS` queries (the input plane, the start, the
  token tree, the joint source commitment and `28` tag-free steps at the honest sample's row counts `41` / `76` / `6`);
* `anchorS F cs c`: the input plane's tree (only to name the statement root `x`; its queries are free under the run
  key), then the state at `c`, then `F cs x st`; `siteS F step g cs c := anchorTail (anchorS F cs c) step g`;
* **`anchorS_run`**: at every active cursor the run is `F` at S's statement root (`dStmtS`) and the v2 run's state
  `traceStateAtRC lrV2` at S's objects (`dInstS`, `dSampleS`, `dT0R`);
* **`disc_anchorS`** / **`disc_siteS`**: disciplined from counter `0` under the run key `cfg.key` when `F` is
  disciplined from the state's counter at the run's state (only the domain pin remains, `FreshPinsJ.disc_stateAtS_key`);
* **`siteS_key`**: the site transcript carries `cfg.key` when `F` keeps the state's key (`SiteKeyJ.stateKeyS`, the public
  pin `cfg.key.isSome`);
* **`siteS_budget`**: fewer than `2^64` queries when `F` and the draw count are bounded below `2^40`;
* `none` sites: `noneS` (no query, no site) for the extractors that never name a transcript.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the state budget is the closed number `267,350,277` and below `2^64`;
failure control: `2^64` itself is not below `2^64`, so the budget bound is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteStateJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteKeyJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteAtJ

open ZK60 ZK60.Exec ZK60.Circuit ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC planeTreeOC_root planeTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (clsStartOC clsStartOC_bounded shdP_cin_depth)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startB startOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD pPlaneOC pPlaneOC_eq pPlaneOC_bounded_at)
open ZK60.Lib.SegmentRun.JPrivacy.QLJInst (jRows jPinned)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (startB_shield startB_const_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_bounded ret_bounded)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS stateAtS_run)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (stateAtJTF)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ (LogBelow)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC disc_obind disc_bind_free disc_ret disc_mono_e)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_planeTreeOC)
open ZK60.Lib.SegmentRun.JHonest.FreshPinsJ (jFreshPinsS_of disc_stateAtS_key)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (anchorTail anchorTail_run anchorTail_key anchorTail_bounded
  disc_anchorTail len_lt_of_bounded)
open ZK60.Lib.SegmentRun.JHonest.SiteStateJ (stateBudgetS stepBudgetS stateBudgetS_lt stateFromTF_bounded
  stepJTF_bounded incSB_shield blockSB_shield)
open ZK60.Lib.SegmentRun.JHonest.SiteKeyJ (stateKeyS)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE squeezeFreshSR_of_disc)
open ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ (JDeployedSqueezeFreshSR)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (SiteExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-! ## 1. The state's budget -/

/-- The honest sample's row counts at any statement with S's verdict. -/
theorem sampleD_rows (x : Dig) (d : ShieldSample.Draws) :
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv d).input.a.rows.length ≤ 41
      ∧ (∀ ch, ((sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv d).input.h ch).rows.length
          ≤ 76)
      ∧ (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv d).token.rows.length ≤ 6 := by
  have hr := jRows (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hWeights)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) tok
    (by rw [show (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).statement = R from cfg.hStmt₀]; exact hv) d
  obtain ⟨-, -, htr, hia, hih, -, -⟩ := jPinned
  rw [hia, hih, htr] at hr
  unfold sampleD
  exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

/-- **The tag-free trace's budget**, at an abstract configuration meeting J's stage budgets and a sample with J's row
counts. -/
theorem stateAtJTF_boundedS (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (lvTok : List (Array Dig))
    (s : NativeSample) (t0 : Tr) (c : Cursor) (hst : startB 1 C = 2097152)
    (hin : 2 + QLStageB.incSB 1 C 41 76 6 2 256 3 256 ≤ 104952)
    (hbk : ∀ k, 2 + QLBlockC.blockSB 1 C k ≤ 9368081)
    (hA : s.input.a.rows.length ≤ 41) (hH : ∀ ch, (s.input.h ch).rows.length ≤ 76) (hT : s.token.rows.length ≤ 6) :
    (stateAtJTF (lrV2OC (L := Lq)) C bad lvTok s t0 c).Bounded (2097152 + 28 * stepBudgetS) := by
  have hbd : (lrV2OC (L := Lq)).bd = 1 := rfl
  have hbk' : ∀ k, QLBlockC.blockSB (lrV2OC (L := Lq)).bd C k ≤ 9368079 := fun k => by
    have := hbk k
    rw [hbd]
    omega
  have hstep := fun c' st => stepJTF_bounded (L := Lq) C bad lvTok s 41 76 6 9368079 hA hH hT hbk' c' st
  have hw := stateFromTF_bounded _ _ hstep orderedCursors
  have hl : orderedCursors.length = 28 := by rw [RunInvariants.orderedCursors_length]; rfl
  unfold stateAtJTF
  refine OC.Bounded.mono (obind_bounded (startOC_bounded (lrV2OC (L := Lq)) C _ _ _ _ _) fun st0 => hw st0 c) ?_
  rw [hl, hbd, hst]
  unfold stepBudgetS
  omega

/-- The tag-free state behind an irreducible wrapper (keeps `OC.Bounded` from unfolding the state's trees when a bound
is matched; the run, discipline and key are read through `stateAtSI_eq`). -/
@[irreducible] noncomputable def stateAtSI (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    OC (QB Lq) Dig (Option (WireRun.RunState Committed)) :=
  stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c

theorem stateAtSI_eq (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    stateAtSI Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c
      = stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c := by
  unfold stateAtSI
  rfl

/-- **The tag-free state at S asks at most `stateBudgetS` queries**, at every coins and cursor. -/
theorem stateAtSI_bounded (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    (stateAtSI Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c).Bounded stateBudgetS := by
  rw [stateAtSI_eq]
  unfold stateAtS stateBudgetS
  rw [← pPlaneOC_eq (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
    (jTeCoinsToEpx cs.1.1.1.1)]
  refine OC.Bounded.bind (pPlaneOC_bounded_at (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
    (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1) 11 (shdP_cin_depth cfg.P₀.stageTag)) fun lv =>
    OC.Bounded.bind (clsStartOC_bounded _ _ _ _) fun t => ?_
  refine OC.Bounded.mono (OC.Bounded.bind (q := 2097152 + 28 * stepBudgetS)
    (tableTreeOC_bounded (lrV2OC (L := Lq)) _ _ _) fun lvTok => ?_) ?_
  · have hr := sampleD_rows R hR hWeights hIn hOut cfg tok v hv ((readRoot lv).getD zeroDig)
      (jInstallFullSaltedDrawsS dBase cs)
    refine stateAtJTF_boundedS Lq _ _ lvTok _ t c ?_ ?_ ?_ ?_ ?_ ?_
    · rw [startB_shield, startB_const_eq]
    · exact incSB_shield _
    · exact blockSB_shield _
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2
  · exact le_refl _

/-! ## 2. Anchors read from the state -/

section Anchor

variable {Y : Type}

/-- **An anchor read from the state at `c`**: the input plane's tree (naming the statement), the state, then `F`. -/
@[irreducible] noncomputable def anchorS
    (F : JFullSaltedCoins rJ tJ rB tB → Dig → WireRun.RunState Committed → OC (QB Lq) Dig (Option (Tr × Y)))
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) : OC (QB Lq) Dig (Option (Tr × Y)) :=
  (planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
      (jTeCoinsToEpx cs.1.1.1.1)).bind fun lv =>
    obind (stateAtSI Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) (F cs ((readRoot lv).getD zeroDig))

/-- **A site read from the state at `c`**: an anchor, then draws. -/
noncomputable def siteS
    (F : JFullSaltedCoins rJ tJ rB tB → Dig → WireRun.RunState Committed → OC (QB Lq) Dig (Option (Tr × Y)))
    (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    OC (QB Lq) Dig (Option (Tr × Finset Dig)) :=
  anchorTail (anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F cs c) step g

/-- The plane's stored levels name S's statement root. -/
theorem rootL_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (readRoot ((planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
      tok (jTeCoinsToEpx cs.1.1.1.1)).run G)).getD zeroDig = (dStmtS Lq hL20 R cfg tok v G cs).inRoot := by
  unfold dStmtS
  rw [planeTreeOC_root (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
    (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1)]

variable (F : JFullSaltedCoins rJ tJ rB tB → Dig → WireRun.RunState Committed → OC (QB Lq) Dig (Option (Tr × Y)))

/-- **The anchor's run**: `F` at S's statement and the v2 run's state at S's objects. -/
theorem anchorS_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) (hc : c ∈ orderedCursors) :
    (anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F cs c).run G
      = (traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c).bind
          fun st => (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G := by
  unfold anchorS
  rw [OC.run_bind, obind_run, stateAtSI_eq, stateAtS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs c hc,
    rootL_run Lq hL20 R cfg tok v G cs]

/-- **The anchor is disciplined from counter `0` under the run key** when `F` is, from the state's counter, at the run's
state and S's statement; only the domain pin remains. -/
theorem disc_anchorS (G : QB Lq → Dig) (hd : (startMsg cfg.domain).length ≠ 47) {e : ℕ}
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) (hc : c ∈ orderedCursors)
    (hF : ∀ st, traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c = some st →
      Disc cfg.key G (tcS st) e (oC fun a : Tr × Y => a.1.counter.toNat) (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st)) :
    Disc cfg.key G 0 e (oC fun a : Tr × Y => a.1.counter.toNat)
      (anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F cs c) := by
  have pins := jFreshPinsS_of cfg v hd
  unfold anchorS
  refine disc_bind_free (fun m => logBelow_planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
    (shdP_hrS cfg.P₀.stageTag hL20) G pins.planeLeaf pins.planeNode _ _) ?_
  rw [rootL_run Lq hL20 R cfg tok v G cs, stateAtSI_eq]
  have h := disc_obind (e2 := e) (cB := fun a : Tr × Y => a.1.counter.toNat)
    (disc_stateAtS_key Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G hd cs c)
    (f := F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot) fun st hst =>
      hF st (by rw [← stateAtS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs c hc]; exact hst)
  rw [Nat.zero_add] at h
  exact h

/-- **The anchor's transcript carries the run key** when `F` keeps the state's key (the public pin
`cfg.key.isSome`). -/
theorem anchorS_key (hks : cfg.key.isSome = true) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor)
    (hc : c ∈ orderedCursors)
    (hFk : ∀ st t y, (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = some (t, y) → t.key = st.transcript.key)
    (t : Tr) (y : Y) (h : (anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F cs c).run G = some (t, y)) :
    t.key = cfg.key := by
  rw [anchorS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F G cs c hc] at h
  obtain ⟨st, hst, hF⟩ := Option.bind_eq_some_iff.mp h
  exact (hFk st t y hF).trans (stateKeyS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hks G cs c st hst)

/-- **The anchor's budget.** -/
theorem anchorS_bounded {bF : ℕ} (hF : ∀ cs x st, (F cs x st).Bounded bF) (cs : JFullSaltedCoins rJ tJ rB tB)
    (c : Cursor) :
    (anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F cs c).Bounded ((2 ^ 11 + 2 ^ 11) + (stateBudgetS + bF)) := by
  unfold anchorS
  rw [← pPlaneOC_eq (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
    (jTeCoinsToEpx cs.1.1.1.1)]
  refine OC.Bounded.bind (t := 2 ^ 11 + 2 ^ 11) (q := stateBudgetS + bF) ?_ fun lv => ?_
  · exact pPlaneOC_bounded_at (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20)
      (shdP_hrS cfg.P₀.stageTag hL20) tok (jTeCoinsToEpx cs.1.1.1.1) 11 (shdP_cin_depth cfg.P₀.stageTag)
  · refine obind_bounded (a := stateBudgetS) (b := bF) ?_ fun st => ?_
    · exact stateAtSI_bounded Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c
    · exact hF cs ((readRoot lv).getD zeroDig) st

/-! ## 3. Sites read from the state -/

variable (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig)

/-- **The site's run**: the anchor at the v2 run's state, then the draws. -/
theorem siteS_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) (hc : c ∈ orderedCursors) :
    (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c).run G
      = ((traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c).bind
          fun st => (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G).bind fun a => (step a.2).map fun j =>
        (InstalledCover28Base.drawTrAt (liftH G) a.1 j, g a.2 (a.1.challengeFp2Vec (liftH G) j).1) := by
  unfold siteS
  rw [anchorTail_run, anchorS_run Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F G cs c hc]

theorem disc_siteS (G : QB Lq → Dig) (hd : (startMsg cfg.domain).length ≠ 47) {e : ℕ}
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) (hc : c ∈ orderedCursors)
    (hF : ∀ st, traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c = some st →
      Disc cfg.key G (tcS st) e (oC fun a : Tr × Y => a.1.counter.toNat) (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st)) :
    Disc cfg.key G 0 e (oC fun p : Tr × Finset Dig => p.1.counter.toNat)
      (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c) :=
  disc_anchorTail G cfg.key (le_trans (by norm_num) hL20) _ step g
    (disc_anchorS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F G hd cs c hc hF)

theorem siteS_key (hks : cfg.key.isSome = true) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor)
    (hc : c ∈ orderedCursors)
    (hFk : ∀ st t y, (F cs (dStmtS Lq hL20 R cfg tok v G cs).inRoot st).run G = some (t, y) → t.key = st.transcript.key)
    (tr : Tr) (B : Finset Dig)
    (h : (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c).run G = some (tr, B)) :
    tr.key = cfg.key :=
  anchorTail_key G cfg.key _ step g
    (anchorS_key Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F hks G cs c hc hFk) tr B h

/-- **The site's budget is below `2^64`** when `F` and the draw count are bounded below `2^40`. -/
theorem siteS_budget {bF bS : ℕ} (hF : ∀ cs x st, (F cs x st).Bounded bF) (hbF : bF < 2 ^ 40)
    (hs : ∀ y j, step y = some j → j ≤ bS) (hbS : bS < 2 ^ 40) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    (OC.queries G (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c)).length < 2 ^ 64 := by
  refine len_lt_of_bounded G (anchorTail_bounded _ step g
    (anchorS_bounded Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F hF cs c) hs) ?_
  have := stateBudgetS_lt
  unfold stateBudgetS stepBudgetS at this ⊢
  omega

end Anchor

/-! ## 4. Sites that never name a transcript -/

/-- The model of a site whose extractor never names a transcript. -/
def noneS : OC (QB Lq) Dig (Option (Tr × Finset Dig)) := .ret none

theorem disc_noneS (G : QB Lq → Dig) (k : Option Dig) :
    Disc k G 0 0 (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (noneS Lq) :=
  disc_ret _ fun _ hm => by cases hm

theorem noneS_key (G : QB Lq → Dig) (k : Option Dig) (tr : Tr) (B : Finset Dig) (h : (noneS Lq).run G = some (tr, B)) :
    tr.key = k := by cases h

theorem noneS_budget (G : QB Lq → Dig) : (OC.queries G (noneS Lq)).length < 2 ^ 64 := by
  unfold noneS
  rw [QLBase.queries_ret, List.length_nil]
  exact Nat.two_pow_pos 64

/-! ## 5. The per-site obligations and the premise -/

/-- **A site model meeting the four obligations** of `SiteTailJ.squeezeFreshSR_of_disc` at the run key: its run is
the site extractor's pair at S's objects, it is disciplined from counter `0`, its site transcripts carry `cfg.key`, and
it asks fewer than `2^64` queries. -/
def SiteOkS (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (M : JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig))) : Prop :=
  (∀ cs G, (M cs).run G = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)) ∧
  (∀ cs (G : QB Lq → Dig), Disc cfg.key G 0 0 (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (M cs)) ∧
  (∀ cs G tr B, (M cs).run G = some (tr, B) → tr.key = cfg.key) ∧
  (∀ cs (G : QB Lq → Dig), (OC.queries G (M cs)).length < 2 ^ 64)

/-- **The squeeze-freshness premise from one model per site.** -/
theorem squeezeFreshSR_of_siteOk
    (h : ∀ c kind idx, ∃ M, SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase (rJ := rJ) (tJ := tJ) (rB := rB) (tB := tB)
      tok v hv c kind idx M) :
    JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv (fun _ _ _ _ _ => False) := by
  choose M hM using h
  exact squeezeFreshSR_of_disc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv cfg.key
    (fun c kind idx cs => M c kind idx cs) (fun c kind idx cs G => (hM c kind idx).1 cs G)
    (fun c kind idx cs G => (hM c kind idx).2.1 cs G)
    (fun c kind idx cs G tr B hr => (hM c kind idx).2.2.1 cs G tr B hr)
    (fun c kind idx cs G => (hM c kind idx).2.2.2 cs G)

/-- **A site that never names a transcript** is met by `noneS`. -/
theorem siteOk_noneS (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hnone : ∀ (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig),
      pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
        (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) = none) :
    SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx
      (fun (_ : JFullSaltedCoins rJ tJ rB tB) => noneS Lq) :=
  ⟨fun cs G => (hnone cs G).symm, fun _ G => disc_noneS Lq G cfg.key, fun _ G tr B h => noneS_key Lq G cfg.key tr B h,
    fun _ G => noneS_budget Lq G⟩

/-- **A site read from the state is met by `siteS`** when its run is the extractor's pair and its anchor `F` is
disciplined, keeps the state's key and is bounded. -/
theorem siteOk_siteS {Y : Type}
    (F : JFullSaltedCoins rJ tJ rB tB → Dig → WireRun.RunState Committed → OC (QB Lq) Dig (Option (Tr × Y)))
    (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (hks : cfg.key.isSome = true) (c : Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind))
    (hc : c ∈ orderedCursors)
    (hrun : ∀ cs G, (siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c).run G
      = pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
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
    SiteOkS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv c kind idx
      (fun cs => siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g cs c) :=
  ⟨hrun, fun cs G => disc_mono_e (Nat.zero_le _)
      (disc_siteS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g G hd cs c hc (hF cs G)),
    fun cs G tr B h => siteS_key Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g hks G cs c hc (hFk cs G)
      tr B h,
    fun cs G => siteS_budget Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv F step g hFb hbF hs hbS G cs c⟩

/-- **An extractor whose transcript and context are maps of one option** has that option's map as its pair. -/
theorem pairE_map {α : Type} (E : SiteExtractor) (s : NativeSample) (o : Option α) (f : α → Tr) (p : α → E.PreCtx)
    (h1 : E.trOf s = o.map f) (h2 : E.prevOf s = o.map p) :
    pairE E s = o.map fun a => (f a, badDigs (E.bad (p a))) := by
  unfold pairE
  rw [h1, h2]
  cases o <;> rfl

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a budget; premise: it is `stateBudgetS`; conclusion: it is the closed number `267,350,277`
and below `2^64`; failure control: `2^64` is not below `2^64`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := b = stateBudgetS
  honestAccepts b := b = 267350277 ∧ b < 2 ^ 64 ∧ ¬ (2 ^ 64 : ℕ) < 2 ^ 64

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨stateBudgetS, rfl, by unfold stateBudgetS stepBudgetS; norm_num, stateBudgetS_lt, lt_irrefl _⟩

end ZK60.Lib.SegmentRun.JHonest.SiteAtJ
