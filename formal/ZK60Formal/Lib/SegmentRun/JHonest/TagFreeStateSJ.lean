/-
J8 completeness, the squeeze-freshness premise, part 4: **the tag-free state of the v2 run at S's actual objects, by
queries** (item 1 of the session-40 plan, completed at S).

`stateAtS`: the input plane (the privacy lane's `QLTokTree.planeTreeOC`, its root is the statement's salted input root
`honestRootS`), the start transcript (`QLStart.clsStartOC` at the configuration's domain, key and header writer), the
token table's tree (`QLOpen.tableTreeOC`, the IN-C stage's stored levels), then `TagFreeTraceJ.stateAtJTF` at the
oracle-free instance `instS cfg stmt` and the sample `QLTop.sampleD` at the statement.

* `dSampleS_eq`: S's sample is the privacy lane's `sampleD` at S's statement (`QLTop.smpD_eq`);
* **`stateAtS_run`**: `(stateAtS .. c).run G = traceStateAtRC lrV2 (dInstS ..) (dSampleS ..) (dT0R .. (dStmtS ..)) c`
  at every active cursor, at every oracle and coins: S's instance, S's sample and S's start transcript (the objects of
  `SealedFreshRJ.deployedCtxSR`). The IN-C data premise is `InOpenRJ.honestInDataR_S`; nothing else is assumed.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a stored level list with a root reads that root (the statement's root
slot); failure control: the empty level list has no root, so the statement falls back to `zeroDig`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TagFreeTraceJ
import ZK60Formal.Lib.SegmentRun.JHonest.SampleSJ
import ZK60Formal.Lib.SegmentRun.JHonest.InOpenRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ

open ZK60 ZK60.Exec ZK60.Circuit ZK60.J
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS honestRootS le64_of_le20S shdP_hrS
  jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (tokShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (planeTreeOC planeTreeOC_root)
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (clsStartOC clsStartOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD smpD_eq)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)
open ZK60.Lib.SegmentRun.JHonest.TagFreeTraceJ (stateAtJTF stateAtJTF_run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **S's sample is the privacy lane's `sampleD` at S's statement.** -/
theorem dSampleS_eq (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
      = sampleD R hR hWeights hIn hOut cfg tok (dStmtS Lq hL20 R cfg tok v G cs) hv (jInstallFullSaltedDrawsS dBase cs) :=
  have hStmt : (dInstS Lq hL20 R cfg tok v G cs).statement = R := cfg.hStmt₀
  smpD_eq R hR hWeights hIn hOut cfg (liftH G) tok (dStmtS Lq hL20 R cfg tok v G cs) hv (jInstallFullSaltedDrawsS dBase cs)
    (hStmt.symm ▸ hR) (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) (hStmt.symm ▸ hv)

/-- **The tag-free state of the v2 run at cursor `c`, by queries**, at coins `cs`. -/
noncomputable def stateAtS (cs : JFullSaltedCoins rJ tJ rB tB) (c : JRunInterface.Cursor) :
    OC (QB Lq) Dig (Option (WireRun.RunState Committed)) :=
  (planeTreeOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
      (jTeCoinsToEpx cs.1.1.1.1)).bind fun lv =>
  (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr)).bind fun t =>
  (tableTreeOC (lrV2OC (L := Lq)) (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr))).stageTag
      (tokShape (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr)))).depth
      (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr) hv
        (jInstallFullSaltedDrawsS dBase cs)).token).bind fun lvTok =>
  stateAtJTF lrV2OC (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr)))
    (shieldBad (instS cfg (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr))) lvTok
    (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, (readRoot lv).getD zeroDig, v⟩ : ClsStmt Hdr) hv
      (jInstallFullSaltedDrawsS dBase cs)) t c

/-- **The tag-free state model's run is the v2 run's state at S's objects**, at every active cursor. -/
theorem stateAtS_run (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (c : JRunInterface.Cursor) (hc : c ∈ JRunInterface.orderedCursors) :
    (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c).run G
      = traceStateAtRC lrV2 (dInstS Lq hL20 R cfg tok v G cs) (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c := by
  have hrt := planeTreeOC_root (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
    (shdP_hr cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1)
  have hD := InOpenRJ.honestInDataR_S Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs
  rw [dSampleS_eq] at hD ⊢
  unfold stateAtS
  rw [OC.run_bind, hrt, OC.run_bind, clsStartOC_run, OC.run_bind]
  exact stateAtJTF_run lrV2OC G (instS cfg (dStmtS Lq hL20 R cfg tok v G cs)) _ _ rfl hD _ c hc

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a stored level list; premise: one level holding one digest; conclusion: its root is that
digest, so the statement carries it, and (failure control) the empty level list has no root. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (Array Dig)
  premises lv := lv = [#[zeroDig]]
  honestAccepts lv := (readRoot lv).getD zeroDig = zeroDig ∧ readRoot lv = some zeroDig ∧ readRoot [] = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨[#[zeroDig]], rfl, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ
