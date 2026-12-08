/-
Profile J v2 (D109), the reduction lane: **the guarded first rung at S under the widened prediction event `PredWR'`**
(the coordinator's ruling of about 15:36Z; `SBPw.PredWR'` adds the absorbed-data digests of the prover's first `qa`
queries to `PredWR`'s digest set).

* **`preWCS'`**: `RootFS.preWCS` guarded by `¬ PredWR' qa (rtRootS Vs A)` (a larger event, so its complement is
  smaller: `SBPw.predWR_le_predWR'`);
* **`hFirstJ_ASW`**: `CenFirstASE.hFirstJ_ASE` at `Pw := PredWR' qa (rtRootS Vs A)` with `hPreW` DISCHARGED by
  `preWCS'` (the census's own root reader): the joint first rung at S needs no `hPreW` premise.

No premise carries a conclusion. No probability bound beyond `hFirstJ_AS`'s; the guard's term
`Pr[PredWR'] ≤ (qa + qp)·(3·qa + 1)/2^256 ≤ qa·uJ` (`SBPw.predWR'_prob_le_256`, `predWR'_units`, `1 ≤ qa`) is charged
once by the assembly. The constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPw`'s (a member of `PredWR'` that is not a member of `PredWR`, its
bound below `1`, and the empty-log control), which is the event this module guards by.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjSubSP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PredWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstASE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RootFS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RootPw

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 jointSrcFlat noCollB traceBindAbs traceFirstFromSq
  R_J Ks_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aB aI aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run advF_bind_runLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointAS (Ev_jointMS ev_jointMS_prob_le ev_jointS_freeze)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA (rootX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ (joint_first_of_runTraceS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjSubSJ (jointFirstBad_sub_ev_jointS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (auContract_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (jointFirst_tight_le_q100)
open ZK60.ProtocolClassify (RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (aRS aBTS aJTS xJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjSubSP (jointFirstBad_sub_ev_jointSP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' predWR_le_predWR')
open ZK60.Lib.SegmentRun.JRunSoundClosure.RootFS (rtRootS preWCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstASE (hFirstJ_ASE)
open scoped ENNReal

section First

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **THE GUARDED `hPreW` AT S UNDER `PredWR'`.** -/
theorem preWCS' (U : K) (hL2 : 32 + 8 * s2J.lanes ≤ L) (h64 : 64 ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) :
    ∀ s G, (A.run G).1 = s →
      ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G)
        (iI (Vs s) G) (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      ¬ PredWR' qa (rtRootS Vs A) (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 →
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
        Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((advF A).runLog G).2 fr.nextRoot :=
  fun s G hs T fr tail hJ hnp => preWCS U hL2 h64 key domain Vs base hw Ics A qa hA PreOC s G hs T fr tail hJ
    (fun h => hnp (predWR_le_predWR' qa _ _ h))

/-- **THE JOINT FIRST RUNG AT S, GUARDED BY `PredWR'`, WITH `hPreW` DISCHARGED.** -/
theorem hFirstJ_ASW (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (htg : ∀ s, (Vs s).tags = tg) (hkJ : ∀ s, (Vs s).jointKey = kJ) (hnL : ∀ s, (Vs s).nttLog = nL)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) (hqa : qa < 2 ^ 100)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ o, (PreOC o).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ o G t (ht : t < ((PreOC o).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC o).runLog G).2.take t) = true →
      ((PreOC o).runLog G).2[t].1 ∉ (P ++ ((PreOC o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t) ((PreOC o).runLog G).2[t].1
        = none ∧
      traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t)
        ((PreOC o).runLog G).2[t].1 = none)
    (hPreM : ∀ s G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (e2J : ℕ) :
    prH (fun G : QB L → Dig =>
      (RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (aB Vs A) (aI Vs A) (aBTS Vs A)
        (aJTS Vs A) blocks (aSegs A) G
      ∧ W2GoodJS U (by omega) hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) e2J G
      ∧ ¬ ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G) (aB Vs A G)
            (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G),
          WideTrue U jcsEv (xJS U tg (by omega) hr (A.bind PreOC) G) T.wc)
      ∧ ¬ PredWR' qa (rtRootS Vs A) ((A.bind PreOC).runLog G).2)
      ≤ (qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 + ((fjC : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 :=
  hFirstJ_ASE hcardK U hU hbij hL384 hr hL2 hLJ key domain Vs base hw Ics tg kJ nL htg hkJ hnL A qa hA hqa PreOC
    (PredWR' qa (rtRootS Vs A)) qPre hPre hqPre hPre_no_trace hPreM
    (preWCS' U hL2 (by omega) key domain Vs base hw Ics A qa hA PreOC) e2J

end First

/-! ## Non-vacuity -/

/-- The guard event's non-vacuity (`SBPw`): a `PredWR'` member that is no `PredWR` member, the bound below `1`, and
the empty-log control. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPw.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPw.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RootPw
