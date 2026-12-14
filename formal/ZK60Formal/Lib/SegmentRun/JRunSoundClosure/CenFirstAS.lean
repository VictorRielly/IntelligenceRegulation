/-
Profile J v2 (D109), the reduction lane, FINDING 24 (the adaptive census at S), step 2: **S's joint first rung at a
prover-chosen statement** (the twin of `CenFirstA` at the rule-`lrV2` families).

* `aRS`, `aBTS`, `aJTS`: S's run record, block tower and joint tower read at the prover's statement (with
  `AdaptRelJ.aE`, `aB`, `aI`, `aSegs`, which do not depend on the leaf rule).
* `xJS`: the extracted joint-source table of a composed prefix computation (`CenSrcSJ.jointSrcVS`).
* **`hFirstJ_AS`**: for an adaptive prover `A : OC _ _ (ClsStmt Hdr × frames)` with `qa < 2^100` queries and a replay
  `PreOC` reading `(statement, frames)`, `Pr[RunAcc at the prover's statement ∧ W2GoodJS ∧ some wide site false of
  xJS … (A.bind PreOC)] ≤ qa·fjQ·2^-128 + fjC·2^-128`. Pointwise at `G` with `s = (A.run G).1`:
  `CenFjEvSJ.joint_first_of_runTraceS`, `CenFjSubSJ.jointFirstBad_sub_ev_jointS` at the fixed statement `s` (prover
  `advF A`, replay `fun fs => PreOC (s, fs)`), then `EvJointAS.ev_jointS_freeze`; the probability is
  `EvJointAS.ev_jointMS_prob_le` at `A`, evaluated by `QUnitsJ.jointFirst_tight_le_q100`. No added term.
* `hlink_AS`: wide claims true of `xJS` at every accepted trace give the census at the adaptive families.

Named inputs (uniform in the statement, as at v1): `hPreM`, `hPreW` (`jointFirstBad_sub_ev_jointS`'s `hPre_match`,
`hPre_w2` at every statement); `hPre_no_trace` at every `(statement, frames)`; `htg`, `hkJ`, `hnL`. None states a
soundness bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFjInstSJ`'s (the salted fits hold at `2^20`, fail at `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS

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
open scoped ENNReal

section Fam

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type} {β : Type}

/-- S's run record at the prover's statement. -/
def aRS (Vs : ClsStmt Hdr → PublicInstance PB) (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (A : OC (QB L) Dig (ClsStmt Hdr × β)) : (QB L → Dig) → RunSteps (SigAd.SigJ PB Vi p) :=
  fun G => iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G

/-- S's block tower at the prover's statement. -/
def aBTS (Vs : ClsStmt Hdr → PublicInstance PB) (A : OC (QB L) Dig (ClsStmt Hdr × β)) :
    (QB L → Dig) → ZK60.B6b.BlockTowerIface (SigAd.SigJ PB Vi p).TS (SigAd.SigJ PB Vi p).CS (SigAd.SigJ PB Vi p).Dig
      (SigAd.SigJ PB Vi p).SrcClaims (SigAd.SigJ PB Vi p).TowerProof :=
  fun G => iBTL (Vi := Vi) (p := p) lrV2 (Vs (A.run G).1) G

/-- S's joint tower at the prover's statement. -/
def aJTS (Vs : ClsStmt Hdr → PublicInstance PB) (A : OC (QB L) Dig (ClsStmt Hdr × β)) :
    (QB L → Dig) → ZK60.B6b.TowerIface (SigAd.SigJ PB Vi p).TS (SigAd.SigJ PB Vi p).CS (SigAd.SigJ PB Vi p).Dig
      (SigAd.SigJ PB Vi p).WideClaims (SigAd.SigJ PB Vi p).JointProof :=
  fun G => iJTL (Vi := Vi) (p := p) lrV2 (Vs (A.run G).1) G

end Fam

section First

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **S's extracted joint-source table** of a composed prefix computation `M` at `G`. -/
noncomputable def xJS (U : K) (tags : Role → MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) : ℕ → K :=
  jointSrcFlat U (jointSrcVS (K := K) tags L h64 hr (cutAt absAny (rootX (M.run G)) (M.runLog G).2)
    (rootX (M.run G)))

/-- **THE JOINT FIRST RUNG AT S AT A PROVER-CHOSEN STATEMENT.** -/
theorem hFirstJ_AS (hcardK : Fintype.card K = gP ^ 2)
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
    (hPreW : ∀ s G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2AS (Vs s).tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
        Vw2AS (Vs s).tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((advF A).runLog G).2 fr.nextRoot)
    (e2J : ℕ) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (aB Vs A) (aI Vs A) (aBTS Vs A)
        (aJTS Vs A) blocks (aSegs A) G
      ∧ W2GoodJS U (by omega) hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) e2J G
      ∧ ¬ ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G) (aB Vs A G)
            (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G),
          WideTrue U jcsEv (xJS U tg (by omega) hr (A.bind PreOC) G) T.wc)
      ≤ (qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 + ((fjC : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  have h64 : 64 ≤ L := by omega
  have hC : ∀ q, (forestJ1 (L := L) kJ hLJ).ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  have ac := auContract_S (L := L) h64
  refine (MeasureTheory.measure_mono ?_).trans
    ((ev_jointMS_prob_le U hbij h64 (by omega) (by omega) hr hL2 ac tg kJ e2J nL (forestJ1 (L := L) kJ hLJ) hC
      (fun _ _ => ⟨rfl, rfl⟩) A qa hA PreOC qPre hPre hPre_no_trace).trans
      (jointFirst_tight_le_q100 K hcardK qa qPre hqa hqPre))
  rintro G ⟨_, hW2, hbad⟩
  show Ev_jointMS U hbij h64 (by omega) hr hL2 _ tg kJ e2J nL (forestJ1 (L := L) kJ hLJ) (A.bind PreOC) G
  refine ev_jointS_freeze U hbij h64 (by omega) hr hL2 _ tg kJ e2J nL _ A PreOC (A.run G).1 G rfl ?_
  have hM1 := advF_bind_runLog A PreOC (A.run G).1 G rfl
  have hr1 : ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))).run G = (A.bind PreOC).run G := by
    have h1 := congrArg Prod.fst hM1
    rwa [OC.runLog_fst, OC.runLog_fst] at h1
  have hX : xJS U (Vs (A.run G).1).tags h64 hr ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))) G =
      xJS U tg h64 hr (A.bind PreOC) G := by
    unfold xJS
    rw [hr1, hM1, htg]
  have hbad' : ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G)
      (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1) G) (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G)
      (iBTL lrV2 (Vs (A.run G).1) G) (iJTL lrV2 (Vs (A.run G).1) G) blocks ((advF A).run G),
      WideTrue U jcsEv (xJS U (Vs (A.run G).1).tags h64 hr
        ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))) G) T.wc := by
    rw [hX, advF_run]
    exact hbad
  have hjb := joint_first_of_runTraceS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1)
    (advF A) e2J jcsEv (xJS U (Vs (A.run G).1).tags h64 hr ((advF A).bind (fun fs => PreOC ((A.run G).1, fs)))) G
    hW2 hbad'
  have hev := jointFirstBad_sub_ev_jointS U hU hbij hL384 hr hL2 ac key domain (Vs (A.run G).1) base hw (A.run G).1
    (Ics (A.run G).1) (advF A) (fun fs => PreOC ((A.run G).1, fs)) (hPreM (A.run G).1) (hPreW (A.run G).1) e2J
    (forestJ1 (L := L) (Vs (A.run G).1).jointKey hLJ) (fun _ _ => ⟨rfl, rfl⟩) () hLJ rfl G hjb
  rw [htg, hkJ, hnL] at hev
  exact hev

/-- **The link at S's adaptive families**: wide claims true of `xJS` at every accepted trace give the census. -/
theorem hlink_AS (U : K) (hU : U ^ 2 = algebraMap GF K 7) (h64 : 64 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (hEv : ∀ s G, (iRL lrV2 (Vs s) (Ics s) G).evalClaims = jEvalClaims)
    (tg : Role → MTag) (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8)))
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig)
    (hwT : ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G) (aB Vs A G)
      (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G), WideTrue U jcsEv (xJS U tg h64 hr M G) T.wc) :
    CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (aB Vs A) (aI Vs A) (aBTS Vs A)
      (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U tg h64 hr M) G := by
  intro T
  have he := T.heval
  have hE : (aRS Vs Ics A G).evalClaims = jEvalClaims := hEv _ G
  rw [hE, jEvalClaims_trace T, Option.some.injEq] at he
  obtain ⟨-, hinv, -⟩ := T.census_entries
  have hwt := hwT T
  rw [← he] at hwt
  exact censusTrue_of_wideTrue U hU jcsEv (xJS U tg h64 hr M G) T.c hinv hwt

end First

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `CenFjInstSJ`'s (the salted fits hold at `2^20` and fail at `0`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFjInstSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFjInstSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS
