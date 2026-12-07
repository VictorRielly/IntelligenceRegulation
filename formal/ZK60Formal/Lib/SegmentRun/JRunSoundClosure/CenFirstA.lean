/-
Profile J (`w16b6j-dev-v1`), adaptive census, step 2: **the joint first rung at a prover-chosen statement**.

* `rootX`, `xJ`: the extracted joint-source table of a composed prefix computation (`KnowJT`'s `X`, named).
* **`hFirstJ_A`**: for an adaptive prover `A : OC _ _ (ClsStmt Hdr × frames)` with `qa < 2^100` queries and a replay
  `PreOC` reading `(statement, frames)`, the probability that J's run is accepted at the prover's statement, the W2
  batch is good there, and some wide site is false of `xJ … (A.bind PreOC)` is at most `qa·fjQ·2^-128 + fjC·2^-128`.
  Proof: pointwise, at `G` with `s = (A.run G).1`, `FirstJointJ.joint_first_of_runTrace` and
  `FirstJointJCov.jointFirstBad_sub_ev_joint` at the fixed statement `s` (prover `advF A`, replay
  `fun fs => PreOC (s, fs)`), then `EvJointA.ev_joint_freeze`; the probability is `EvJointA.ev_jointM_prob_le` at
  `A`, evaluated by `QUnitsJ.jointFirst_tight_le_q100`.
* `hlink_A`: wide claims true of `xJ` at every accepted trace give the census at the adaptive families.

Named inputs (the J7 instance lane's, uniform in the statement): `hPreM`, `hPreW` are `jointFirstBad_sub_ev_joint`'s
`hPre_match`, `hPre_w2` at every statement `s` (prover `advF A`, replay `fun fs => PreOC (s, fs)`); `hPre_no_trace`
at every `(statement, frames)`; `htg`, `hkJ`, `hnL`: the public instance's tags, joint key and NTT size do not depend
on the statement. None states a soundness bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `EvJointA`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (s2J joint_first_of_runTrace)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 jointSrcV jointSrcFlat jointFirstBad_sub_ev_joint
  noCollB traceBindAbs traceFirstFromSq R_J Ks_J)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (W2GoodJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (jointFirst_tight_le_q100)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open scoped ENNReal

section First

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- The root a replay result names (`zeroDig` for none). -/
def rootX (res : Option (Tr × Dig × List SiteJ × LaterP)) : Dig :=
  match res with
  | some (_, root, _, _) => root
  | none => zeroDig

/-- **The extracted joint-source table** of a composed prefix computation `M` at `G` (`KnowJT`'s `X`). -/
noncomputable def xJ (U : K) (tags : Role → MTag) (h64 : 64 ≤ L)
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) : ℕ → K :=
  jointSrcFlat U (jointSrcV tags L h64 U (cutAt absAny (rootX (M.run G)) (M.runLog G).2) (rootX (M.run G)))

/-- **THE JOINT FIRST RUNG AT A PROVER-CHOSEN STATEMENT.** -/
theorem hFirstJ_A (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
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
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBT (Vs s) G) (iJT (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPreW : ∀ s G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
        (iBT (Vs s) G) (iJT (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A (Vs s).tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows
          (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
        Vw2A (Vs s).tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows ((advF A).runLog G).2
          fr.nextRoot)
    (e2J : ℕ) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A)
        (aJT Vs A) blocks (aSegs A) G
      ∧ W2GoodJ U (by omega) key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) e2J G
      ∧ ¬ ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aR Vs Ics A G) (aB Vs A G)
            (aI Vs A G) (aBT Vs A G) (aJT Vs A G) blocks (aSegs A G),
          WideTrue U jcsEv (xJ U tg (by omega) (A.bind PreOC) G) T.wc)
      ≤ (qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 + ((fjC : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  have h64 : 64 ≤ L := by omega
  have hC : ∀ q, (forestJ1 (L := L) kJ hLJ).ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  refine (MeasureTheory.measure_mono ?_).trans
    ((ev_jointM_prob_le U hbij h64 (by omega) (by omega) tg kJ e2J nL (forestJ1 (L := L) kJ hLJ) hC
      (fun _ _ => ⟨rfl, rfl⟩) A qa hA PreOC qPre hPre hPre_no_trace).trans
      (jointFirst_tight_le_q100 K hcardK qa qPre hqa hqPre))
  rintro G ⟨_, hW2, hbad⟩
  show Ev_jointM U hbij h64 (by omega) tg kJ e2J nL (forestJ1 (L := L) kJ hLJ) (A.bind PreOC) G
  refine ev_joint_freeze U hbij h64 (by omega) tg kJ e2J nL _ A PreOC (A.run G).1 G rfl ?_
  have hM1 := advF_bind_runLog A PreOC (A.run G).1 G rfl
  have hr1 : ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))).run G = (A.bind PreOC).run G := by
    have h1 := congrArg Prod.fst hM1
    rwa [OC.runLog_fst, OC.runLog_fst] at h1
  have hX : xJ U (Vs (A.run G).1).tags h64 ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))) G =
      xJ U tg h64 (A.bind PreOC) G := by
    unfold xJ
    rw [hr1, hM1, htg]
  have hbad' : ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw (A.run G).1) G)
      (iR (Vs (A.run G).1) (Ics (A.run G).1) G) (iB (Vs (A.run G).1) G) (iI (Vs (A.run G).1) G)
      (iBT (Vs (A.run G).1) G) (iJT (Vs (A.run G).1) G) blocks ((advF A).run G),
      WideTrue U jcsEv (xJ U (Vs (A.run G).1).tags h64
        ((advF A).bind (fun fs => PreOC ((A.run G).1, fs))) G) T.wc := by
    rw [hX, advF_run]
    exact hbad
  have hjb := joint_first_of_runTrace U h64 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1)
    (advF A) e2J jcsEv (xJ U (Vs (A.run G).1).tags h64 ((advF A).bind (fun fs => PreOC ((A.run G).1, fs)))) G
    hW2 hbad'
  have hev := jointFirstBad_sub_ev_joint U hU hbij hL384 key domain (Vs (A.run G).1) base hw (A.run G).1
    (Ics (A.run G).1) (advF A) (fun fs => PreOC ((A.run G).1, fs)) (hPreM (A.run G).1) (hPreW (A.run G).1) e2J
    (forestJ1 (L := L) (Vs (A.run G).1).jointKey hLJ) (fun _ _ => ⟨rfl, rfl⟩) () hLJ rfl G hjb
  rw [htg, hkJ, hnL] at hev
  exact hev

/-- **The link at the adaptive families**: wide claims true of `xJ` at every accepted trace give the census. -/
theorem hlink_A (U : K) (hU : U ^ 2 = algebraMap GF K 7) (h64 : 64 ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (hEv : ∀ s G, (iR (Vs s) (Ics s) G).evalClaims = jEvalClaims)
    (tg : Role → MTag) (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8)))
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig)
    (_hacc : RunAcc (aE (fun s => entryAt base domain key hw s) A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A)
      (aJT Vs A) blocks (aSegs A) G)
    (hwT : ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aR Vs Ics A G) (aB Vs A G)
      (aI Vs A G) (aBT Vs A G) (aJT Vs A G) blocks (aSegs A G), WideTrue U jcsEv (xJ U tg h64 M G) T.wc) :
    CensusOK (aE (fun s => entryAt base domain key hw s) A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A)
      (aJT Vs A) blocks (aSegs A) U jcsEv (xJ U tg h64 M) G := by
  intro T
  have he := T.heval
  have hE : (aR Vs Ics A G).evalClaims = jEvalClaims := hEv _ G
  rw [hE, jEvalClaims_trace T, Option.some.injEq] at he
  obtain ⟨-, hinv, -⟩ := T.census_entries
  have hwt := hwT T
  rw [← he] at hwt
  exact censusTrue_of_wideTrue U hU jcsEv (xJ U tg h64 M G) T.c hinv hwt

end First

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `EvJointA`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := EvJointA.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := EvJointA.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstA
