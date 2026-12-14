/-
Profile J v2 (D109), the reduction lane, the first rung, part 7: **the joint opening's first rung at S** (the twins of
`FirstJointJCov.hFirstJ_inst` and `FirstJointJT.hFirstJ_inst_tight` at the rule-`lrV2` families `FamLJ.iRL lrV2`,
`iBTL lrV2`, `iJTL lrV2`, the IN-C contract `RtIncLJ.RtIncL lrV2`, the salted extracted table `CenSrcSJ.jointSrcVS` and
W2 goodness `CenLatJSJ.W2GoodJS`).

* **`hFirstJ_instS`**: `Pr[RunAcc ∧ W2GoodJS ∧ some wide site false of X] ≤ qa·2^-100 + 2^-95`;
* **`hFirstJ_inst_tightS`**: the same at the evaluated bound `qa·fjQ·2^-128 + fjC·2^-128` (`fjC = 713033721`).

The authenticator is S's salted leaf `auLeaf lrV2OC.oc` with its contract `CenAuSJ.auContract_S`; it is internal to
the proof (the statement reads only the verifier). Premises: v1's (`PreOC` bounded, matching the run, keeping the W2
table, not tracing a bind or first round), with the salted fits `32 + 8·lanes ≤ L` for the joint source and W2 in
place of `8·lanes ≤ L` (public geometry; they hold at `L = 2^20`). None carries a conclusion. The constants are v1's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the evaluated constant is strictly below `1` and below `2^-95`, and the
fits hold at `L = 2^20`; failure control: the fit fails at `L = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjSubSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV sqDs idxOf)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn Close)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite projectWide projectWide_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcSqOC_run jcAbOC_run jcSqOC_bounded jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcRetB jcRet_run jcOB_some jcHOC jcDrawFieldOC jcDrawFieldsOC
  jcFoldRoundsOC jcChIdxOC jcAuthOC jcHOC_run jcDrawFieldOC_run jcDrawFieldsOC_run
  jcFoldRoundsOC_run jcChIdxOC_run jcAuthOC_run jcHOC_bounded jcDrawFieldOC_bounded
  jcDrawFieldsOC_bounded jcFoldRoundsOC_bounded jcChIdxOC_bounded jcAuthOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg jcDrawsOC jcDrawsOC_run jcDrawsOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard jcOBind jcOGuard_pos jcOGuard_neg jcOBind_run
  jcOBind_bounded jcChIdx_length jcMapM_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstBatchW_eq jcBatTail jcChFp2OC)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP rowBits dotK encCo divK divK_eq prod_rowBits eqW_eqP
  dotK_generatorWeights dotK_maskTargetAdd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (wEps wPts wSc wPairs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU wXL wXL_of_auth XEv xEv_bound genTarget_folded_tab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (neZero_gP)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (amtF dotK_firstW termAmt_toK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfUw)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J hsJ_role hnJ hcJ hqJ hrowsJ hmwJ hu2J h64J hhJ hfitJ hn2J
  JointFirstBad W2GoodJ firstJoint_w2_recv hFirstJ_of_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcsDyRead)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA (cutAt_any_lbl)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract oqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (XEvS xEvS_bound xLatS encS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS jointSrcUS Vw2AS srcColsS_link)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (iJTL_verify jointVerifyXR_ok_iff firstJointR_eq_some_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstJointR laterChainR srcColsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ (firstJointOCA_chain)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjSubSJ (jointFirstBad_sub_ev_jointS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (auContract_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC jointFirst_tight_le fjC_lt_one fjC_lt_cap)
open scoped ENNReal

section Inst

/-- **The first rung at S** (twin of `FirstJointJCov.hFirstJ_inst`). -/
theorem hFirstJ_instS {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2
          fr.nextRoot)
    (e2J : ℕ) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcVS (K := K) V.tags L (by omega) hr
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V) blocks
        (fun G => Adv.run G) G
      ∧ W2GoodJS U (by omega) hL2 key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
            (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G), WideTrue U jcsEv (X G) T.wc) ≤
      (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 := by
  intro A_xev r_xev X
  let C := forestJ1 (L := L) V.jointKey hLJ
  have hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  have hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1 :=
    fun _ _ => ⟨rfl, rfl⟩
  have hC_start : C.start () = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩) := rfl
  have ac := auContract_S (L := L) (by omega)
  exact hFirstJ_of_coverS U (by omega) hL2 key domain V base hw s Ic Adv e2J jcsEv X
    (Ev_jointS U hbij (by omega) (by omega) hr hL2 (auLeaf (lrV2OC (L := L)).oc) V.tags V.jointKey e2J V.nttLog C Adv
      PreOC)
    ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95)
    (fun G => jointFirstBad_sub_ev_jointS U hU hbij hL384 hr hL2 ac key domain V base hw s Ic Adv PreOC hPre_match
      hPre_w2 e2J C hC_link () hLJ hC_start G)
    (le_trans
      (ev_jointS_prob_le U hbij (by omega) (by omega) (by omega) hr hL2 ac V.tags V.jointKey e2J V.nttLog C hC hC_link
        Adv qa hAdv PreOC qPre hPre hPre_no_trace)
      (jointFirst_d105_le K hcardK qa qPre hqa hqPre))

/-- **The first rung at S at the evaluated bound** (twin of `FirstJointJT.hFirstJ_inst_tight`). -/
theorem hFirstJ_inst_tightS {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2AS V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2
          fr.nextRoot)
    (e2J : ℕ) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcVS (K := K) V.tags L (by omega) hr
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V) blocks
        (fun G => Adv.run G) G
      ∧ W2GoodJS U (by omega) hL2 key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
            (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G), WideTrue U jcsEv (X G) T.wc) ≤
      (qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 := by
  intro A_xev r_xev X
  let C := forestJ1 (L := L) V.jointKey hLJ
  have hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  have hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1 :=
    fun _ _ => ⟨rfl, rfl⟩
  have hC_start : C.start () = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩) := rfl
  have ac := auContract_S (L := L) (by omega)
  exact hFirstJ_of_coverS U (by omega) hL2 key domain V base hw s Ic Adv e2J jcsEv X
    (Ev_jointS U hbij (by omega) (by omega) hr hL2 (auLeaf (lrV2OC (L := L)).oc) V.tags V.jointKey e2J V.nttLog C Adv
      PreOC)
    ((qa : ENNReal) * ((fjQ : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 + ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128)
    (fun G => jointFirstBad_sub_ev_jointS U hU hbij hL384 hr hL2 ac key domain V base hw s Ic Adv PreOC hPre_match
      hPre_w2 e2J C hC_link () hLJ hC_start G)
    (le_trans
      (ev_jointS_prob_le U hbij (by omega) (by omega) (by omega) hr hL2 ac V.tags V.jointKey e2J V.nttLog C hC hC_link
        Adv qa hAdv PreOC qPre hPre hPre_no_trace)
      (jointFirst_tight_le K hcardK qa qPre hqa hqPre))

end Inst

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := L = 2 ^ 20
  honestAccepts L := ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < 1
    ∧ ((fjC : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 128 < (2⁻¹ : ENNReal) ^ 95
    ∧ (32 + 8 * sJ.lanes ≤ L ∧ 32 + 8 * s2J.lanes ≤ L) ∧ ¬ (32 + 8 * sJ.lanes ≤ 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((2 ^ 20 : ℕ) : nonVacuitySpec.Fixture), rfl, fjC_lt_one, fjC_lt_cap, fitsFj_2p20, fitsFj_0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ
