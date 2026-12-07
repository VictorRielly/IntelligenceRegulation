/-
Profile J v2 (D109), the reduction lane, the first rung, part 5: **the first rung's cover event at S and the
unpacking of an accepting run at S's families** (twins of `FirstJointJCov.Ev_joint` / `ev_joint_prob_le` and
`FirstJointJ.JointFirstBad` / `joint_first_of_runTrace` / `firstJoint_w2_recv` / `hFirstJ_of_cover`).

* **`Ev_jointS`**: v1's five-part cover event at S: the bad bind and bad first-round events at S's extracted tables
  (`CenSrcSJ.jointSrcVS`, `jointSrcUS`, `Vw2AS`), a collision, a fresh forest hit, and the salted extraction failure
  `CenXSJ.XEvS` at the joint source; the check is `jfCheckOCA au` at a contract authenticator;
* **`ev_jointS_prob_le`**: v1's bound on it, term by term (`CenFjBadSJ`'s `WideHit` bounds, the collision and fresh-hit
  bounds at `jfCheckOCA`'s query count, `xEvS_bound`, v1's `xEv_bound` constant);
* `gYP_joint_w2AS`, `firstJoint_w2_recvS`: the W2 message reader at `Vw2AS`;
* **`JointFirstBadS`**, **`joint_first_of_runTraceS`**: an accepting run at the rule-`lrV2` families (`FamLJ.iRL`,
  `iBTL`, `iJTL`) with `CenLatJSJ.W2GoodJS` and a false wide site, unpacked into `firstJointR lrV2`'s steps (through
  `CenVerSJ.iJTL_verify`, `jointVerifyXR_ok_iff`, `firstJointR_eq_some_iff`);
* `hFirstJ_of_coverS`: any event covering `JointFirstBadS` bounds the first rung's probability at S.

Premises: the authenticator contract and the salted fits `32 + 8·lanes ≤ L` for the joint source and W2 (public
geometry). None carries a conclusion. The constant is v1's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint source and W2 shapes fit at `L = 2^20` (the fits are
satisfiable at the deployed `L`); failure control: they fail at `L = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (XEvS xEvS_bound xLatS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS jointSrcUS Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (iJTL_verify jointVerifyXR_ok_iff firstJointR_eq_some_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstJointR laterChainR srcColsR)
open scoped ENNReal
open Finset

/-! ## 1. The cover event at S and its bound -/

section Ev

/-- Combined concrete cover event for `JointFirstBad`. -/
def Ev_jointS {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (G : QB L → Dig) : Prop :=
  let A_xev := Adv.bind PreOC
  let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
    fun res => match res with | some (_, root, _, _) => root | none => zeroDig
  let V_xev := jfCheckVA au tags kJoint nttLog
  let Ls := (jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G |>.2
  WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBindT U (jointSrcVS tags L h64 hr) tags C A_xev) G Ls ∨
  WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirstT U hbij (jointSrcVS tags L h64 hr) (jointSrcUS tags L h64 U hr)
      (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) hL48 tags kJoint e2J C A_xev) G Ls ∨
  (∃ a ∈ OC.queries G (jfCheckOCA au Adv PreOC tags kJoint nttLog),
    ∃ b ∈ OC.queries G (jfCheckOCA au Adv PreOC tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
  FreshHitQ (F_joint C) Ls ∨
  XEvS tags L h64 sJ.role sJ.lanes hr A_xev r_xev V_xev G

/-- Explicit probability bound on `Ev_joint`. -/
theorem ev_jointS_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (hL2 : 32 + 8 * s2J.lanes ≤ L) {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag)
    (kJoint : Dig) (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    let T := qa + qPre + 8700
    prH (Ev_jointS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C Adv PreOC) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) := by
  intro T
  have h1 := wideHit_badBindT_prob_le U hbij (jointSrcVS tags L h64 hr) hL48 hL106 ac tags kJoint nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).1)
  have h2 := wideHit_badFirstT_prob_le U hbij (jointSrcVS tags L h64 hr) (jointSrcUS tags L h64 U hr)
    (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) hL48 hL106 ac tags kJoint e2J nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).2)
  have h3 := collision_prob_le (jfCheckOCA au Adv PreOC tags kJoint nttLog) T
    (jfCheckOCA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have h4 := freshHitQ_prob_le_gen (jfCheckOCA au Adv PreOC tags kJoint nttLog) T
    (jfCheckOCA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (F_joint C) (fun n => 2 * n + 1) (card_F_joint_le C)
  have h5 := xEvS_bound tags L h64 sJ.role sJ.lanes hr (Adv.bind PreOC)
    (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
    (jfCheckVA au tags kJoint nttLog) T
    (jfCheckOCA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have hcov : Ev_jointS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C Adv PreOC = fun G =>
      WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBindT U (jointSrcVS tags L h64 hr) tags C (Adv.bind PreOC)) G
        ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirstT U hbij (jointSrcVS tags L h64 hr) (jointSrcUS tags L h64 U hr)
      (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      (∃ a ∈ OC.queries G (jfCheckOCA au Adv PreOC tags kJoint nttLog),
        ∃ b ∈ OC.queries G (jfCheckOCA au Adv PreOC tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
      FreshHitQ (F_joint C) ((jfCheckOCA au Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      XEvS tags L h64 sJ.role sJ.lanes hr (Adv.bind PreOC)
        (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
        (jfCheckVA au tags kJoint nttLog) G := rfl
  rw [hcov]
  refine le_trans (prH_or_le _ _) (le_trans (add_le_add h1
    (le_trans (prH_or_le _ _) (add_le_add h2
      (le_trans (prH_or_le _ _) (add_le_add h3
        (le_trans (prH_or_le _ _) (add_le_add h4 h5))))))) ?_)
  simp only [one_add_one_eq_two, add_assoc, le_refl]


end Ev

/-! ## 2. The W2 message reader at `Vw2AS` -/

section Recv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
variable {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)

/-- **The W2 message reader for `firstJoint`** (cutting at `"joint-classifier-w2-root-before-source-columns"`, then
re-cutting label-free inside `Vw2A`) equals the decoded `Vw2A` table of `A.runLog G` at `r`. -/
theorem gYP_joint_w2AS {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig) (e2J : ℕ) :
    ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
      (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars) (ljCol s2J.width s2J.pads hn2J)
        s2J.width (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2))
      (proverLog A ((A.runLog G).2 ++ R)) r.toList
      = fun n => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
          (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (A.runLog G).2 r)
          (rowBits s2J.rowVars (n / s2J.width)) (ljCol s2J.width s2J.pads hn2J (n % s2J.width)) := by
  rw [proverLog_runLog]
  unfold ZK60.B6b.gYlog
  rw [digOf?_toList]
  show (fun n => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
      (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2) r)
      (rowBits s2J.rowVars (n / s2J.width)) (ljCol s2J.width s2J.pads hn2J (n % s2J.width))) = _
  have hc : Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
      (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2) r
      = Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (A.runLog G).2 r := by
    show xLatS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (cutAt ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.absAny r
          (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2)) r
      = xLatS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (cutAt ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.absAny r (A.runLog G).2) r
    rw [cutAt_any_lbl]
  rw [hc]

/-- **Receiver claim identity for `firstJoint` from `W2GoodJ`**: `BatchGood` of `b2` on `Vw2A` gives `dotK` of the
outgoing `firstW` weights against the `gYlog` W2 message equal to `tg.toK U`. -/
theorem firstJoint_w2_recvS {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig)
    (e2J : ℕ) (wg : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) (tg : Fp2) (b2 : Batch)
    (hwt : b2.weights = firstW sJ wg ts sc eps point) (htg : b2.target = tg) (hwd : b2.width = s2J.width)
    (hl : b2.weights.length = b2.rows * b2.width)
    (hbg : BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) b2
      (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (A.runLog G).2 r)) :
    dotK U (firstW sJ wg ts sc eps point)
      (ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
        (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars) (ljCol s2J.width s2J.pads hn2J)
          s2J.width (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2))
        (proverLog A ((A.runLog G).2 ++ R)) r.toList) = tg.toK U := by
  rw [gYP_joint_w2AS U tags h64 hL2 A G R r e2J, ← hwt, ← htg]
  have hdot := ZK60.Lib.SegmentRun.JTowerSound.LaterNext.batchClaim_dotK U b2
    (fun r' c' => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
      (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (A.runLog G).2 r)
      (rowBits s2J.rowVars r') (ljCol s2J.width s2J.pads hn2J c')) hl
  rw [hwd] at hdot
  exact hdot.symm.trans hbg.2

end Recv

/-! ## 3. The unpacked first-rung bad event at S -/

section Defs

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
variable (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
  (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
  (Adv : OC (QB L) Dig (List (List UInt8))) (e2J : ℕ)

/-- **Unpacked first-rung bad event for J's joint tower**: an accepted `RunTrace` whose joint attachment decodes,
passes `bindJoint`, `firstJoint` (all fold/position/Merkle-auth/`firstBatchW` steps), and `laterChain`, whose W2 batch
`b2` satisfies `BatchGood` at `Vw2A`, yet at least one wide site claim in `T.wc` is false of `X G`. -/
def JointFirstBadS (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  ∃ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 : Batch) (terminal : Tr),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail)
      ∧ bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws)
      ∧ firstJointR lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2
      ∧ laterChainR lrV2 (liftH G) V.tags V.nttLog shield3bOutJointGeo.later fr.nextRoot b2 tail = some terminal
      ∧ T.trF = absorbTerminal (liftH G) trial terminal
      ∧ T.wc ≠ []
      ∧ (∃ tgt ts, claimBatch sJ.rowVars sJ.width true [(0, T.wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts)
          ∧ fr.fold.rounds.length = sJ.rowVars ∧ canon fr.fold.maskSum = true
          ∧ ∃ eps t1, drawField (liftH G)
              ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
                (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1)
          ∧ ∃ point ptarget t2 c', foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c')
          ∧ ∃ pos t3, Tr.challengeIndices (liftH G)
              (t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
              sJ.checks sJ.domain = some (pos, t3)
          ∧ pos.length = fr.cols.length
          ∧ ∃ gens, srcColsR lrV2 (liftH G) V.tags sJ T.root point pos fr.cols = some gens
          ∧ firstBatchW (liftH G) V.nttLog sJ sJ.maskWords s2J (jointT3 (liftH G) t3 ptarget gens)
              (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2)
      ∧ BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2 fr.nextRoot)
      ∧ ¬ WideTrue U ev (X G) T.wc

/-- **Unpacking `RunAcc ∧ W2GoodJS ∧ ¬ WideTrue`** at S's rule-`lrV2` joint tower (`iJTL lrV2`, through
`CenVerSJ.iJTL_verify` and `jointVerifyXR_ok_iff`). -/
theorem joint_first_of_runTraceS (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig)
    (hW2 : W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G)
    (hbad : ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
        (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G), WideTrue U ev (X G) T.wc) :
    JointFirstBadS U h64 hL2 key domain V base hw s Ic Adv e2J ev X G := by
  push Not at hbad
  obtain ⟨T, hnw⟩ := hbad
  have hJT : ZK60.B6b.jointVerify (iJTL lrV2 V G) T.root T.wc T.proof T.tr2 = some T.trF := T.hJ
  have hdecEx : ∃ fr tail, decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) := by
    have h1 := hJT
    unfold iJTL at h1
    unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify adaptJT at h1
    rcases hd : decodeJoint shield3bOutJointGeo T.proof with _ | ⟨fr, tail⟩
    · simp [hd] at h1
    · exact ⟨fr, tail, rfl⟩
  obtain ⟨fr, tail, hdec⟩ := hdecEx
  rw [iJTL_verify lrV2 V G T.root T.wc T.proof fr tail T.tr2 hdec] at hJT
  obtain ⟨fr', tail', trial, child, ws, b2, terminal, hdec', hbind, hfirst, hlater, hterm⟩ :=
    (jointVerifyXR_ok_iff lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.tr2 T.root T.wc T.proof
      T.trF).mp hJT
  dsimp only [attachmentCfg] at hdec' hbind hlater
  rw [hdec] at hdec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl⟩ := hdec'
  have hbg := hW2 T fr tail trial child ws b2 hdec hbind hfirst
  have hfj := (firstJointR_eq_some_iff lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root
    fr b2).mp hfirst
  dsimp only [attachmentCfg] at hfj
  exact ⟨T, fr, tail, trial, child, ws, b2, terminal, hdec, hbind, hfirst, hlater, hterm, hfj.1, hfj.2, hbg, hnw⟩

/-- **Probability lift for `hFirstJ`**: any event `Ev` covering `JointFirstBadS` (the unpacked `firstJoint` witness +
`W2GoodJ` + falsified wide site) with probability at most `εJf` yields the exact `hFirstJ` bound of
`JRunWide.jopen_bound_wide`. -/
theorem hFirstJ_of_coverS (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (Ev : (QB L → Dig) → Prop) (εJf : ℝ≥0∞)
    (hcov : ∀ G, JointFirstBadS U h64 hL2 key domain V base hw s Ic Adv e2J ev X G → Ev G)
    (hEv : prH Ev ≤ εJf) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V) blocks (fun G => Adv.run G) G
      ∧ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
            (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G), WideTrue U ev (X G) T.wc) ≤ εJf := by
  refine (MeasureTheory.measure_mono ?_).trans hEv
  rintro G ⟨-, hW2, hbad⟩
  exact hcov G (joint_first_of_runTraceS U h64 hL2 key domain V base hw s Ic Adv e2J ev X G hW2 hbad)

end Defs

/-! ## Non-vacuity -/

section NonVac

/-- The joint source and W2 shapes fit at `L = 2^20`. -/
theorem fitsFj_2p20 : 32 + 8 * sJ.lanes ≤ 2 ^ 20 ∧ 32 + 8 * s2J.lanes ≤ 2 ^ 20 := by decide

/-- Failure control: they do not fit at `L = 0`. -/
theorem fitsFj_0 : ¬ (32 + 8 * sJ.lanes ≤ 0) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := L = 2 ^ 20
  honestAccepts L := (32 + 8 * sJ.lanes ≤ L ∧ 32 + 8 * s2J.lanes ≤ L) ∧ ¬ (32 + 8 * sJ.lanes ≤ 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((2 ^ 20 : ℕ) : nonVacuitySpec.Fixture), rfl, fitsFj_2p20, fitsFj_0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ
