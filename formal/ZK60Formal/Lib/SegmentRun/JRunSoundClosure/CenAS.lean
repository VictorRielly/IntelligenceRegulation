/-
Profile J v2 (D109), the reduction lane, FINDING 24 (the adaptive census at S), step 4: **the census bound at S at a
prover-chosen statement, from bundled census data** (the twin of `CenA` at the rule-`lrV2` families).

* `J7CensusAS`: `CenA.J7CensusA` at S: the IN-C contracts `RtIncLJ.RtIncL lrV2`, the run record, block tower and
  joint tower `CenFirstAS.aRS`, `aBTS`, `aJTS`, the W2 table `CenSrcSJ.Vw2AS`, the later-rung extractors `CenXSJ`'s
  `xLatS`, `xLatUS`, `xPair0S`, `W2GoodJS`, `replayR lrV2`, `verifyBaseR lrV2`, `LaterFactsES`; the salted fits
  `32 + 8·lanes ≤ L` (`hr`, `hL2`, `hL3`, `hLB`, `hLm`) are parameters (public geometry), as in `CenCenTSJ`. No field
  states a soundness bound.
* **`J7CensusAS.bound`**: `Pr[RunAcc ∧ ¬ CensusOK]` at S's adaptive families, with `ev = jcsEv` and
  `X = xJS U tg h64 hr (A.bind PreOC)`, is at most `(qa·fjQ·u + fjC·u) + (qa·capLJ·u + (bLJ + 18)·u + qa·u)`
  (`u = 2^-128`) for every `qa < 2^100`: `jopen_bound` of `CenFirstAS.hFirstJ_AS`, `CenLaterAS.hLaterJ_AS` and
  `CenFirstAS.hlink_AS`, then `QUnitsJ.laterJ_units_q100`. The adaptive lift adds `qa·u` (one unit per query) over
  the fixed-statement census term, exactly as at v1.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFirstAS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLaterAS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenAS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH (jcBlkJH jcQbJH jcBlkJH_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH (jcInst_blkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_canon_in)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsViJ jcsVoJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ (jcsEpsInJ jcsEpsOutJ jrun_knowledge_stagesJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn jsoEpsIn_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH (jso_bndIH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX (jso_canonX_in)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role JointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jso_bndO jsoEpsOut jsoEpsOut_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (JsoPcsA JsoPcsH jsoPO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO (jso_preSq26)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO (jcsPJ jcsGsJ jcsIcJ jrun_knowledge_stagesJO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_canon_out jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsj_outGeom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jcInst_blkCountH jcInst_hfitBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcInst_hPm jcCnt_sums w16shield_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep (jcInst_blkSq)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC hFirstJ_inst_tight)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC rhsJ_units εJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT (jcs_census_bound_J7_tight jrun_JH4F_closed_cen_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ laterJ_units totJT_le εJT_le_d105)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF forestOC_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open ZK60.Lib.SegmentRun.JTower (JFirst idxCnt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J hqBJ
  W2GoodJ hLaterJ_inst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU xPair0)

open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (hFirstJ_inst noCollB traceBindAbs traceFirstFromSq
  forestJ1 jointSrcV jointSrcFlat)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)

open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aI aBT aJT aSegs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (laterJ_units_q100)

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS LaterFactsES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (aRS aBTS aJTS xJS hFirstJ_AS hlink_AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLaterAS (hLaterJ_AS)

section CenAS

variable {PB : Type} {Vi : IncV} {p : RtPart}

open Classical in
/-- **The census data at an adaptive prover**: `CenDataJT.J7CensusT` uniform in the statement. Each field is an
instance fact (code, window, decode, replay or query-count fact, or a pin); no field states the census bound. -/
structure J7CensusAS {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    (L : ℕ) (U : K') (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    {Hdr : Type} (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB) (base : Entry (WireVerify.Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) : Type 1 where
  hcardK : Fintype.card K' = gP ^ 2
  hU : U ^ 2 = algebraMap GF K' 7
  hL384 : 384 ≤ L
  tg : Role → MTag
  kJ : Dig
  nL : ℕ
  htg : ∀ s, (Vs s).tags = tg
  hkJ : ∀ s, (Vs s).jointKey = kJ
  hnL : ∀ s, (Vs s).nttLog = nL
  hEv : ∀ s G, (iRL lrV2 (Vs s) (Ics s) G).evalClaims = jEvalClaims
  PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))
  qPre : ℕ
  hPre : ∀ o, (PreOC o).Bounded qPre
  hqPre : qPre ≤ 2 ^ 25
  hPre_no_trace : ∀ o G t (ht : t < ((PreOC o).runLog G).2.length) (P : List (QB L × Dig)),
    noCollB (P ++ ((PreOC o).runLog G).2.take t) = true →
    ((PreOC o).runLog G).2[t].1 ∉ (P ++ ((PreOC o).runLog G).2.take t).map Prod.fst →
    traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t) ((PreOC o).runLog G).2[t].1
      = none ∧
    traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t)
      ((PreOC o).runLog G).2[t].1 = none
  hPreM : ∀ s G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
      (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
    (PreOC (s, (advF A).run G)).run G = some (T.tr2, T.root, T.wc, fr)
  hPreW : ∀ s G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
      (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
    Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        ((advF A).runLog G).2 fr.nextRoot
  μ : Type
  ν : Type
  Qc : Type
  M₁ : Type
  M₂ : Type
  SxF : Type
  Q : Type
  [fμ : Fintype μ]
  [fQc : Fintype Qc]
  Jc : JFirst K' μ ν Qc M₁ M₂ SxF Q
  a₃F : ℕ
  labF : List UInt8
  mw : ℕ
  tsOf : SxF × (Qc → K') → List WTerm
  e2J : ℕ
  e3J : ℕ
  B2J : ℕ
  B3J : ℕ
  WfCen : UInt64 → ℕ
  a2 : ℕ
  b2a : ℕ
  a3 : ℕ
  b3a : ℕ
  kk : Option Dig
  eBJ : ℕ
  AJ : ℕ
  eAJ : ℕ
  aB : ℕ
  aP : ℕ
  hasMsgB : ℕ → Bool
  labB : ℕ → List UInt8
  relB : List (TItem × Dig) → Prop
  hmP : ℕ → Bool
  labP : ℕ → List UInt8
  dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K'
  dur : Fin (2 ^ s2J.codeLog) → K'
  dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K'
  dun : Fin (2 ^ s3J.codeLog) → K'
  dDn : Fin (2 ^ sBJ.codeLog) → K'
  dMn : Fin (2 ^ sBJ.codeLog) → K'
  Rcen : List UInt8 → Bool
  KsCen : Option Dig → Prop
  [decKsCen : DecidablePred KsCen]
  offCen : Option Dig → UInt64
  ιCen : Type
  stCen : ιCen → QB L
  hinjCen : Function.Injective stCen
  hstCen : ∀ c, decodeLink (stCen c).2.1 = none
  hWCen : ∀ k, 0 < WfCen k
  hW64Cen : ∀ k, WfCen k ≤ 2 ^ 64
  kB : Option Dig
  εmax : ℝ≥0∞
  sHd : ℕ
  nH : ℕ
  αCen : Type
  βCen : Type
  ArCen : OC (QB L) Dig αCen
  chsCen : αCen → List (ιCen × List (ForestJ.ItF Rcen KsCen L))
  fkCen : αCen → List (List UInt8)
  hAdvA : (advF A) = ArCen.bind (fun o => OC.ret (fkCen o))
  WdCen : RunFS.Wins Unit ιCen (ForestJ.ItF Rcen KsCen L) (QB L) Dig αCen
  hdCen : αCen → List (ForestJ.ItF Rcen KsCen L)
  hntt : 18 ≤ nL
  hp : Jc.p = gP
  heF : HEq Jc.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)
  hm2 : Jc.m2 = idxCnt Jc.t Jc.t
  ht0 : 0 < Jc.t
  ho0 : a2 ≤ b2a
  ho1 : b2a ≤ a3
  ho2 : a3 ≤ b3a
  ho3 : b3a ≤ aB
  ho4 : aB ≤ aP
  hcap : ljCapL K' s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax
  ha2 : 2 ≤ a2
  hM0 : hasMsgB 0 = true
  hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets"
  hmP0 : hmP 0 = true
  hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads"
  hs0 : 0 < sHd
  hshCen : HdShape hdCen (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) sHd (a2 - 1)
  hhbCen : ∀ a, ((hdCen a).flatMap (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen).items).length ≤ nH
  d2J : ℕ
  henc2 : Function.Injective (ljEncB (K := K') s2J hn2J)
  hd2 : MinDist (LinearMap.range (ljEncB (K := K') s2J hn2J)) d2J
  h22 : 2 * e2J < d2J
  hmca2 : MCA (LinearMap.range (ljEncB (K := K') s2J hn2J)) e2J B2J
  d3J : ℕ
  henc3 : Function.Injective (ljEncB (K := K') s3J hn3J)
  hd3 : MinDist (LinearMap.range (ljEncB (K := K') s3J hn3J)) d3J
  h23 : 2 * e3J < d3J
  hmca3 : MCA (LinearMap.range (ljEncB (K := K') s3J hn3J)) e3J B3J
  dBJ : ℕ
  hAJ : 1 ≤ AJ
  hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K') sBJ hnBJ)) eBJ AJ
  hencB : Function.Injective (ljEncB (K := K') sBJ hnBJ)
  hdB : MinDist (LinearMap.range (ljEncB (K := K') sBJ hnBJ)) dBJ
  h2B : 2 * eBJ < dBJ
  heBA : eBJ = eAJ
  hwinCen : IsLWinK2 Rcen KsCen stCen kB domain hL offCen WfCen
    (fun P' => ljCsF U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
      a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
    ((ljCsF U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
      a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
    εmax sHd (a2 - 1) WdCen hdCen ()
  hchsCen : ∀ o, ∃ h0, (WdCen.root (), h0) ∈ chsCen o ∧ WdCen.heads () o <+: h0
  ℓCen : ℕ
  hℓCen : ∀ o, ∀ q ∈ chsCen o, (q.2.flatMap (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen).items).length ≤ ℓCen
  nVCen : ℕ
  hnVCen : ∀ o, RunFS.fLen (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) (chsCen o) ≤ nVCen
  BCen : ℝ≥0∞
  hBCen : ∀ G o, RunFS.vTotF (ForestJ.forestJ Rcen KsCen L stCen hinjCen hstCen)
    (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) WdCen G [] (chsCen o) ≤ BCen
  qaLater : ℕ
  hArCen : ArCen.Bounded qaLater
  Vx : List (List UInt8) → OC (QB L) Dig βCen
  rW : List (List UInt8) → Dig
  r3f : List (List UInt8) → Dig
  rBf : List (List UInt8) → Dig
  rMf : List (List UInt8) → Dig
  TV : ℕ
  hCmV : ((advF A).bind Vx).Bounded TV
  XoCen : (QB L → Dig) → Prop
  hXoB : prH XoCen ≤ 0
  hFCen : ∀ G, RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G →
    ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) e2J G → ¬ XoCen G →
    ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
      (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      replayR lrV2 (liftH G) tg nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
      replayR lrV2 (liftH G) tg nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
      verifyBaseR lrV2 (liftH G) tg sBJ tail.third.nextRoot bB tail.base = some terminal →
      Nonempty (LaterFactsES Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ L Rcen KsCen offCen stCen hinjCen hstCen WfCen hWCen hW64Cen tg h64 hL2 hL3 hLB hLm kB kk
        a2 b2a a3 b3a aB aP WdCen () (ArCen.run G) (advF A) Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
        gens2 gens3 G)
  hεmax : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ
  hBle : BCen ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ
  hqL : qaLater ≤ qa
  hnV63 : nVCen + 1 ≤ 2 ^ 63
  hTV : TV ≤ qa + 2 ^ 63

attribute [instance] J7CensusAS.fμ J7CensusAS.fQc J7CensusAS.decKsCen

open Classical in
/-- **THE CENSUS BOUND AT A PROVER-CHOSEN STATEMENT** from the bundled data, for every `qa < 2^100`. -/
theorem J7CensusAS.bound {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    {L : ℕ} {U : K'} {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)}
    {h64 : 64 ≤ L} {hLJ : (startMsg (ascii jointOpening)).length ≤ L}
    {key : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L} {hL2 : 32 + 8 * s2J.lanes ≤ L}
    {hL3 : 32 + 8 * s3J.lanes ≤ L} {hLB : 32 + 8 * sBJ.lanes ≤ L} {hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L}
    {Hdr : Type} {Vs : ClsStmt Hdr → WireVerify.PublicInstance PB} {base : Entry (WireVerify.Layout PB)}
    {hw : Hdr → ClsHdrW} {Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p}
    {A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))} {qa : ℕ}
    (c : J7CensusAS L U hbij h64 hLJ key domain hL hr hL2 hL3 hLB hLm Vs base hw Ics A qa) (hA : A.Bounded qa) (hqa : qa < 2 ^ 100) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G
      ∧ ¬ CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U c.tg h64 hr (A.bind c.PreOC)) G)
      ≤ ((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ) := by
  have hF1 := hFirstJ_AS c.hcardK U c.hU hbij c.hL384 hr hL2 hLJ key domain Vs base hw Ics c.tg c.kJ c.nL c.htg c.hkJ
    c.hnL A qa hA hqa c.PreOC c.qPre c.hPre c.hqPre c.hPre_no_trace c.hPreM c.hPreW c.e2J
  have hL1 := hLaterJ_AS U c.hU hbij c.Jc c.a₃F c.labF c.mw c.tsOf c.e2J c.e3J c.B2J c.B3J c.WfCen c.a2 c.b2a
    c.a3 c.b3a c.kk c.eBJ c.AJ c.eAJ c.aB c.aP c.hasMsgB c.labB c.relB c.hmP c.labP h64 c.dVr c.dur c.dVn c.dun
    c.dDn c.dMn c.Rcen c.KsCen c.offCen c.stCen c.hinjCen c.hstCen c.hWCen c.hW64Cen key domain hL c.kB c.εmax
    c.sHd c.nH Vs base hw Ics c.tg c.nL c.htg c.hnL A c.ArCen c.chsCen c.fkCen c.hAdvA c.WdCen c.hdCen c.hntt
    c.hp c.heF c.hm2 c.ht0 c.ho0 c.ho1 c.ho2 c.ho3 c.ho4 c.hcap c.ha2 c.hM0 c.hl0 c.hmP0 c.hlP c.hs0 c.hshCen
    c.hhbCen c.henc2 c.hd2 c.h22 c.hmca2 c.henc3 c.hd3 c.h23 c.hmca3 c.hAJ c.hcaB c.hencB c.hdB c.h2B c.heBA
    hL2 hL3 hLB hLm c.hwinCen c.hchsCen c.ℓCen c.hℓCen c.nVCen c.hnVCen c.BCen c.hBCen c.qaLater
    c.hArCen c.Vx c.rW c.r3f c.rBf c.rMf c.TV c.hCmV c.XoCen 0 c.hXoB c.hFCen
  have hJ := jopen_bound
    (fun G => RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G)
    (fun G => CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U c.tg h64 hr (A.bind c.PreOC)) G)
    (fun G => ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G)
      (AdaptRelJ.aB Vs A G) (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G),
      WideTrue U jcsEv (xJS U c.tg h64 hr (A.bind c.PreOC) G) T.wc)
    (fun G => W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) c.e2J G)
    _ _
    (fun G _ hwT => hlink_AS U c.hU h64 hr key domain Vs base hw Ics c.hEv c.tg A (A.bind c.PreOC) G hwT)
    hF1 hL1
  refine hJ.trans (add_le_add le_rfl ?_)
  refine (laterJ_units_q100 qa c.qaLater c.nVCen c.TV hqa c.hqL c.hnV63 c.hTV c.εmax c.BCen 0 c.hεmax
    c.hBle).trans ?_
  rw [add_zero]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr c.hqL) _) _

end CenAS

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `CenFirstAS`'s (`CenFjInstSJ`'s: the salted fits hold at `2^20` and fail at `0`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFirstAS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFirstAS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenAS
