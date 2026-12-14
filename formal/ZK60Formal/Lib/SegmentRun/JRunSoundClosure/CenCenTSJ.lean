/-
Profile J v2 (D109), the reduction lane, item 4, part 2: **the census data at S and the census term's bound**
(twins of `Stages.CenDataJT.J7CensusT` and `TwinJTTV1.cenJ_le`).

* **`J7CensusTS`**: v1's census data at the rule-`lrV2` families (`iRL lrV2`, `iBTL lrV2`, `iJTL lrV2`, the IN-C
  contract `RtIncL lrV2`): `PreOC` and its facts, the later rungs' shapes, codes, windows at S's extractors
  (`xLatS`, `xLatUS`, `xPair0S`), the facts provider `hFCen` at `LaterFactsES` (`replayR lrV2`, `verifyBaseR lrV2`),
  the pins `hev : ev = jcsEv` and `hX : X = <census source at jointSrcVS>`, and J's numbers. The salted fits
  `32 + 8·lanes ≤ L` (joint source, W2, W3, BASE, BASE's mask) are parameters (public geometry) in place of v1's
  `8·lanes ≤ L` fields. Each field is an instance fact or a pin; no field states the census bound.
* **`cenJL_le`**: `Pr[RunAcc ∧ ¬ CensusOK] ≤ RunG.εCenJ qa` at S's families, by `CenCenSJ.jcs_census_bound_J7_tightS`
  and `ConstJT.laterJ_units` (v1's constant, unchanged).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFjInstSJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenCenSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.CenDataJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenCenTSJ

open scoped ENNReal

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

section CenT

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS jointSrcVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS LaterFactsES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenCenSJ (jcs_census_bound_J7_tightS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (laterJ_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)

open Classical in
/-- **The census data of the closed J7 run at S** (twin of `CenDataJT.J7CensusT` at the rule-`lrV2` families): the census premises of `KnowJTD.jrun_JH4F_closed_JT` with
`XoCen` of probability `0`. Each field is an instance fact (code, window, decode or query-count fact, or a pin); no
field states the census bound. -/
structure J7CensusTS {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (L : ℕ) (U : K') (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB) {Hdr : Type} (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L)
    (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') : Type 1 where
  PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))
  qPre : ℕ
  hPre : ∀ segs, (PreOC segs).Bounded qPre
  hqPre : qPre ≤ 2 ^ 25
  hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
    noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
    ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
    traceBindAbs (forestJ1 (L := L) V.jointKey hLJ)
      (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
    traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ)
      (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none
  hPre_match : ∀ G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
      (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
    (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr)
  hPre_w2 : ∀ G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
      (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
    Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars
      s2J.rows s2J.lanes hL2 ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
    Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars
      s2J.rows s2J.lanes hL2 (Adv.runLog G).2 fr.nextRoot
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
  hAdvA : Adv = ArCen.bind (fun o => OC.ret (fkCen o))
  WdCen : RunFS.Wins Unit ιCen (ForestJ.ItF Rcen KsCen L) (QB L) Dig αCen
  hdCen : αCen → List (ForestJ.ItF Rcen KsCen L)
  hntt : 18 ≤ V.nttLog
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
    (fun P' => ljCsF U hbij Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
      a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
      (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
    ((ljCsF U hbij Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
      a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
      (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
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
  hCmV : (Adv.bind Vx).Bounded TV
  XoCen : (QB L → Dig) → Prop
  hXoB : prH XoCen ≤ 0
  hFCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
      blocks (fun G => Adv.run G) G → ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G → ¬ XoCen G →
    ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
      (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      replayR lrV2 (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
      replayR lrV2 (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
      verifyBaseR lrV2 (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
      Nonempty (LaterFactsES Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ L Rcen KsCen offCen stCen hinjCen hstCen WfCen hWCen hW64Cen V.tags h64 hL2 hL3 hLB hLm kB kk
        a2 b2a a3 b3a aB aP WdCen () (ArCen.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
        gens2 gens3 G)
  hev : ev = jcsEv
  hX : X = fun G =>
      jointSrcFlat U (jointSrcVS (K := K') V.tags L h64 hr
        (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
          ((Adv.bind PreOC).runLog G).2)
        (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig))
  hεmax : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ
  hBle : BCen ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ
  hqL : qaLater ≤ qa
  hqL64 : qaLater + nVCen + 1 ≤ 2 ^ 64
  hTV : TV ≤ 2 ^ 64

attribute [instance] J7CensusTS.fμ J7CensusTS.fQc J7CensusTS.decKsCen

open Classical in
/-- **THE CENSUS TERM AT S IS AT MOST `εCenJ qa`** (twin of `TwinJTTV1.cenJ_le`). -/
theorem cenJL_le {K' : Type} [Field K'] [Fintype K'] [Algebra GF K'] (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (hcardK : Fintype.card K' = gP ^ 2) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB) {Hdr : Type} (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hEv : ∀ G, (iRL lrV2 V Ic G).evalClaims = jEvalClaims)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L)
    (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
    (c : J7CensusTS L U hbij h64 hLJ key domain hL V base hw s Ic Adv qa hr hL2 hL3 hLB hLm ev X) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) U ev X G) ≤ εCenJ qa := by
  rw [c.hev, c.hX]
  have hCen := jcs_census_bound_J7_tightS (U := U) (hU := hU) (hbij := hbij) (J := c.Jc) (a₃F := c.a₃F)
    (labF := c.labF) (mw := c.mw) (tsOf := c.tsOf) (e2J := c.e2J) (e3J := c.e3J) (B2J := c.B2J) (B3J := c.B3J)
    (Wf := c.WfCen) (a2 := c.a2) (b2a := c.b2a) (a3 := c.a3) (b3a := c.b3a) (kk := c.kk) (eBJ := c.eBJ)
    (AJ := c.AJ) (eAJ := c.eAJ) (aB := c.aB) (aP := c.aP) (hasMsgB := c.hasMsgB) (labB := c.labB) (relB := c.relB)
    (hmP := c.hmP) (labP := c.labP) (h64 := h64) (dVr := c.dVr) (dur := c.dur) (dVn := c.dVn) (dun := c.dun)
    (dDn := c.dDn) (dMn := c.dMn) (R := c.Rcen) (Ks := c.KsCen) (off := c.offCen) (st := c.stCen)
    (hinj := c.hinjCen) (hst := c.hstCen) (hW := c.hWCen) (hW64 := c.hW64Cen)
    (key := key) (domain := domain) (hL := hL) (kB := c.kB) (εmax := c.εmax) (sHd := c.sHd) (nH := c.nH)
    (V := V) (base := base) (hw := hw) (s := s) (Ic := Ic) (Adv := Adv) (Ar := c.ArCen) (chs := c.chsCen)
    (fk := c.fkCen) (hAdvA := c.hAdvA) (Wd := c.WdCen) (hd := c.hdCen) (hntt := c.hntt) (hp := c.hp) (heF := c.heF)
    (hm2 := c.hm2) (ht0 := c.ht0) (ho0 := c.ho0) (ho1 := c.ho1) (ho2 := c.ho2) (ho3 := c.ho3) (ho4 := c.ho4)
    (hcap := c.hcap) (ha2 := c.ha2) (hM0 := c.hM0) (hl0 := c.hl0) (hmP0 := c.hmP0) (hlP := c.hlP) (hs0 := c.hs0)
    (hsh := c.hshCen) (hhb := c.hhbCen) (henc2 := c.henc2) (hd2 := c.hd2) (h22 := c.h22) (hmca2 := c.hmca2)
    (henc3 := c.henc3) (hd3 := c.hd3) (h23 := c.h23) (hmca3 := c.hmca3) (hAJ := c.hAJ) (hcaB := c.hcaB)
    (hencB := c.hencB) (hdB := c.hdB) (h2B := c.h2B) (heBA := c.heBA) (hL2 := hL2) (hL3 := hL3) (hLB := hLB)
    (hLm := hLm) (hwin := c.hwinCen) (hchs := c.hchsCen) (ℓ := c.ℓCen) (hℓ := c.hℓCen) (nV := c.nVCen)
    (hnV := c.hnVCen) (B := c.BCen) (hB := c.hBCen) (qaLater := c.qaLater) (hAr := c.hArCen) (Vx := c.Vx)
    (rW := c.rW) (r3f := c.r3f) (rBf := c.rBf) (rMf := c.rMf) (TV := c.TV) (hCmV := c.hCmV) (Xo := c.XoCen)
    (εXo := 0) (hXoB := c.hXoB) (hF := c.hFCen) (hcardK := hcardK) (hL384 := hL384) (hr := hr) (hLJ := hLJ)
    (hEv := hEv) (qa := qa) (hAdv := hA) (hqa := hqa) (PreOC := c.PreOC) (qPre := c.qPre) (hPre := c.hPre)
    (hqPre := c.hqPre) (hPre_no_trace := c.hPre_no_trace) (hPre_match := c.hPre_match) (hPre_w2 := c.hPre_w2)
  have hlat := laterJ_units c.qaLater c.nVCen c.TV c.hqL64 c.hTV c.εmax c.BCen 0 c.hεmax c.hBle
  refine hCen.trans (add_le_add le_rfl (hlat.trans ?_))
  rw [add_zero]
  exact add_le_add (mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr c.hqL) _) _) le_rfl

end CenT

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFjInstSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFjInstSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenCenTSJ
