/-
Profile J v2 (D109), lane J7b, option (a) of FINDING J7b-cen1 (the coordinator's ruling of about 12:21Z): **the census
data with the census window at the joint tower's root** (`J7CenOpW`, the replacement of `CenOpAS.J7CenOpS` as the
final theorem's `co`).

`J7CenOpS.hwinCen` roots the census window at the run's start `(kB, startMsg domain)` (`domain = cfg.domain` at the
final instance), while the joint tower's transcript starts at `Tr.newTagged (ascii jointOpening) kJ`; its facts provider
`hFCen` then needs the window chain to carry the joint tower's states, which no collision-free oracle allows.

* **`J7CenOpW`**: `J7CenOpS` without the field `kB`; `hwinCen` is `IsLWinK2 … (some kJ) (ascii jointOpening) hLJ …`
  (the structure's own fit `hLJ`), `hFCen`'s `LaterFactsES` at key `some kJ`;
* **`J7CenOpW.bound`**: `J7CenOpS.bound`'s bound, by `SBCw.hLaterJ_ASW` at `dW := ascii jointOpening`, `hLW := hLJ`,
  `kB := some kJ` (the first rung and the link unchanged: `CenFirstAS.hFirstJ_AS`, `CenOpAS.hlink_ASa`).

No premise carries a conclusion. No new probability bound; the bound is `J7CenOpS.bound`'s, the constant does not
change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the window root's start message fits `L = 2^20` and is not the run's
(`startMsg (ascii jointOpening) ≠ startMsg jRunDomainBytes`); failure control: the fit fails at `L = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenOpAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCo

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

open ZK60.Lib.SegmentRun.JHonest.WideExec (projectWide censusIsIndexed censusIsIndexed_iff projectWide_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ljCodeJ hcapJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)

open ZK60.Lib.SegmentRun.JRunSoundClosure.CenOpAS (cardK_of_bij hlink_ASa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCw (hLaterJ_ASW)

/-! ## 1. The census data with the window at the joint root -/

section Op

variable {PB : Type} {Vi : IncV} {p : RtPart}

open Classical in
/-- **The census data at S with the census window at the joint tower's root** (`CenOpAS.J7CenOpS` with the field `kB`
removed and the window `hwinCen` rooted at `(some kJ, startMsg (ascii jointOpening))`, the start of the joint tower's
transcript `Tr.newTagged (ascii jointOpening) kJ`; the facts provider `hFCen` at the same key `some kJ`). Every other
field is `J7CenOpS`'s. -/
structure J7CenOpW {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    (L : ℕ) (U : K') (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    {Hdr : Type} (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB) (base : Entry (WireVerify.Layout PB))
    (hw : Hdr → ClsHdrW) (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (tg : Role → MTag) (kJ : Dig) (nL : ℕ)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) : Type 1 where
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
  WfCen : UInt64 → ℕ
  a2 : ℕ
  b2a : ℕ
  a3 : ℕ
  b3a : ℕ
  kk : Option Dig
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
  hp : Jc.p = gP
  heF : HEq Jc.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)
  hm2 : Jc.m2 = idxCnt Jc.t Jc.t
  ht0 : 0 < Jc.t
  ho0 : a2 ≤ b2a
  ho1 : b2a ≤ a3
  ho2 : a3 ≤ b3a
  ho3 : b3a ≤ aB
  ho4 : aB ≤ aP
  ha2 : 2 ≤ a2
  hM0 : hasMsgB 0 = true
  hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets"
  hmP0 : hmP 0 = true
  hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads"
  hs0 : 0 < sHd
  hshCen : HdShape hdCen (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) sHd (a2 - 1)
  hhbCen : ∀ a, ((hdCen a).flatMap (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen).items).length ≤ nH
  hwinCen : IsLWinK2 Rcen KsCen stCen (some kJ) (ascii jointOpening) hLJ offCen WfCen
    (fun P' => ljCsF U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) WfCen
      a2 b2a a3 b3a kk (ljRad sBJ) hqBJ (2 ^ sBJ.codeLog) (ljRad sBJ) aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
    ((ljCsF U hbij Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
      s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog) (2 ^ s3J.codeLog) WfCen
      a2 b2a a3 b3a kk (ljRad sBJ) hqBJ (2 ^ sBJ.codeLog) (ljRad sBJ) aB aP hasMsgB labB relB hmP labP (advF A)
      (xLatS tg L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS tg L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS tg L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS tg L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S tg L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S tg L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
    (((capLJ : ℕ) : ℝ≥0∞) * uJ) sHd (a2 - 1) WdCen hdCen ()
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
  hFCen : ∀ G, RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G →
    ¬ W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) (ljRad s2J) G →
    ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
      (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      replayR lrV2 (liftH G) tg nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
      replayR lrV2 (liftH G) tg nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
      verifyBaseR lrV2 (liftH G) tg sBJ tail.third.nextRoot bB tail.base = some terminal →
      Nonempty (LaterFactsES Jc a₃F labF nL ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ L Rcen KsCen offCen stCen hinjCen hstCen WfCen hWCen hW64Cen tg h64 hL2 hL3 hLB hLm (some kJ) kk
        a2 b2a a3 b3a aB aP WdCen () (ArCen.run G) (advF A) Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
        gens2 gens3 G)
  hBle : BCen ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ
  hqL : qaLater ≤ qa
  hnV63 : nVCen + 1 ≤ 2 ^ 63
  hTV : TV ≤ qa + 2 ^ 63

attribute [instance] J7CenOpW.fμ J7CenOpW.fQc J7CenOpW.decKsCen

open Classical in
/-- **THE CENSUS BOUND AT S FROM THE OPEN DATA**: `CenAS.J7CensusAS.bound`'s bound, `(qa·fjQ·u + fjC·u) +
(qa·capLJ·u + (bLJ + 18)·u + qa·u)` for every `qa < 2^100`, with the public facts as hypotheses: `hU`, `hL384`, the
tag, key and NTT pins `htg`, `hkJ`, `hnL`, `hntt`, and the accept direction `hEvA` (in place of `hEv`). -/
theorem J7CenOpW.bound {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
    {L : ℕ} {U : K'} {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)}
    {h64 : 64 ≤ L} {hLJ : (startMsg (ascii jointOpening)).length ≤ L}
    {key : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {hr : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ L} {hL2 : 32 + 8 * s2J.lanes ≤ L}
    {hL3 : 32 + 8 * s3J.lanes ≤ L} {hLB : 32 + 8 * sBJ.lanes ≤ L} {hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L}
    {Hdr : Type} {Vs : ClsStmt Hdr → WireVerify.PublicInstance PB} {base : Entry (WireVerify.Layout PB)}
    {hw : Hdr → ClsHdrW} {Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p}
    {tg : Role → MTag} {kJ : Dig} {nL : ℕ}
    {PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))}
    {A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))} {qa : ℕ}
    (c : J7CenOpW L U hbij h64 hLJ key domain hL hr hL2 hL3 hLB hLm Vs base hw Ics tg kJ nL PreOC A qa)
    (hA : A.Bounded qa) (hqa : qa < 2 ^ 100)
    (hU : U ^ 2 = algebraMap GF K' 7) (hL384 : 384 ≤ L)
    (htg : ∀ s, (Vs s).tags = tg) (hkJ : ∀ s, (Vs s).jointKey = kJ) (hnL : ∀ s, (Vs s).nttLog = nL)
    (hntt : 18 ≤ nL)
    (hEvA : ∀ s G c wc, (iRL lrV2 (Vs s) (Ics s) G).evalClaims c = some wc → jEvalClaims c = some wc) :
    prH (fun G : QB L → Dig =>
      RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G
      ∧ ¬ CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
        (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U tg h64 hr (A.bind PreOC)) G)
      ≤ ((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + ((qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ) := by
  have hcardK : Fintype.card K' = gP ^ 2 := cardK_of_bij U hbij
  obtain ⟨⟨henc2, hd2, h22, hmca2⟩, ⟨henc3, hd3, h23, hmca3⟩, ⟨hAJ, hcaB, hencB, hdB, h2B⟩⟩ := ljCodeJ (K := K')
  have hXoB : prH (fun _ : QB L → Dig => False) ≤ 0 := by
    unfold prH
    simp
  have hF1 := hFirstJ_AS hcardK U hU hbij hL384 hr hL2 hLJ key domain Vs base hw Ics tg kJ nL htg hkJ
    hnL A qa hA hqa PreOC c.qPre c.hPre c.hqPre c.hPre_no_trace c.hPreM c.hPreW (ljRad s2J)
  have hL1 := hLaterJ_ASW U hU hbij c.Jc c.a₃F c.labF c.mw c.tsOf (ljRad s2J) (ljRad s3J) (2 ^ s2J.codeLog)
    (2 ^ s3J.codeLog) c.WfCen c.a2 c.b2a c.a3 c.b3a c.kk (ljRad sBJ) (2 ^ sBJ.codeLog) (ljRad sBJ) c.aB c.aP
    c.hasMsgB c.labB c.relB c.hmP c.labP h64 c.dVr c.dur c.dVn c.dun
    c.dDn c.dMn c.Rcen c.KsCen c.offCen c.stCen c.hinjCen c.hstCen c.hWCen c.hW64Cen key domain
    (ascii jointOpening) hLJ (some kJ)
    (((capLJ : ℕ) : ℝ≥0∞) * uJ) c.sHd c.nH Vs base hw Ics tg nL htg hnL A c.ArCen c.chsCen c.fkCen c.hAdvA c.WdCen
    c.hdCen hntt c.hp c.heF c.hm2 c.ht0 c.ho0 c.ho1 c.ho2 c.ho3 c.ho4 (hcapJ hcardK) c.ha2 c.hM0 c.hl0 c.hmP0 c.hlP
    c.hs0 c.hshCen c.hhbCen henc2 hd2 h22 hmca2 henc3 hd3 h23 hmca3 hAJ hcaB hencB hdB h2B rfl
    hL2 hL3 hLB hLm c.hwinCen c.hchsCen c.ℓCen c.hℓCen c.nVCen c.hnVCen c.BCen c.hBCen c.qaLater
    c.hArCen c.Vx c.rW c.r3f c.rBf c.rMf c.TV c.hCmV (fun _ => False) 0 hXoB
    (fun G h1 h2 _ => c.hFCen G h1 h2)
  have hJ := jopen_bound
    (fun G => RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G)
    (fun G => CensusOK (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) U jcsEv (xJS U tg h64 hr (A.bind PreOC)) G)
    (fun G => ∀ T : RunTrace (aE (fun s => entryAt base domain key hw s) A G) (aRS Vs Ics A G)
      (AdaptRelJ.aB Vs A G) (aI Vs A G) (aBTS Vs A G) (aJTS Vs A G) blocks (aSegs A G),
      WideTrue U jcsEv (xJS U tg h64 hr (A.bind PreOC) G) T.wc)
    (fun G => W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A)
      (ljRad s2J) G)
    _ _
    (fun G _ hwT => hlink_ASa U hU h64 hr key domain Vs base hw Ics hEvA tg A (A.bind PreOC) G hwT)
    hF1 hL1
  refine hJ.trans (add_le_add le_rfl ?_)
  refine (laterJ_units_q100 qa c.qaLater c.nVCen c.TV hqa c.hqL c.hnV63 c.hTV (((capLJ : ℕ) : ℝ≥0∞) * uJ) c.BCen 0
    le_rfl c.hBle).trans ?_
  rw [add_zero]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr c.hqL) _) _

end Op

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (startLenDomS)

/-- The joint tower's start message has `76` bytes. -/
theorem startLenJoint : (startMsg (ascii jointOpening)).length = 76 := by decide +kernel

/-- **The census window's root is not the run's root at S's domain** (lengths `76` and `86`). -/
theorem rootJ_ne_run : startMsg (ascii jointOpening) ≠ startMsg jRunDomainBytes := fun h => by
  have := congrArg List.length h
  rw [startLenJoint, startLenDomS] at this
  exact absurd this (by decide)

/-- The window root's start fits `L = 2^20` and differs from the run's; failure control: it does not fit `L = 0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := L = 2 ^ 20
  honestAccepts L := (startMsg (ascii jointOpening)).length ≤ L
    ∧ startMsg (ascii jointOpening) ≠ startMsg jRunDomainBytes ∧ ¬ (startMsg (ascii jointOpening)).length ≤ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), rfl, by show (startMsg (ascii jointOpening)).length ≤ 2 ^ 20; rw [startLenJoint]; norm_num,
    rootJ_ne_run, by rw [startLenJoint]; norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCo
