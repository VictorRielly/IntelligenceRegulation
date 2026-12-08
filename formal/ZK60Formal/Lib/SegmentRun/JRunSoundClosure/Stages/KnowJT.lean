/-
Profile J (`w16b6j-dev-v1`), lane J7 instance, the constant (D108): **the closed J7 run bound and the census bound at
J's numbers**, the two halves of the deployed constant.

* `jcs_census_bound_J7_tight`: `KnowJF.jcs_census_bound_J7` with the joint first rung at its evaluated bound
  (`FirstJointJT.hFirstJ_inst_tight`): `qa·fjQ·2^-128 + fjC·2^-128` plus `LaterJointJ.hLaterJ_inst`'s later part;
* `jrun_JH4F_closed_cen_units`: `KnowJF.jrun_JH4F_closed_cen_d105` with its right-hand side evaluated
  (`ConstJT.rhsJ_units`): `qa·runQ·2^-128 + runC·2^-128 + εCen`.

Both keep the premises of the theorems they copy; the proofs are the same up to the final numeric step. No premise
carries a conclusion beyond those already named there.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ConstJT`'s (`εJT 0 < 1`, `εJT 0 < 2^-95`) and `FirstJointJT`'s
positive-probability member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT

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

/-! ## The two halves at J's numbers -/

section ClosedJT

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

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


/-- **The census opening bound at J's numbers** (`KnowJF.jcs_census_bound_J7` with the joint first rung evaluated,
`FirstJointJT.hFirstJ_inst_tight`): same premises; the first part is `qa·fjQ·2^-128 + fjC·2^-128` instead of
`qa·2^-100 + 2^-95`, the later rungs' part is `hLaterJ_inst`'s, unchanged. -/
theorem jcs_census_bound_J7_tight
    {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hL384 : 384 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8)
    (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB)
    (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hEv : ∀ G, (iR V Ic G).evalClaims = jEvalClaims)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows (Adv.runLog G).2 fr.nextRoot)
    -- Later-rungs parameters for `LaterJointJ.hLaterJ_inst`
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm)
    (e2J e3J B2J B3J : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
    (dur : Fin (2 ^ s2J.codeLog) → K)
    (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K)
    (dun : Fin (2 ^ s3J.codeLog) → K)
    (dDn : Fin (2 ^ sBJ.codeLog) → K)
    (dMn : Fin (2 ^ sBJ.codeLog) → K)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (kB : Option Dig) (εmax : ℝ≥0∞) (sHd nH : ℕ)
    {α β : Type}
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ForestJ.ItF R Ks L)))
    (fk : α → List (List UInt8)) (hAdvA : Adv = Ar.bind (fun o => OC.ret (fk o)))
    (Wd : RunFS.Wins Unit ι (ForestJ.ItF R Ks L) (QB L) Dig α) (hd : α → List (ForestJ.ItF R Ks L))
    (hntt : 18 ≤ V.nttLog)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hsh : HdShape hd (WinSt.stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (WinSt.stepsF R Ks L off Wf hW hW64).items).length ≤ nH)
    {d2J : ℕ} (henc2 : Function.Injective (ljEncB (K := K) s2J hn2J))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2J hn2J)) d2J)
    (h22 : 2 * e2J < d2J)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2J hn2J)) e2J B2J)
    {d3J : ℕ} (henc3 : Function.Injective (ljEncB (K := K) s3J hn3J))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3J hn3J)) d3J)
    (h23 : 2 * e3J < d3J)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3J hn3J)) e3J B3J)
    {dBJ : ℕ} (hAJ : 1 ≤ AJ)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) eBJ AJ)
    (hencB : Function.Injective (ljEncB (K := K) sBJ hnBJ))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) dBJ)
    (h2B : 2 * eBJ < dBJ) (heBA : eBJ = eAJ)
    (hL2 : 8 * s2J.lanes ≤ L) (hL3 : 8 * s3J.lanes ≤ L) (hLB : 8 * sBJ.lanes ≤ L)
    (hLm : 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn P')
      ((ljCsF U hbij J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd ())
    (hchs : ∀ o, ∃ h0, (Wd.root (), h0) ∈ chs o ∧ Wd.heads () o <+: h0)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hW hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hW hW64) (chs o) ≤ nV)
    (B : ℝ≥0∞)
    (hB : ∀ G o, RunFS.vTotF (ForestJ.forestJ R Ks L st hinj hst)
      (WinSt.stepsF R Ks L off Wf hW hW64) Wd G [] (chs o) ≤ B)
    (qaLater : ℕ) (hAr : Ar.Bounded qaLater)
    (Vx : List (List UInt8) → OC (QB L) Dig β) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : (Adv.bind Vx).Bounded TV)
    (Xo : (QB L → Dig) → Prop) (εXo : ℝ≥0∞) (hXoB : prH Xo ≤ εXo)
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
        (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replay (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replay (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
          s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 V.tags h64 kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G)) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcV V.tags L (by omega) U
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) U jcsEv X G)
      ≤ ((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + (((qaLater : ℝ≥0∞) * εmax + B + collBound (qaLater + nV) Dig + collBound (qaLater + nV + 1) Dig)
          + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))) := by
  intro A_xev r_xev X
  have hlink : ∀ G,
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      (∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
          (iBT V G) (iJT V G) blocks (Adv.run G),
        WideTrue U jcsEv (X G) T.wc) →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) U jcsEv X G := by
    intro G _ hwT T
    have he := T.heval
    rw [hEv G, jEvalClaims_trace T, Option.some.injEq] at he
    obtain ⟨-, hinv, -⟩ := T.census_entries
    have hwt := hwT T
    rw [← he] at hwt
    exact censusTrue_of_wideTrue U hU jcsEv (X G) T.c hinv hwt
  have hFst := hFirstJ_inst_tight hcardK U hU hbij hL384 hLJ key domain V base hw s Ic Adv qa hAdv hqa
    PreOC qPre hPre hqPre hPre_no_trace hPre_match hPre_w2 e2J
  have hLat := hLaterJ_inst U hU hbij J a₃F labF mw tsOf e2J e3J B2J B3J Wf a2 b2a a3 b3a kk eBJ AJ eAJ aB aP
    hasMsgB labB relB hmP labP h64 dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
    key domain hL kB εmax sHd nH V base hw s Ic Adv Ar chs fk hAdvA Wd hd hntt hp heF hm2 ht0
    ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hl0 hmP0 hlP hs0 hsh hhb
    henc2 hd2 h22 hmca2 henc3 hd3 h23 hmca3 hAJ hcaB hencB hdB h2B heBA
    hL2 hL3 hLB hLm hwin hchs ℓ hℓ nV hnV B hB qaLater hAr Vx rW r3f rBf rMf TV hCmV Xo εXo hXoB hF
  exact jopen_bound _ _ _ (W2GoodJ U (by omega) key domain V base hw s Ic Adv e2J) _ _ hlink hFst hLat

open Classical in
/-- **The closed J7 run bound at J's numbers** (`KnowJF.jrun_JH4F_closed_cen_d105` with its right-hand side evaluated by
`ConstJT.rhsJ_units`): same premises; at most `qa·runQ·2^-128 + runC·2^-128 + εCen`. -/
theorem jrun_JH4F_closed_cen_units {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB) {Hdr : Type} (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF R Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p V J nB cfg F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ R Ks L st hinj hst) (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runC : ℕ) : ℝ≥0∞) * uJ + εCen := by
  let C := ForestJ.forestJ R Ks L st hinj hst
  let Stp := WinSt.stepsF R Ks L off Wf hWf hW64
  let vF := vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF R Ks L × Dig) → Prop :=
    fun k => ctInW C (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl (cr k)
  let Cm := runF C Stp (Adv.bind vF) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ R Ks st hinj hst) (Cm.runLog G).2
  let CenBad : (QB L → Dig) → Prop := fun G =>
    RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G
    ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) U ev X G
  let Xw' : JWin5 → (QB L → Dig) → Prop := fun w G =>
    if w = (.inl .census : JWin5) then CenBad G else Xw w G
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInW_wdCT_disj C _ iP iA f lbl cr hcr k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks ++
        chs ((Adv.bind vF).run G)) ≤ ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT)
      (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) chs
      (fun G => (Adv.bind vF).run G) (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CT C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) hRbud (hTwF' G) (hTwL G))
  have hCmB : Cm.Bounded (qa + bVJ hdr p V J nB cfg F + nV) :=
    ((hA.bind (VLogF.vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).bind
      (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB : prH Xg ≤ uJ := by
    refine (guessJ_prob_le R Ks st hinj hst Cm (qa + bVJ hdr p V J nB cfg F + nV) hCmB).trans ?_
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    unfold uJ
    rw [hD, inv_two_pow_eq]
    refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
    let T := qa + bVJ hdr p V J nB cfg F + nV
    have hT : T ≤ 2 ^ 64 := by omega
    have hT1 : T + 1 ≤ 2 ^ 64 := by omega
    calc T * (T + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT1)
      _ = 1 * 2 ^ 256 := by norm_num
  have hXw_eq : ∀ w : JWin5, w ≠ .inl .census → Xw' w = Xw w := by
    intro w hw
    funext G
    simp only [Xw', ite_eq_right_iff]
    intro h
    exact False.elim (hw h)
  have hcCen' : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (AsmInst.runP Adv vF) chs (.inl .census) G ∨ Xw' (.inl .census) G := by
    intro G hacc hnc
    simpa only [Xw', ↓reduceIte] using
      CBStg.cbCen_cover C Stp (AsmInst.runP Adv vF) chs _ _ G hacc hacc hnc
  have hmain := FinJ4F.jrun_JH4F (K := K') U hU key domain hs hL V base hw s Ic hdr cx0 J nB d0 tags cfg F o0
    C Stp Wd cR cT hRT hroot εJ he hdis ctP hdisj ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ)
    (fun _ => le_rfl) (fun _ => le_rfl) hround hstab chs hwin ℓ hℓ nV hnV Adv qa hA
    (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) hℓr hposN hrep
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    hBr hcsIO Xw' hcCen'
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcInLk G hacc hlk)
    (fun G hacc hcn hni hnl => by rw [hXw_eq _ (by decide)]; exact hcInSd G hacc hcn hni hnl)
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcOutLk G hacc hlk)
    (fun G hacc hcn hno hnl => by rw [hXw_eq _ (by decide)]; exact hcOutSd G hacc hcn hno hnl)
    (fun k G hacc hfe hnb => by rw [hXw_eq _ (fun h => by cases h)]; exact hcFirst k G hacc hfe hnb)
    (fun k G hacc hle => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLater k G hacc hle)
    (fun k G hacc hme => by rw [hXw_eq _ (fun h => by cases h)]; exact hcM k G hacc hme)
    (fun k G hacc hse => by rw [hXw_eq _ (fun h => by cases h)]; exact hcSc k G hacc hse)
    (fun k G hacc hre => by rw [hXw_eq _ (fun h => by cases h)]; exact hcRel k G hacc hre)
    (fun k G hacc hle hnl => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLk k G hacc hle hnl)
    (fun k G hacc hie => by rw [hXw_eq _ (fun h => by cases h)]; exact hcIO k G hacc hie)
  have hrhs := rhsJ_units cR cT hRT qa (bVJ hdr p V J nB cfg F) nV hq64
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) le_rfl
    ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun w hw => ?_))) hSide
      rw [hXw_eq w (Finset.ne_of_mem_erase hw)])
    (prH Xg) hXgB
  have hsplit : (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig
      + ∑ w : JWin5, prH (Xw' w)
      + prH Xg
    ≤ (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig
      + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w))
      + prH Xg + εCen := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => prH (Xw' w)) (Finset.mem_univ (.inl .census))]
    have hcen0 : prH (Xw' (.inl .census)) ≤ εCen := by
      simpa only [Xw', ↓reduceIte] using hCen
    calc _ + (prH (Xw' (.inl .census)) + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
          + prH Xg
        = (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg)
          + prH (Xw' (.inl .census)) := by ring
      _ ≤ (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg) + εCen :=
        add_le_add_right hcen0 _
  exact hmain.trans (hsplit.trans (add_le_add_left hrhs εCen))

end ClosedJT

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ConstJT.totC = 7028472298
  honestAccepts _ := εJT 0 < 1 ∧ εJT 0 < (2⁻¹ : ℝ≥0∞) ^ 95
    ∧ (0 : ENNReal) < prH ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.fxJEvent
    ∧ prH ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.fxJEvent < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ConstJT.totC_eq, ConstJT.εJT_zero_lt_one, ConstJT.εJT_zero_lt,
    ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.fxJEvent_pos,
    ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.fxJEvent_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT
