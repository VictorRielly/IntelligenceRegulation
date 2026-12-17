/-
Profile J v2 (D109), the reduction lane, item 4, part 1: **the census bound at S** (the twin of
`Stages.KnowJT.jcs_census_bound_J7_tight` at the rule-`lrV2` families `FamLJ.iRL lrV2`, `iBTL lrV2`, `iJTL lrV2` and
the IN-C contract `RtIncLJ.RtIncL lrV2`).

* **`jcs_census_bound_J7_tightS`**: `Pr[RunAcc ∧ ¬ CensusOK … jcsEv X] ≤ (qa·fjQ·u + fjC·u) + (the later rungs' bound
  of `CenLatJSJ.hLaterJ_instS`)`, `u = 2^-128`, with `X` the census source at S's extracted table
  (`jointSrcFlat U (CenSrcSJ.jointSrcVS …)`). The proof is v1's: the census link (`censusTrue_of_wideTrue` at
  `jEvalClaims_trace`), the first rung at S (`CenFjInstSJ.hFirstJ_inst_tightS`), the later rungs at S
  (`CenLatJSJ.hLaterJ_instS`), and `JRunSound.jopen_bound` at `CenLatJSJ.W2GoodJS`.

Premises: the union of the two rungs' (each a public fact, a bound on the adversary's or pre-computation's queries, or
the later rungs' facts provider `hF` at `LaterFactsES`, as in v1), with the salted fits `32 + 8·lanes ≤ L`. None
carries a conclusion. The bound is v1's (`fjC = 713033721`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFjInstSJ`'s (the evaluated first-rung constant is below `1` and
below `2^-95`, the fits hold at `L = 2^20`, failure control at `L = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenCenSJ

open scoped ENNReal

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR firstJointR jointVerifyXR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS XEvS xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS XwLS xwLS_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (iJTL_verify jointVerifyXR_ok_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ (lj_decR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ (ljCoverXS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)

open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (W2GoodJS LaterFactsES hLaterJ_instS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjInstSJ (hFirstJ_inst_tightS)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (noCollB traceBindAbs traceFirstFromSq forestJ1 jointSrcFlat)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (fjQ fjC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)

section CenS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC fLen vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (run_chain_sound_F eF_le_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_lj)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL xwL_bound)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ
open ZK60.Lib.SegmentRun.JTowerSound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (e2J e3J B2J B3J : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (h64 : 64 ≤ L)
  (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
  (dur : Fin (2 ^ s2J.codeLog) → K)
  (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K)
  (dun : Fin (2 ^ s3J.codeLog) → K)
  (dDn : Fin (2 ^ sBJ.codeLog) → K)
  (dMn : Fin (2 ^ sBJ.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

include hU h64 in
open Classical in
/-- **THE CENSUS BOUND AT S** (twin of `KnowJT.jcs_census_bound_J7_tight`). -/
theorem jcs_census_bound_J7_tightS {α β : Type} (key : Option Dig) (domain : List UInt8)
    (hL : (startMsg domain).length ≤ L) (kB : Option Dig) (εmax : ENNReal) (sHd nH : ℕ)
    (V : PublicInstance PB) (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L)))
    (fk : α → List (List UInt8)) (hAdvA : Adv = Ar.bind (fun o => OC.ret (fk o)))
    (Wd : Wins Unit ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L))
    (hntt : 18 ≤ V.nttLog)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH)
    -- code parameters for `ljCsF_rbr`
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
    -- window definition & query bounds
    (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L)
    (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
      ((ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd ())
    (hchs : ∀ o, ∃ h0, (Wd.root (), h0) ∈ chs o ∧ Wd.heads () o <+: h0)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (stepsF R Ks L off Wf hW hW64) (chs o) ≤ nV)
    (B : ENNReal)
    (hB : ∀ G o, vTotF (forestJ R Ks L st hinj hst)
      (stepsF R Ks L off Wf hW hW64) Wd G [] (chs o) ≤ B)
    (qaLater : ℕ) (hAr : Ar.Bounded qaLater)
    -- side event, extractors, and per-oracle facts provider
    (Vx : List (List UInt8) → OC (QB L) Dig β) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : (Adv.bind Vx).Bounded TV)
    (Xo : (QB L → Dig) → Prop) (εXo : ENNReal) (hXoB : prH Xo ≤ εXo)
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr) (ptarget2 ptarget3 : Fp2)
        (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replayR lrV2 (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replayR lrV2 (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBaseR lrV2 (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsES J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 V.tags h64 hL2 hL3 hLB hLm kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G))
    -- the first rung's premises (`FirstJointJT.hFirstJ_inst_tight`'s, at S)
    (hcardK : Fintype.card K = gP ^ 2) (hL384 : 384 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hEv : ∀ G, (iRL lrV2 V Ic G).evalClaims = jEvalClaims)
    (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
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
      Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2
          fr.nextRoot) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcVS (K := K) V.tags L h64 hr
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) U jcsEv X G)
      ≤ ((qa : ℝ≥0∞) * ((fjQ : ℕ) : ℝ≥0∞) * uJ + ((fjC : ℕ) : ℝ≥0∞) * uJ)
        + (((qaLater : ℝ≥0∞) * εmax + B + collBound (qaLater + nV) Dig + collBound (qaLater + nV + 1) Dig)
          + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))) := by
  intro A_xev r_xev X
  have hlink : ∀ G,
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G →
      (∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
          (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G),
        WideTrue U jcsEv (X G) T.wc) →
      CensusOK (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) U jcsEv X G := by
    intro G _ hwT T
    have he := T.heval
    rw [hEv G, jEvalClaims_trace T, Option.some.injEq] at he
    obtain ⟨-, hinv, -⟩ := T.census_entries
    have hwt := hwT T
    rw [← he] at hwt
    exact censusTrue_of_wideTrue U hU jcsEv (X G) T.c hinv hwt
  have hFst := hFirstJ_inst_tightS hcardK U hU hbij hL384 hr hL2 hLJ key domain V base hw s Ic Adv qa hAdv hqa
    PreOC qPre hPre hqPre hPre_no_trace hPre_match hPre_w2 e2J
  have hLat := hLaterJ_instS U hU hbij J a₃F labF mw tsOf e2J e3J B2J B3J Wf a2 b2a a3 b3a kk eBJ AJ eAJ aB aP
    hasMsgB labB relB hmP labP h64 dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
    key domain hL kB εmax sHd nH V base hw s Ic Adv Ar chs fk hAdvA Wd hd hntt hp heF hm2 ht0
    ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hl0 hmP0 hlP hs0 hsh hhb
    henc2 hd2 h22 hmca2 henc3 hd3 h23 hmca3 hAJ hcaB hencB hdB h2B heBA
    hL2 hL3 hLB hLm hwin hchs ℓ hℓ nV hnV B hB qaLater hAr Vx rW r3f rBf rMf TV hCmV Xo εXo hXoB hF
  exact jopen_bound _ _ _ (W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J) _ _ hlink hFst hLat

end CenS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFjInstSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFjInstSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenCenSJ
