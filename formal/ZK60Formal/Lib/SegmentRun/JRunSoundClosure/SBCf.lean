/-
Profile J v2 (D109), lane J7b: **the census facts provider `hFCen` is unsatisfiable on a bad run as typed**
(FINDING J7b-cen2, evidence for the coordinator).

`SBCo.J7CenOpW.hFCen` (as `CenOpAS.J7CenOpS.hFCen`, `CenLaterAS.hLaterJ_AS`'s `hF`, and the block covers'
`LaterEvW.hcLater_jB` / `SBLwW.hcLater_jBSW` `hF`) asks for a `LaterFactsES` record for EVERY `ptarget2 ptarget3 gens2
gens3` (and every `b2`, `tail`, ...) that meet the three replay equations; nothing ties `gens2` to the run. The record's
chain facts fix the offsets: `ha2 : a2 = pre.length + 4` and `hb2 : b2a = pre.length + 4 + |rdStps (rsL ..)| +
|lt3Stps ptarget2 gens2|`, and `|lt3Stps p gens| = 1 + 2 |gens|`.

* **`lcf_gens_rigid`**: two `LaterChainFacts` records at the same data with `gens2 = []` and `gens2 = [g]` contradict;
* **`hFCen_forces_w2good`**: hence any `c : J7CenOpW ..` forces `W2GoodJS` on every accepting run (the unpacking of
  `CenLatJSJ.joint_later_of_runTraceS` and `CenLatSJ.lj_decR` gives the replay tuple), i.e. `co` exists only for
  provers whose bad event is empty.

No probability bound; nothing here is used by the final theorem.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the two `lt3Stps` lengths `1` and `3` differ at a concrete position;
failure control: the same list has equal lengths.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCf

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCo (J7CenOpW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ (lj_decR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (joint_later_of_runTraceS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF_run)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lt3Stps rsL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterChainFacts LaterFirstVals)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)

/-! ## 1. The offsets pin `|gens2|` -/

theorem lt3_len_nil (p : Fp2) : (lt3Stps p []).length = 1 := by simp [lt3Stps]

theorem lt3_len_one (p : Fp2) (g : ℕ × Fp2 × Fp2) : (lt3Stps p [g]).length = 3 := by simp [lt3Stps]

/-- **Two chain-fact records at the same data, one at `gens2 = []` and one at `gens2 = [g]`, contradict**: both fix
`b2a - a2` through `ha2` / `hb2`, and the `lt3Stps` lengths differ by two. -/
theorem lcf_gens_rigid {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    {J : JFirst K μ ν Qc M₁ M₂ SxF Q} {a₃F : ℕ} {labF : List UInt8} {nttLog : ℕ} {s : Shp} {mw : ℕ}
    {tsOf : SxF × (Qc → K) → List WTerm} {s2 s3 sB : Shp} {L : ℕ} {ι W α : Type}
    {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {off : Option Dig → UInt64}
    {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
    {kB kk : Option Dig} {a2 b2a a3 b3a aB aP : ℕ}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {w : W} {a : α}
    {w2Root : Dig} {b2 : Batch} {tail : LaterTail} {b3 bB : Batch}
    {ptarget2 ptarget3 : Fp2} {gens3 : List (ℕ × Fp2 × Fp2)} {G : QB L → Dig}
    {fv0 fv1 : LaterFirstVals J nttLog s mw tsOf s2 L b2 G} (g : ℕ × Fp2 × Fp2)
    (c0 : LaterChainFacts J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
      aB aP Wd w a w2Root b2 tail b3 bB ptarget2 ptarget3 [] gens3 G fv0)
    (c1 : LaterChainFacts J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
      aB aP Wd w a w2Root b2 tail b3 bB ptarget2 ptarget3 [g] gens3 G fv1) : False := by
  have h0a := c0.ha2
  have h0b := c0.hb2
  have h1a := c1.ha2
  have h1b := c1.hb2
  rw [lt3_len_nil] at h0b
  rw [lt3_len_one] at h1b
  omega

/-! ## 2. `hFCen` forces W2 goodness on every accepting run -/

section Cen

variable {PB : Type} {Vi : IncV} {p : RtPart}

open Classical in
/-- **FINDING J7b-cen2**: any census data `c : J7CenOpW ..` (with the uniform tags and NTT size `htg`, `hnL`) forces
`W2GoodJS` on every accepting run: otherwise `joint_later_of_runTraceS` and `lj_decR` give a replay tuple, and `hFCen`
at `gens2 = []` and at `gens2 = [g]` gives two contradicting chain records (`lcf_gens_rigid`). So `hFCen` carries the
conclusion of the later-rung bound (its bad event is empty). -/
theorem hFCen_forces_w2good {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K']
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
    (htg : ∀ s, (Vs s).tags = tg) (hnL : ∀ s, (Vs s).nttLog = nL) (G : QB L → Dig)
    (hAcc : ZK60.J.Run.RunAcc (aE (fun s => entryAt base domain key hw s) A) (aRS Vs Ics A) (AdaptRelJ.aB Vs A) (aI Vs A)
      (aBTS Vs A) (aJTS Vs A) blocks (aSegs A) G) :
    W2GoodJS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1) (advF A) (ljRad s2J) G := by
  by_contra hng
  have hAccF : ZK60.J.Run.RunAcc (iEH (entryAt base domain key hw (A.run G).1))
      (iRL lrV2 (Vs (A.run G).1) (Ics (A.run G).1)) (iB (Vs (A.run G).1)) (iI (Vs (A.run G).1))
      (iBTL lrV2 (Vs (A.run G).1)) (iJTL lrV2 (Vs (A.run G).1)) blocks (fun G => (advF A).run G) G := by
    simp only [ZK60.J.Run.RunAcc, advF_run]
    exact hAcc
  obtain ⟨fr, tail, _, _, _, b2, terminal, hlater, _, _⟩ :=
    joint_later_of_runTraceS U h64 hL2 key domain (Vs (A.run G).1) base hw (A.run G).1 (Ics (A.run G).1)
      (advF A) (ljRad s2J) G hAccF hng
  rw [htg, hnL] at hlater
  obtain ⟨b3, bB, hR2, hR3, hvB, _, _⟩ :=
    lj_decR lrV2 (liftH G) tg nL ⟨s2J, s3J, sBJ⟩ fr.nextRoot b2 tail terminal hlater
  obtain ⟨f0⟩ := c.hFCen G hAcc hng fr tail b2 b3 bB terminal Fp2.zero Fp2.zero [] [] hR2 hR3 hvB
  obtain ⟨f1⟩ := c.hFCen G hAcc hng fr tail b2 b3 bB terminal Fp2.zero Fp2.zero [(0, Fp2.zero, Fp2.zero)] []
    hR2 hR3 hvB
  exact lcf_gens_rigid (0, Fp2.zero, Fp2.zero) f0.chain f1.chain

end Cen

/-! ## Non-vacuity -/

/-- The two `lt3Stps` lengths differ (`1` against `3`) at a concrete position; failure control: one list's length
equals itself. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × Fp2 × Fp2
  premises g := g.1 = 0
  honestAccepts g := (lt3Stps Fp2.zero []).length + 2 = (lt3Stps Fp2.zero [g]).length
    ∧ (lt3Stps Fp2.zero []).length ≠ (lt3Stps Fp2.zero [g]).length
    ∧ ¬ ((lt3Stps Fp2.zero [g]).length ≠ (lt3Stps Fp2.zero [g]).length)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((0 : ℕ), Fp2.zero, Fp2.zero), rfl,
    by show (lt3Stps Fp2.zero []).length + 2 = (lt3Stps Fp2.zero [((0 : ℕ), Fp2.zero, Fp2.zero)]).length
       rw [lt3_len_nil, lt3_len_one],
    by show (lt3Stps Fp2.zero []).length ≠ (lt3Stps Fp2.zero [((0 : ℕ), Fp2.zero, Fp2.zero)]).length
       rw [lt3_len_nil, lt3_len_one]; decide,
    fun h => h rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCf
