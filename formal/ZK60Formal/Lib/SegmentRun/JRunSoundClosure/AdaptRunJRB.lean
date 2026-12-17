/-
Profile J (`w16b6j-dev-v1`) run soundness for an ADAPTIVELY CHOSEN statement at the corrected per-window replay budget
(the coordinator's ruling on FINDING 16, option (b)): **`AdaptRunJR.jrun_closed_q100_AR` generic in the budget**, the
adaptive twin of the J7 lane's `CenDataJTB.jrun_JH4F_closed_JTcB` (census separate, as `AdaptRunJR`: `εCen`, bounded
by `CenA.J7CensusA.bound`).

* **`rhsJ_unitsB_q100`**: `QUnitsJ.rhsJ_units_q100` at a budget `bud` with `Σ bud ≤ Bd`: the right-hand side is at
  most `qa·runQ·u + runCB Bd·u + 3·qa·u` for every `qa < 2^100`;
* **`jrun_closed_q100_ARB`**: `jrun_closed_q100_AR` with `hRbud` against `bud` (first and later entries `budB`'s, `hbT`),
  bound `qa·runQ·u + runCB Bd·u + 3·qa·u + εCen`. At `bud := RbudJ.budNC`, `Bd := 3909225842` (`ConstJB.hbud_NC`,
  `hbT_NC`) and the J7 lane's `RbudJ.hRbudJ` this is the corrected run term.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `QUnitsJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KnowQ100J
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJB
import ZK60Formal.Lib.SegmentRun.JTowerSound.CtInWR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJRB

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRelJ (aE aR aB aI aBT aJT aSegs aAcc aRunAcc_of_acc jrun_rel_genL
  hacc5_gen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ runC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (XpOf hpos_of_posN)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin_hEv)

section Units

open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB εJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4F (sumSg_εJ_cR_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ (digDiv_le_units sq_le_units_q100)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (coll_le_q100)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB rhsJ_unitsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)

/-- **The run's right-hand side for every `qa < 2^100`, at any per-window budget with `Σ bud ≤ Bd`**
(`QUnitsJ.rhsJ_units_q100` with `ConstJB.rhsJ_unitsB`'s budget). -/
theorem rhsJ_unitsB_q100 (bud : JWin5 → ℕ) (Bd : ℕ) (hbud : ∑ w, bud w ≤ Bd) {ι : Type} [DecidableEq ι] (cR cT : ι) (hRT : cR ≠ cT)
    (qa bV nV : ℕ) (hqa : qa < 2 ^ 100) (hV : bV + nV + 1 ≤ 2 ^ 63) (Bv : ℝ≥0∞)
    (hBv : Bv ≤ ∑ w, (bud w : ℝ≥0∞) * uJ) (Sx : ℝ≥0∞) (hSx : Sx ≤ (sideN : ℝ≥0∞) * uJ)
    (εXg : ℝ≥0∞)
    (hXg : εXg ≤ (((qa + bV + nV) * (qa + bV + nV + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig) :
    (qa : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (rtJ cR cT) sgJB εJ cR)
          ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ) + Bv
        + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig + Sx + εXg
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ := by
  by_cases hsmall : qa + bV + nV + 1 ≤ 2 ^ 64
  · have hXgU : εXg ≤ uJ := by
      have hT : qa + bV + nV ≤ 2 ^ 64 := by omega
      refine hXg.trans ((digDiv_le_units (k := 1) ?_).trans (le_of_eq (by rw [Nat.cast_one, one_mul])))
      calc (qa + bV + nV) * (qa + bV + nV + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul hT hsmall
        _ = 1 * 2 ^ 128 := by norm_num
    exact (rhsJ_unitsB bud Bd hbud cR cT hRT qa bV nV hsmall Bv hBv Sx hSx εXg hXgU).trans le_self_add
  · have h64 : (2 : ℕ) ^ 64 = 2 ^ 63 + 2 ^ 63 := by norm_num
    have hT2 : qa + bV + nV + 1 ≤ 2 * qa := by omega
    have hemax : max (sumSg (rtJ cR cT) sgJB εJ cR) ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
        ≤ ((41545237 : ℕ) : ℝ≥0∞) * uJ := by
      refine max_le (sumSg_εJ_cR_le cR cT hRT) ?_
      have h1 : (capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ = ((2359298 : ℕ) : ℝ≥0∞) * uJ := by
        rw [← add_mul, ← Nat.cast_add]
        rfl
      rw [h1]
      exact mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) uJ
    have hBv' : Bv ≤ ((Bd : ℕ) : ℝ≥0∞) * uJ := by
      refine hBv.trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_left (Nat.cast_le.mpr hbud) uJ
    have hc1 : collBound (qa + bV + nV) Dig ≤ (qa : ℝ≥0∞) * uJ := coll_le_q100 (by omega) hqa
    have hc2 : collBound (qa + bV + nV + 1) Dig ≤ (qa : ℝ≥0∞) * uJ := coll_le_q100 hT2 hqa
    have hXg' : εXg ≤ (qa : ℝ≥0∞) * uJ := by
      refine hXg.trans (digDiv_le_units ?_)
      exact (Nat.mul_le_mul (Nat.le_succ _) (le_refl _)).trans (sq_le_units_q100 hT2 hqa)
    calc _ ≤ (qa : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ) + ((56 : ℕ) : ℝ≥0∞) * (((41545237 : ℕ) : ℝ≥0∞) * uJ)
            + ((Bd : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ + (sideN : ℝ≥0∞) * uJ
            + (qa : ℝ≥0∞) * uJ :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_right hemax _) (mul_le_mul_right hemax _)) hBv') hc1) hc2) hSx) hXg'
      _ = ((qa * 41545237 + (56 * 41545237 + Bd + sideN) + 3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          push_cast
          ring
      _ ≤ ((qa * runQ + runCB Bd + 3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          refine mul_le_mul_left (Nat.cast_le.mpr ?_) uJ
          simp only [runQ, runCB, sideN]
          omega
      _ = (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ := by
          push_cast
          ring

end Units

section AdaptClosed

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJ (vA vAs vA_log)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR ctInWR_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB rhsJ_unitsB hBRL_J_CTB)

open Classical in
/-- **THE CLOSED J7 RUN BOUND AT AN ADAPTIVELY CHOSEN STATEMENT, ranged block predicate, for every `qa < 2^100`**: the probability that the
deployed receipt verifier accepts the prover's frames at the prover's own statement while `JRelD` fails at the
adaptive families is at most `qa·runQ·u + runCB Bd·u + 3·qa·u + εCen`. -/
theorem jrun_closed_q100_ARB {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    {σ : Type} (Vs : σ → WireVerify.PublicInstance PB) (eHs : σ → (HIn → Dig) → Entry (WireVerify.Layout PB))
    (Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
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
    (iP iA f : ℕ) (lbl : List UInt8) (lo hi : ℕ → ℕ) (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂)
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
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (hqa : qa < 2 ^ 100) (bV : ℕ) (hbV : ∀ s, bVJ hdr p (Vs s) J nB cfg F ≤ bV)
    (hV : bV + nV + 1 ≤ 2 ^ 63)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (A.runLog G).2
      ((vAs domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0 (A.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((A.runLog G).2
        ++ ((vAs domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0 (A.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (bud : JWin5 → ℕ) (Bd : ℕ) (hbud : ∑ w, bud w ≤ Bd)
    (hbT : ∀ k : Fin blocks, bud (.inr (k, .first)) = budB .first ∧ bud (.inr (k, .later)) = budB .later)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (bud w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInWR (ForestJ.forestJ R Ks L st hinj hst)
        (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl cR lo hi k.1)).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
      blocks (aSegs A) ev X b4)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB L → Dig =>
      RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G
      ∧ ¬ CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
        blocks (aSegs A) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
        blocks (aSegs A) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
        blocks (aSegs A) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
        blocks (aSegs A) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => aAcc Vs eHs A G
        ∧ ¬ JRelD U key domain hs hL (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
          blocks (aSegs A) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB Bd : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ + εCen := by
  let C := ForestJ.forestJ R Ks L st hinj hst
  let Stp := WinSt.stepsF R Ks L off Wf hWf hW64
  let vF := vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF R Ks L × Dig) → Prop :=
    fun k => ctInWR C (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl cR lo hi k.1
  let Cm := runF C Stp (A.bind vF) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ R Ks st hinj hst) (Cm.runLog G).2
  let CenBad : (QB L → Dig) → Prop := fun G =>
    RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G
    ∧ ¬ CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G
  let Xw' : JWin5 → (QB L → Dig) → Prop := fun w G =>
    if w = (.inl .census : JWin5) then CenBad G else Xw w G
  let Ev : JWin5 → (QB L → Dig) → Prop := evWin C Stp Wd (AsmInst.runP A vF) chs
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInWR_wdCT_disj C _ iP iA f lbl cR lo hi hrg k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks ++
        chs ((A.bind vF).run G)) ≤ ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT)
      (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) chs
      (fun G => (A.bind vF).run G) (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CTB C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) bud hbT hRbud (hTwF' G) (hTwL G))
  have hvB : ∀ o, (vF o).Bounded bV := fun o =>
    (VLogF.vOCJsF_bounded domain key hdr Vi p cx0 (Vs o.1) J nB d0 tags cfg F o0 o.2).mono (hbV o.1)
  have hCmB : Cm.Bounded (qa + bV + nV) :=
    ((hA.bind hvB).bind (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB := guessJ_prob_le R Ks st hinj hst Cm (qa + bV + nV) hCmB
  have hXw_eq : ∀ w : JWin5, w ≠ .inl .census → Xw' w = Xw w := by
    intro w hw
    funext G
    simp only [Xw', ite_eq_right_iff]
    intro h
    exact False.elim (hw h)
  have hcCen' : ∀ G,
      RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G →
      ¬ CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G →
      Ev (.inl .census) G ∨ Xw' (.inl .census) G := by
    intro G hacc hnc
    simpa only [Xw', ↓reduceIte] using
      CBStg.cbCen_cover C Stp (AsmInst.runP A vF) chs _ _ G hacc hacc hnc
  have hposF : ∀ G, PosN C Stp G (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56
      (A.runLog G).2 ((vF (A.run G)).runLog G).2 := fun G => by
    rw [vA_log domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0 G (A.run G)]
    exact hposN G
  have hrepF : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ ((A.runLog G).2 ++ ((vF (A.run G)).runLog G).2).map Prod.fst := fun G => by
    rw [vA_log domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0 G (A.run G)]
    exact hrep G
  have hhacc := hacc5_gen U key domain hs hL (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
    (aSegs A) ev X fams b4 fH InSat OutSat π ix hlp lkIn lkOut Ev Xw' hcCen'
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
  have hmain := jrun_rel_genL U key domain hs hL (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A)
    (aJT Vs A) (aSegs A) hU (aAcc Vs eHs A) (aRunAcc_of_acc Vs eHs Ics A) C Stp Wd cR cT hRT hroot εJ he hdis
    ctP hdisj ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ) (fun _ => le_rfl) (fun _ => le_rfl)
    hround hstab chs hwin ℓ hℓ nV hnV A qa hA vF bV hvB
    (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) hℓr
    (XpOf C Stp _ 56 A vF hposF) 56 (hpos_of_posN C Stp _ 56 A vF hposF).1
    (hpos_of_posN C Stp _ 56 A vF hposF).2 hrepF (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) hB Xg hcovL
    ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut (bndOf Ev) hBr hcsIO Ev Xw'
    (fun w G h => evWin_hEv C Stp Wd (AsmInst.runP A vF) chs w G h) hhacc
  have hrhs := rhsJ_unitsB_q100 bud Bd hbud cR cT hRT qa bV nV hqa hV
    (∑ w : JWin5, (bud w : ℝ≥0∞) * uJ) le_rfl
    ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun w hw => ?_))) hSide
      rw [hXw_eq w (Finset.ne_of_mem_erase hw)])
    (prH Xg) hXgB
  have hsplit : (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ
      + collBound (qa + bV + nV) Dig
      + collBound (qa + bV + nV + 1) Dig
      + ∑ w : JWin5, prH (Xw' w)
      + prH Xg
    ≤ (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (bud w : ℝ≥0∞) * uJ
      + collBound (qa + bV + nV) Dig
      + collBound (qa + bV + nV + 1) Dig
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

end AdaptClosed

/-! ## Non-vacuity -/

/-- The component's non-vacuity is the full-range constant's (`QUnitsJ.nonVacuitySpec`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := QUnitsJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := QUnitsJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJRB
