/-
Profile J (`w16b6j-dev-v1`) knowledge soundness for an ADAPTIVELY CHOSEN statement at the corrected per-window replay
budget (FINDING 16, option (b)): **the adaptive run data over `AdaptRunJRB.jrun_closed_q100_ARB`**.

* `JAdaptRunDataRB`: `AdaptDataJR.JAdaptRunDataR` with `hRbud` against a budget `bud` (`Σ bud ≤ 3909225842`, first
  and later entries `budB`'s); at `bud := RbudJ.budNC` the J7 lane's `ConstJB.hbud_NC`, `hbT_NC`, `RbudJ.hRbudJ` meet
  them. No field states a soundness bound.
* **`JAdaptRunDataRB.bound`**: `Pr[aAcc ∧ ¬ JRelD]` at the adaptive families is at most
  `qa·runQ·u + runCB 3909225842·u + 3·qa·u + εCen` for every `qa < 2^100`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `AdaptDeployedJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptRunJRB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJRB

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJ (vA vAs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptRunJRB (jrun_closed_q100_ARB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)

open Classical in
/-- **The adaptive J7 run data at a prover `A` with `qa` queries, ranged block predicate**: every input of `AdaptRunJ.jrun_closed_q100_A`
(`AdaptRunJR.jrun_closed_q100_AR`) except the prover, its statement map and the entry, as named fields. No field states a soundness bound; the census
probability `hCen` is the one probability premise, and it is the next step of the adaptive lift. -/
structure JAdaptRunDataRB {PB : Type} {L : ℕ} {σ : Type} (key : Option Dig) (domain : List UInt8)
    (Vs : σ → WireVerify.PublicInstance PB) (eHs : σ → (HIn → Dig) → Entry (WireVerify.Layout PB))
    (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) : Type 1 where
  FPj : Type
  Vi : IncV
  p : RtPart
  Ct : Type
  Cw : Type
  Cg : Type
  Cj : Type
  Cd : Type
  Cf : Type
  [fCt : Fintype Ct]
  [fCw : Fintype Cw]
  [fCg : Fintype Cg]
  [fCj : Fintype Cj]
  [fCd : Fintype Cd]
  [fCf : Fintype Cf]
  [dCt : DecidableEq Ct]
  [dCw : DecidableEq Cw]
  [dCg : DecidableEq Cg]
  [dCj : DecidableEq Cj]
  [dCd : DecidableEq Cd]
  [dCf : DecidableEq Cf]
  SrcC : Type
  FP : Type
  S : ℕ → ZK60.Block.BlockShape
  Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf
  K' : Type
  [inst1 : Field K']
  [inst2 : Fintype K']
  [inst3 : Algebra GF K']
  U : K'
  hU : U ^ 2 = algebraMap GF K' 7
  R : List UInt8 → Bool
  Ks : Option Dig → Prop
  [inst4 : DecidablePred Ks]
  off : Option Dig → UInt64
  Wf : UInt64 → ℕ
  hWf : ∀ k, 0 < Wf k
  hW64 : ∀ k, Wf k ≤ 2 ^ 64
  hs : decodeLink (startMsg domain) = none
  hL : (startMsg domain).length ≤ L
  Ics : ∀ s, RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p
  hdr : List Op
  cx0 : IncCtx
  J : ℕ → JParams BlockSrc FPj
  nB : ℕ → ℕ
  d0 : BlockSrc × List Fp2 × List Fp2
  tags : Role → MTag
  cfg : BlockCfg
  F : FirstOC L BlockSrc FPj
  o0 : JOut
  ι : Type
  [inst5 : DecidableEq ι]
  st : ι → QB L
  hinj : Function.Injective st
  hst : ∀ c, decodeLink (st c).2.1 = none
  Wd : RunFS.Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment
      × Dig)) × List (List Op) × List Op)
  cR : ι
  cT : ι
  cA : ι
  cP : ι
  hRT : cR ≠ cT
  hAR : cA ≠ cR
  hAT : cA ≠ cT
  hPR : cP ≠ cR
  hPT : cP ≠ cT
  hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w
  he : ∀ w τ it, Wd.e w τ it ≤ εJ w
  hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR → sgJB w = some a → sgJB w'
      = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b
  iP : ℕ
  iA : ℕ
  f : ℕ
  lbl : List UInt8
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂
  hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap
      (WinSt.stepsF R Ks L off Wf hWf hW64).items) → ¬ Wd.St w P τ → (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L
      off Wf hWf hW64).wd it) → Dig)).toOuterMeasure {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents
      it (List.ofFn b))} ≤ Wd.e w τ it
  hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y
      ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) → (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks
      L) (ds : List Dig), (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔ Wd.St w P' (τ ++
      (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds))
  chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) → List (ι ×
      List (ForestJ.ItF R Ks L))
  hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd
  ℓ : ℕ
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ
  nV : ℕ
  hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV
  hA : A.Bounded qa
  hqa : qa < 2 ^ 100
  bV : ℕ
  hbV : ∀ s, bVJ hdr p (Vs s) J nB cfg F ≤ bV
  hV : bV + nV + 1 ≤ 2 ^ 63
  hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L)
  hT_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L)
  hA_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L)
  hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L)
  hpfx : ∀ G q, q ∈ chs ((A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)).run G) → ∃ r ∈ repJ cR cT cA cP
      (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks, r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf
      hW64).items <+: r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items
  hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks, (q.2.flatMap (WinSt.stepsF R Ks L
      off Wf hWf hW64).items).length ≤ ℓ
  hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G (repJ cR cT cA cP
      (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (A.runLog G).2 ((vAs domain key hdr Vi p cx0 Vs J nB d0 tags
      cfg F o0 (A.run G)).runLog G).2
  hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks, ∀ z ∈ OC.queries G
      (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf
      hW64).items)), z ∈ ((A.runLog G).2 ++ ((vAs domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0 (A.run G)).runLog
      G).2).map Prod.fst
  eFst : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞
  eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞
  heFst : ∀ (k : Fin blocks) τ it, (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else
      0) ≤ eFst τ it
  heLat : ∀ (k : Fin blocks) τ it, (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else
      0) ≤ eLat τ it
  bR : JWin5 → ℝ≥0∞
  hRw : ∀ G w, Wd.root w = cR → cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w
      (cR, hR_hd G) ≤ bR w
  bud : JWin5 → ℕ
  hbud : ∑ w, bud w ≤ 3909225842
  hbT : ∀ k : Fin blocks, bud (.inr (k, .first)) = budB .first ∧ bud (.inr (k, .later)) = budB .later
  hRbud : ∀ w, Wd.root w = cR → bR w ≤ (bud w : ℝ≥0∞) * uJ
  hTwF : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap
      (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ
  hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G [] ((hT_hd G k).flatMap
      (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ
  hcovL : ∀ w H P τ qs pre it post, ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (OC.runLog H (runF (ForestJ.forestJ R Ks L
      st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F
      o0)) chs)).2 → NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf
      hW64) (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs)).2 → ((ForestJ.forestJ R Ks L st hinj
      hst).toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H (A.bind (vA domain key hdr Vi p cx0 Vs J nB d0 tags
      cfg F o0))) = pre ++ it :: post → Wd.s w ≤ pre.length → τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root
      w)).chainFrom H [] (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) → (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) (A.bind (vA
      domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs)).2 → (wdCT Wd (fun k => ctInWR (ForestJ.forestJ R Ks L st
      hinj hst) (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl cR lo hi k.1)).inW w P τ
  ev : (ℕ → K') → ℕ → ℕ → List K' → K'
  X : (QB L → Dig) → ℕ → K'
  fams : List (ℕ × ℕ)
  hFm : ZK60.Circuit.FamsOK fams
  hW : ∀ k, ZK60.Layout.W16Widths (S k) fams
  h24 : ∀ k, (S k).h24 = true
  b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)
  fH : (HIn → Dig) → SrcC → FirstBlock FP
  InSat : (QB L → Dig) → Prop
  OutSat : (QB L → Dig) → Prop
  π : K' → GF
  ix : Ct × Cw → ℕ
  hlp : ℕ → (QB L → Dig) → Prop
  lkIn : (QB L → Dig) → Prop
  lkOut : (QB L → Dig) → Prop
  hBr : JcBrH key domain (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) (jb4Base
      b4) fH
  hcsIO : JcCsIO4 U key domain hs hL (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A)
      ev X b4
  Xw : JWin5 → (QB L → Dig) → Prop
  εCen : ℝ≥0∞
  hCen : prH (fun G : QB L → Dig => RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks
      (aSegs A) G ∧ ¬ CensusOK (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U
      ev X G) ≤ εCen
  hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ
  hcInLk : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain
      key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .inLk) G ∨ Xw (.inl .inLk) G
  hcInSd : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → CensusOK
      (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G → ¬ InSat G → ¬
      lkIn G → evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA
      domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .inSd) G ∨ Xw (.inl .inSd) G
  hcOutLk : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → lkOut G
      → evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain
      key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .outLk) G ∨ Xw (.inl .outLk) G
  hcOutSd : ∀ G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) G → CensusOK
      (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A) U ev X G → ¬ OutSat G → ¬
      lkOut G → evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A
      (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inl .outSd) G ∨ Xw (.inl .outSd) G
  hcFirst : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks
      (aSegs A) G → evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ bndOf (evWin
      (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr
      Vi p cx0 Vs J nB d0 tags cfg F o0)) chs) k.1 G → evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L
      off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k,
      .first)) G ∨ Xw (.inr (k, .first)) G
  hcLater : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks
      (aSegs A) G → evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → evWin (ForestJ.forestJ R
      Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB
      d0 tags cfg F o0)) chs (.inr (k, .later)) G ∨ Xw (.inr (k, .later)) G
  hcM : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs A)
      G → evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → evWin (ForestJ.forestJ R Ks L
      st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB d0
      tags cfg F o0)) chs (.inr (k, .m)) G ∨ Xw (.inr (k, .m)) G
  hcSc : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs
      A) G → evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G → evWin (ForestJ.forestJ R
      Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr Vi p cx0 Vs J nB
      d0 tags cfg F o0)) chs (.inr (k, .sc)) G ∨ Xw (.inr (k, .sc)) G
  hcRel : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs
      A) G → ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) → evWin
      (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr
      Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G ∨ Xw (.inr (k, .rel)) G
  hcLk : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs
      A) G → evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G → evWin
      (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr
      Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G ∨ Xw (.inr (k, .lk)) G
  hcIO : ∀ (k : Fin blocks) G, RunAcc (aE eHs A) (aR Vs Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A) blocks (aSegs
      A) G → evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G → evWin
      (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (AsmInst.runP A (vA domain key hdr
      Vi p cx0 Vs J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G ∨ Xw (.inr (k, .io)) G

attribute [instance] JAdaptRunDataRB.fCt JAdaptRunDataRB.fCw JAdaptRunDataRB.fCg JAdaptRunDataRB.fCj JAdaptRunDataRB.fCd
  JAdaptRunDataRB.fCf JAdaptRunDataRB.dCt JAdaptRunDataRB.dCw JAdaptRunDataRB.dCg JAdaptRunDataRB.dCj JAdaptRunDataRB.dCd
  JAdaptRunDataRB.dCf JAdaptRunDataRB.inst1 JAdaptRunDataRB.inst2 JAdaptRunDataRB.inst3 JAdaptRunDataRB.inst4
  JAdaptRunDataRB.inst5

open Classical in
/-- **THE ADAPTIVE J7 RUN BOUND FROM THE DATA, AT THE CORRECTED BUDGET** (`AdaptRunJRB.jrun_closed_q100_ARB` at the
fields, `Bd = 3909225842`). -/
theorem JAdaptRunDataRB.bound {PB : Type} {L : ℕ} {σ : Type} {key : Option Dig} {domain : List UInt8}
    {Vs : σ → WireVerify.PublicInstance PB} {eHs : σ → (HIn → Dig) → Entry (WireVerify.Layout PB)}
    {A : OC (QB L) Dig (σ × List (List UInt8))} {qa : ℕ} (d : JAdaptRunDataRB key domain Vs eHs A qa) :
    prH (fun G : QB L → Dig => aAcc Vs eHs A G
        ∧ ¬ JRelD d.U key domain d.hs d.hL (aE eHs A) (aR Vs d.Ics A) (aB Vs A) (aI Vs A) (aBT Vs A) (aJT Vs A)
          blocks (aSegs A) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G)
      ≤ (qa : ℝ≥0∞) * ((runQ : ℕ) : ℝ≥0∞) * uJ + ((runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ + ((3 * qa : ℕ) : ℝ≥0∞) * uJ
        + d.εCen :=
  jrun_closed_q100_ARB d.U d.hU d.R d.Ks d.off d.Wf d.hWf d.hW64 key domain d.hs d.hL Vs eHs d.Ics d.hdr d.cx0 d.J
    d.nB d.d0 d.tags d.cfg d.F d.o0 d.st d.hinj d.hst d.Wd d.cR d.cT d.cA d.cP d.hRT d.hAR d.hAT d.hPR d.hPT d.hroot d.he d.hdis d.iP d.iA
    d.f d.lbl d.lo d.hi d.hrg d.hround d.hstab d.chs d.hwin d.ℓ d.hℓ d.nV d.hnV A qa d.hA d.hqa d.bV d.hbV d.hV d.hR_hd
    d.hT_hd d.hA_hd d.hP_hd d.hpfx d.hℓr d.hposN d.hrep d.eFst d.eLat d.heFst d.heLat d.bR d.hRw d.bud 3909225842 d.hbud d.hbT d.hRbud d.hTwF
    d.hTwL d.hcovL d.ev d.X d.fams d.hFm d.hW d.h24 d.b4 d.fH d.InSat d.OutSat d.π d.ix d.hlp d.lkIn d.lkOut d.hBr
    d.hcsIO d.Xw d.εCen d.hCen d.hSide d.hcInLk d.hcInSd d.hcOutLk d.hcOutSd d.hcFirst d.hcLater d.hcM d.hcSc
    d.hcRel d.hcLk d.hcIO


/-! ## Non-vacuity -/

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := AdaptDeployedJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := AdaptDeployedJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDataJRB
