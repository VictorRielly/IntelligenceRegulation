/-
Profile J (`w16b6j-dev-v1`) deployed run soundness for every `qa < 2^100`: **`J7DeployedSoundness`'s
`jDeployed_verifyH_closed_d105_le` twin with the `2^64` query limit removed.**

`jDeployed_verifyH_closed_d105_le_q100` bounds the probability that `jDeployedShieldProtocol.verify` accepts at a
fixed statement `s` while `JRelD` fails by `qa · 2^-100 + 2^-95 + εCen`, for every `qa < 2^100` (premise
`hqa`), with the verifier-side `bV + nV + 1 ≤ 2^63` (premise `hV`). It goes through
`KnowQ100J.jrun_JH4F_closed_cen_d105_q100` and `J7DeployedSoundness.jDeployed_verify_iff`. The statement is still
fixed before the oracle is sampled; the adaptive statement is the next step (see the lane record).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `QRangeJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KnowQ100J

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.DeployedQ100J

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.JProductionReadyBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
  (JDeployedConfig jDeployedShieldProtocol)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)

open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness (jDeployed_verify_iff)

section Bridge

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)


open Classical in
/-- **`jDeployed_verifyH_closed_d105_le` for every `qa < 2^100`** (`hq64` replaced by `qa < 2^100` and
`bVJ + nV + 1 ≤ 2^63`). -/
theorem jDeployed_verifyH_closed_d105_le_q100
    {Vi : IncV} {p : RtPart}
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
    [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
    [DecidableEq Cf]
    {SrcC FP FPj : Type} {S : ℕ → ZK60.Block.BlockShape}
    {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (s : ClsStmt Hdr)
    (Ic : RtInc Lq (fun _ : Unit => Vi) (fun _ => SigAd.gIn (cfg.pubAt s)) p)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfgB : BlockCfg) (F : FirstOC Lq BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks Lq) (QB Lq) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF Rm Ks Lq), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks Lq off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig)) (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) (qs : List (QB Lq)),
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks Lq) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF Rm Ks Lq)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB Lq) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hqa : qa < 2 ^ 100) (hV : bVJ hdr p (cfg.pubAt s) J nB cfgB F + nV + 1 ≤ 2 ^ 63)
    (hR_hd : (QB Lq → Dig) → List (ForestJ.ItF Rm Ks Lq))
    (hT_hd hA_hd hP_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((FinJ.vOCJs cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((FinJ.vOCJs cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
          (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ Rm Ks Lq st hinj hst)
        (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks Lq off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB Lq → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB Lq → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB Lq → Dig) → Prop)
    (lkIn lkOut : (QB Lq → Dig) → Prop)
    (hBr : JcBrH cfg.key cfg.domain (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U cfg.key cfg.domain hs hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
      blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB Lq → Dig =>
      RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evFirst U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evLater cfg.key cfg.domain k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evM U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evSc U cfg.key cfg.domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG cfg.key cfg.domain hs hL G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      ¬ (¬ evRel U cfg.key cfg.domain hs hL k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evLk U cfg.key cfg.domain hs hL fams k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
        (fun G => Adv.run G) G →
      evIO U cfg.key cfg.domain hs hL π ix k.1 (jcAtH (jb4At cfg.key cfg.domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr Vi p cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD U cfg.key cfg.domain hs hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
        blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εCen := by
  refine le_trans (prH_mono ?_) (KnowQ100J.jrun_JH4F_closed_cen_d105_q100 U hU Rm Ks off Wf hWf hW64 cfg.key cfg.domain hs hL
    (cfg.pubAt s) cfg.baseEntry cfg.hw s Ic hdr cx0 J nB d0 tags cfgB F o0 st hinj hst Wd
    cR cT cA cP hRT hAR hAT hPR hPT hroot he hdis iP iA f lbl cr hcr hround hstab chs hwin ℓ hℓ nV hnV
    Adv qa hA hqa hV hR_hd hT_hd hA_hd hP_hd hpfx hℓr hposN hrep eFst eLat heFst heLat bR hRw hRbud hTwF hTwL
    hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut hBr hcsIO Xw εCen hCen hSide
    hcInLk hcInSd hcOutLk hcOutSd hcFirst hcLater hcM hcSc hcRel hcLk hcIO)
  intro G ⟨hv, hn⟩
  refine ⟨?_, hn⟩
  obtain ⟨s', fs', hs', hfs', hver⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G ()
      (some s) (.ok (Adv.run G))).mp hv
  cases hs'
  cases hfs'
  exact hver

end Bridge

/-! ## Non-vacuity -/

/-- The component's non-vacuity is the final arithmetic step's (`QRangeJ.nonVacuitySpec`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := QRangeJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := QRangeJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.DeployedQ100J
