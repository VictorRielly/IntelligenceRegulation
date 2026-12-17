/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108): **the deployed J7 witness bundle without the free census
premise, and the per-statement run soundness at J's constant**.

* `J7FixedStmtVerifyDataT`: `J7DeployedSoundness.J7FixedStmtVerifyData`'s fields without `εCen`, `hCen` and `hCenLe`,
  plus the field facts `hcardK` (`|K'| = p²`), `hbij`, the length facts `h64`, `hL384`, `hLJ`, the census-claims pin
  `hEv`, and the census data `cen : CenDataJT.J7CensusT ...` (which pins the relation's `ev` and `X`).
* `jDeployed_verifyH_closed_JT_le`: at a fixed statement `s`, `Pr[verify accepts ∧ ¬ JRelD] ≤ ConstJT.εJT qa`,
  through `CenDataJT.jrun_JH4F_closed_JTc` and `jDeployed_verify_iff`. This is the per-statement run soundness the
  adaptive lift consumes.
* `εJ95 q = q·2^-100 + 2^-95` (D105's form) and `jDeployed_knowledgeSound_JT`: `KnowledgeSound ... εJ95` under the
  SAME two premises as `jDeployed_knowledgeSound_d105` (`hStmtReduce`, `hExtractSound`), with the twin in place of
  `J7FixedStmtVerifyData`. Those two premises are the reduction lane's open items (the cross-model audit, items 4
  and 5: `hStmtReduce` carries the adaptive conclusion, `hExtractSound` is not satisfiable as stated); this theorem is
  an interface, not a proof of the D63 soundness statement.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `εJ95 0 < 1`, `εJT 0 ≤ εJ95 0`, and `εJ95 0 < εJ_d105 0` (strictly below
the old `2^-94` profile).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.CenDataJT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF (jrun_JH4F_closed_cen_d105 jrun_JH4F_closed_d105_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.J7DeployedSoundness
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.CenDataJT (J7CensusT jrun_JH4F_closed_JTc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (εJT εJT_le_d105)
open ZK60.Circuit (GF gP)

/-! ## 1. The twin bundle -/

open Classical in
/-- **The J7 witness bundle at a fixed statement, census included**: `J7FixedStmtVerifyData` without `εCen`, `hCen`,
`hCenLe`, with the census data `cen` and the field and length facts the census needs. No field states a soundness
bound. -/
structure J7FixedStmtVerifyDataT {Hdr PB Θ : Type} {R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0}
    (Lq : ℕ) (cfg : JDeployedConfig Hdr PB Θ R)
    {s : ClsStmt Hdr} (d : JDeployedStmtRelParams Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) : Type 1 where
  FPj : Type
  Rm : List UInt8 → Bool
  Ks : Option Dig → Prop
  [decKs : DecidablePred Ks]
  off : Option Dig → UInt64
  Wf : UInt64 → ℕ
  hWf : ∀ k, 0 < Wf k
  hW64 : ∀ k, Wf k ≤ 2 ^ 64
  hdr : List Op
  cx0 : IncCtx
  J : ℕ → JParams BlockSrc FPj
  nB : ℕ → ℕ
  d0 : BlockSrc × List Fp2 × List Fp2
  tags : Role → MTag
  cfgB : BlockCfg
  F : FirstOC Lq BlockSrc FPj
  o0 : JOut
  ι : Type
  [decι : DecidableEq ι]
  st : ι → QB Lq
  hinj : Function.Injective st
  hst : ∀ c, decodeLink (st c).2.1 = none
  Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks Lq) (QB Lq) Dig
    ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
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
  hdis : ∀ (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
    sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b
  iP : ℕ
  iA : ℕ
  f : ℕ
  lbl : List UInt8
  cr : Fin blocks → ι
  hcr : Function.Injective cr
  hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
    (∃ hs' : List (ForestJ.ItF Rm Ks Lq), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
    ¬ Wd.St w P τ →
    (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks Lq off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
      {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it
  hstab : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig)) (τ : List (ForestJ.ItF Rm Ks Lq × Dig)) (qs : List (QB Lq)),
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
    (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
    (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks Lq) (ds : List Dig),
      (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds) ↔
        Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).ents it ds))
  chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
    → List (ι × List (ForestJ.ItF Rm Ks Lq))
  hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd
  ℓ : ℕ
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ
  nV : ℕ
  hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) (chs o) ≤ nV
  hA : Adv.Bounded qa
  hq64 : qa + bVJ hdr d.prt (cfg.pubAt s) J nB cfgB F + nV + 1 ≤ 2 ^ 64
  hR_hd : (QB Lq → Dig) → List (ForestJ.ItF Rm Ks Lq)
  hT_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hA_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hP_hd : (QB Lq → Dig) → ℕ → List (ForestJ.ItF Rm Ks Lq)
  hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)).run G) →
    ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items <+:
        r.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items
  hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ
  hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) G
    (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
    ((FinJ.vOCJs cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2
  hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc q.1).chainOC
      (q.2.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((FinJ.vOCJs cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0 (Adv.run G)).runLog G).2).map Prod.fst
  eFst : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞
  eLat : List (ForestJ.ItF Rm Ks Lq × Dig) → ForestJ.ItF Rm Ks Lq → ℝ≥0∞
  heFst : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it
  heLat : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it
  bR : JWin5 → ℝ≥0∞
  hRw : ∀ G w, Wd.root w = cR →
    cW (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w
  hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ
  hTwF : ∀ G, ∀ k < blocks,
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eFst G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ
  hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc cT).vSumFrom eLat G []
    ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ
  hcovL : ∀ w H P τ qs pre it post,
    ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
      (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
        (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
    Wd.heads w (OC.run H (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0))) = pre ++ it :: post →
    Wd.s w ≤ pre.length →
    τ = ((ForestJ.forestJ Rm Ks Lq st hinj hst).toEnc (Wd.root w)).chainFrom H []
      (pre.flatMap (WinSt.stepsF Rm Ks Lq off Wf hWf hW64).items) →
    (∀ z ∈ qs, z ∈ P.map Prod.fst) →
    P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      (Adv.bind (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs)).2 →
    (wdCT Wd (fun k => ctInW (ForestJ.forestJ Rm Ks Lq st hinj hst)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks Lq off) iP iA f lbl (cr k))).inW w P τ
  fams : List (ℕ × ℕ)
  hFm : ZK60.Circuit.FamsOK fams
  hW : ∀ k, ZK60.Layout.W16Widths (d.S k) fams
  h24 : ∀ k, (d.S k).h24 = true
  fH : (HIn → Dig) → d.SrcC → FirstBlock d.FP
  hlp : ℕ → (QB Lq → Dig) → Prop
  lkIn : (QB Lq → Dig) → Prop
  lkOut : (QB Lq → Dig) → Prop
  hBr : JcBrH cfg.key cfg.domain (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
    (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
    (fun G => Adv.run G) (jb4Base d.b4) fH
  hcsIO : JcCsIO4 d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
    (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
    blocks (fun G => Adv.run G) d.ev d.X d.b4
  Xw : JWin5 → (QB Lq → Dig) → Prop
  hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ
  hcInLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G → lkIn G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inLk) G
      ∨ Xw (.inl .inLk) G
  hcInSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) d.U d.ev d.X G →
    ¬ d.InSat G → ¬ lkIn G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .inSd) G
      ∨ Xw (.inl .inSd) G
  hcOutLk : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G → lkOut G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outLk) G
      ∨ Xw (.inl .outLk) G
  hcOutSd : ∀ G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    CensusOK (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) d.U d.ev d.X G →
    ¬ d.OutSat G → ¬ lkOut G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inl .outSd) G
      ∨ Xw (.inl .outSd) G
  hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evFirst d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    ¬ bndOf (evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs) k.1 G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .first)) G
      ∨ Xw (.inr (k, .first)) G
  hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evLater cfg.key cfg.domain k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .later)) G
      ∨ Xw (.inr (k, .later)) G
  hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evM d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .m)) G
      ∨ Xw (.inr (k, .m)) G
  hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evSc d.U cfg.key cfg.domain d.hs d.hL k.1 ((jcAt4H (d.b4 k.1) fH G).atG cfg.key cfg.domain d.hs d.hL G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .sc)) G
      ∨ Xw (.inr (k, .sc)) G
  hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    ¬ (¬ evRel d.U cfg.key cfg.domain d.hs d.hL k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .rel)) G
      ∨ Xw (.inr (k, .rel)) G
  hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evLk d.U cfg.key cfg.domain d.hs d.hL fams k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) G → ¬ hlp k.1 G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .lk)) G
      ∨ Xw (.inr (k, .lk)) G
  hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
      (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s)) blocks
      (fun G => Adv.run G) G →
    evIO d.U cfg.key cfg.domain d.hs d.hL d.π d.ix k.1 (jcAtH (jb4At cfg.key cfg.domain d.hs d.hL d.b4 G k.1) fH G) (d.X G) G →
    evWin (ForestJ.forestJ Rm Ks Lq st hinj hst) (WinSt.stepsF Rm Ks Lq off Wf hWf hW64)
      Wd (AsmInst.runP Adv (vOCJsF cfg.domain cfg.key hdr d.Vi d.prt cx0 (cfg.pubAt s) J nB d0 tags cfgB F o0)) chs (.inr (k, .io)) G
      ∨ Xw (.inr (k, .io)) G
  hcardK : Fintype.card d.K' = gP ^ 2
  hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) d.U)
  h64 : 64 ≤ Lq
  hL384 : 384 ≤ Lq
  hLJ : (startMsg (ascii ZK60.B6b.TowerExec.jointOpening)).length ≤ Lq
  hEv : ∀ G, (iR (cfg.pubAt s) d.Ic G).evalClaims = jEvalClaims
  cen : J7CensusT Lq d.U hbij h64 hLJ cfg.key cfg.domain d.hL (cfg.pubAt s) cfg.baseEntry cfg.hw s d.Ic Adv qa
    d.ev d.X

attribute [instance] J7FixedStmtVerifyDataT.decKs J7FixedStmtVerifyDataT.decι

/-! ## 2. Per-statement run soundness at `εJT` -/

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
/-- **Deployed J7 run soundness at a fixed statement, at J's constant**: from the twin bundle, the probability that
`jDeployedShieldProtocol` accepts `s` while `JRelD` fails is at most `ConstJT.εJT qa` (`≤ qa·2^-100 + 2^-95`). -/
theorem jDeployed_verifyH_closed_JT_le {s : ClsStmt Hdr} (d : JDeployedStmtRelParams Lq cfg s)
    (Adv : OC (QB Lq) Dig JFrames) (qa : ℕ) (vd : J7FixedStmtVerifyDataT Lq cfg d Adv qa) :
    prH (fun G : QB Lq → Dig =>
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
        G () (some s) (.ok (Adv.run G)) = true
      ∧ ¬ JRelD d.U cfg.key cfg.domain d.hs d.hL (iEH (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s))
        (iR (cfg.pubAt s) d.Ic) (iB (cfg.pubAt s)) (iI (cfg.pubAt s)) (iBT (cfg.pubAt s)) (iJT (cfg.pubAt s))
        blocks (fun G => Adv.run G) d.ev d.X (jb4Base d.b4) d.InSat d.OutSat d.π d.ix G)
      ≤ εJT qa := by
  refine le_trans (prH_mono ?_) (jrun_JH4F_closed_JTc d.U d.hU vd.hcardK vd.hbij vd.h64 vd.hL384 vd.hLJ
    vd.Rm vd.Ks vd.off vd.Wf vd.hWf vd.hW64 cfg.key cfg.domain d.hs d.hL (cfg.pubAt s) cfg.baseEntry cfg.hw s
    d.Ic vd.hEv vd.hdr vd.cx0 vd.J vd.nB vd.d0 vd.tags vd.cfgB vd.F vd.o0 vd.st vd.hinj vd.hst vd.Wd
    vd.cR vd.cT vd.cA vd.cP vd.hRT vd.hAR vd.hAT vd.hPR vd.hPT vd.hroot vd.he vd.hdis
    vd.iP vd.iA vd.f vd.lbl vd.cr vd.hcr vd.hround vd.hstab vd.chs vd.hwin vd.ℓ vd.hℓ vd.nV vd.hnV
    Adv qa vd.hA vd.hq64 vd.hR_hd vd.hT_hd vd.hA_hd vd.hP_hd vd.hpfx vd.hℓr vd.hposN vd.hrep
    vd.eFst vd.eLat vd.heFst vd.heLat vd.bR vd.hRw vd.hRbud vd.hTwF vd.hTwL vd.hcovL
    d.ev d.X vd.fams vd.hFm vd.hW vd.h24 d.b4 vd.fH d.InSat d.OutSat d.π d.ix vd.hlp vd.lkIn vd.lkOut
    vd.hBr vd.hcsIO vd.Xw vd.hSide
    vd.hcInLk vd.hcInSd vd.hcOutLk vd.hcOutSd vd.hcFirst vd.hcLater vd.hcM vd.hcSc vd.hcRel vd.hcLk vd.hcIO
    vd.cen)
  intro G ⟨hv, hn⟩
  refine ⟨?_, hn⟩
  obtain ⟨s', fs', hs', hfs', hver⟩ :=
    (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G ()
      (some s) (.ok (Adv.run G))).mp hv
  cases hs'
  cases hfs'
  exact hver

end Bridge

/-! ## 3. D105's error profile and the knowledge-soundness interface -/

/-- **D105's soundness profile**: `q·2^-100 + 2^-95`. -/
noncomputable def εJ95 (q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95

theorem εJ95_lt_one : εJ95 0 < 1 := by
  unfold εJ95
  rw [Nat.cast_zero, zero_mul, zero_add, inv_two_pow_eq]
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

/-- `εJ95 0 = 2^-95` is strictly below the old profile's `εJ_d105 0 = 2^-94`. -/
theorem εJ95_lt_d105 : εJ95 0 < εJ_d105 0 := by
  unfold εJ95 εJ_d105
  rw [Nat.cast_zero, zero_mul, zero_add, zero_add, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_lt_inv]
  have h : ((2 ^ 94 : ℕ) : ℝ≥0∞) < ((2 ^ 95 : ℕ) : ℝ≥0∞) := Nat.cast_lt.mpr (by norm_num)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem one_le_εJ95_of_ge {q : ℕ} (hq : 2 ^ 100 ≤ q) : 1 ≤ εJ95 q := by
  unfold εJ95
  refine le_trans ?_ le_self_add
  have hcast : ((2 ^ 100 : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) := Nat.cast_le.mpr hq
  calc (1 : ℝ≥0∞) = ((2 ^ 100 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞)) := by
        rw [mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
    _ = ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := by
        rw [inv_two_pow_eq, Nat.cast_one]
    _ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 := mul_le_mul_left hcast _

/-- `εJT qa ≤ εJ95 q` for `qa ≤ q`. -/
theorem εJT_le_εJ95 {qa q : ℕ} (h : qa ≤ q) : εJT qa ≤ εJ95 q := by
  refine (εJT_le_d105 qa).trans ?_
  unfold εJ95
  gcongr

private theorem prH_le_oneT {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (E : (Q → D) → Prop) : prH E ≤ 1 := by
  have hm : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | E H} ≤
      (PMF.uniformOfFintype (Q → D)).toOuterMeasure Set.univ :=
    (PMF.uniformOfFintype (Q → D)).toOuterMeasure.mono (Set.subset_univ _)
  exact hm.trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))

section KS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : RunShape.ClassifyRunPublicP RunShape.Shield.shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

open Classical in
/-- **Knowledge-soundness interface at D105's profile**: `jDeployed_knowledgeSound_d105` with the twin bundle (census
included) and `εJ95` in place of `εJ_d105`. `hStmtReduce` and `hExtractSound` are unchanged; both are open items of
the reduction lane, so this theorem does NOT prove the D63 soundness statement. -/
theorem jDeployed_knowledgeSound_JT
    (Ext : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames →
      (classifyModelP R).Input × EpxSalt 6 × EpxSalt 6)
    (stmtRel : (s : ClsStmt Hdr) → JDeployedStmtRelParams Lq cfg s)
    (hStmtReduce : ∀ (q : ℕ) (A : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)),
      q < 2 ^ 100 → A.Bounded q →
      ∃ (s : ClsStmt Hdr) (qa : ℕ) (Adv : OC (QB Lq) Dig JFrames),
        qa ≤ q
        ∧ Nonempty (J7FixedStmtVerifyDataT Lq cfg (stmtRel s) Adv qa)
        ∧ prH (fun G =>
            ∃ s' fs', (A.runLog G).1.1 = some s' ∧ (A.runLog G).1.2 = .ok fs'
              ∧ verifyReceiptH (liftH G) (cfg.pubAt s') (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s') fs' = some ()
              ∧ ¬ jDeployedRel Lq cfg stmtRel s' (outOfA Lq A) G)
          ≤ prH (fun G =>
            (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
              G () (some s) (.ok (Adv.run G)) = true
            ∧ ¬ jDeployedRel Lq cfg stmtRel s (fun G => Adv.run G) G))
    (hExtractSound : ∀ W lg s out G, jDeployedRel Lq cfg stmtRel s out G →
      let P := jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      let e := Ext lg (some s) (.ok (out G))
      (classifyModelP R).admissible e.1
        ∧ P.opensIn G (some s) e.1 e.2.1
        ∧ P.ypub (some s) = (classifyModelP R).publicPart ((classifyModelP R).forward W e.1)
        ∧ P.opensOut G (some s) ((classifyModelP R).hiddenPart ((classifyModelP R).forward W e.1)) e.2.2) :
    KnowledgeSound (classifyModelP R)
      (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) εJ95 := by
  refine ⟨Ext, fun W q A hA => ?_⟩
  by_cases hq : q < 2 ^ 100
  · let A' : OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames) := A
    have hA' : A'.Bounded q := hA
    obtain ⟨s, qa, Adv, hqaLe, ⟨vd⟩, hred⟩ := hStmtReduce q A' hq hA'
    have hstep1 :
        prH (fun G =>
          (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify
            G W (A'.runLog G).1.1 (A'.runLog G).1.2 = true
          ∧ ¬ (let e := Ext (A'.runLog G).2 (A'.runLog G).1.1 (A'.runLog G).1.2
              (classifyModelP R).admissible e.1
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn
                    G (A'.runLog G).1.1 e.1 e.2.1
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).ypub (A'.runLog G).1.1
                    = (classifyModelP R).publicPart ((classifyModelP R).forward W e.1)
                ∧ (jDeployedShieldProtocol Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut
                    G (A'.runLog G).1.1
                    ((classifyModelP R).hiddenPart ((classifyModelP R).forward W e.1)) e.2.2))
        ≤ prH (fun G =>
          ∃ s' fs', (A'.runLog G).1.1 = some s' ∧ (A'.runLog G).1.2 = .ok fs'
            ∧ verifyReceiptH (liftH G) (cfg.pubAt s') (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s') fs' = some ()
            ∧ ¬ jDeployedRel Lq cfg stmtRel s' (outOfA Lq A') G) := by
      refine prH_mono (fun G ⟨hv, hbad⟩ => ?_)
      obtain ⟨s', fs', hs', hfs', hver⟩ :=
        (jDeployed_verify_iff Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G W
          (A'.runLog G).1.1 (A'.runLog G).1.2).mp hv
      refine ⟨s', fs', hs', hfs', hver, fun hrel => hbad ?_⟩
      have hout : outOfA Lq A' G = fs' := by dsimp only [outOfA]; rw [hfs']
      have hex := hExtractSound W (A'.runLog G).2 s' (outOfA Lq A') G hrel
      dsimp only at hex ⊢
      rw [hs', hfs']
      simpa only [hout] using hex
    have hclosed := jDeployed_verifyH_closed_JT_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (stmtRel s) Adv qa vd
    exact hstep1.trans (hred.trans (hclosed.trans (εJT_le_εJ95 hqaLe)))
  · have hqge : 2 ^ 100 ≤ q := Nat.le_of_not_lt hq
    exact (prH_le_oneT _).trans (one_le_εJ95_of_ge hqge)

end KS

/-! ## 4. Non-vacuity -/

/-- `εJ95 0 < 1`, `εJT 0 ≤ εJ95 0`, and `εJ95 0 < εJ_d105 0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q := εJ95 q < 1 ∧ εJT q ≤ εJ95 q ∧ εJ95 q < εJ_d105 q

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, εJ95_lt_one, εJT_le_εJ95 le_rfl, εJ95_lt_d105⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT
