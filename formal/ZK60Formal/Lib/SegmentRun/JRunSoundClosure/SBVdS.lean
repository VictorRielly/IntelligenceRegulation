/-
Profile J v2 (D109), the J7 bundle at S, session 5: **the constructor retargeted at the restated bundle
`BundleSG.J7DataTQS`** (ruling J7c-1: guarded covers, side allowance `εS`).

* **`J7RestS`**: `BundleSG.J7DataTQS`'s fields without `fH`, `hBr`, `hcsIO` (the first rung `fH` a parameter); every
  other field, its name and its type are `J7DataTQS`'s (the eleven covers guarded by `hcovL`'s guess and
  no-collision premises, `hSide ≤ sideN·u + εS`). **`J7RestS.toS`**: with a bridge and IO claims at that first rung
  it is a `J7DataTQS` (fields copied by name).
* **`vdS3`**: `J7DataTQS (laterChainR lrV2) … εS` at S's families read at the prover's statement, the pass
  `SBHBr.vOCS`, the first rung `SBHBr.fHS`; `hBr` is `SBHBr.hBrS`, `hcsIO` is `SBHBr.hcsIOS` moved to the bundle's
  matrix `X` by `hX`.
* **`vdSS3`**: `vdS3` at `SBVd.b4SS` (every value equation discharged).

Named inputs of `vdSS3` (none carries a conclusion): `D : J7RestS …` (the other lanes' fields and this lane's block
covers) and `hX` (the matrix pin on accepted runs). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBPar`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BundleSG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBVdS

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (runQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (runCB εJB hbud_NC hbT_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (budNC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ runCen_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTT (J7FixedStmtVerifyDataTT)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (JcBrHG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunLG (jrunClosedGQG)

open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG (J7DataTQS)


open Classical in
/-- **`J7DataTQS` without `fH`, `hBr`, `hcsIO`** (the first rung a parameter). -/
structure J7RestS {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
    [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
    {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    (LC : (HIn → Dig) → LaterCh) (U : K') (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k))
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ)
    {β : Type} (Adv : OC (QB L) Dig β) (segs : (QB L → Dig) → List Sg.Bytes) (qa : ℕ)
    {α : Type} (vOC : β → OC (QB L) Dig α) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (εS : ℝ≥0∞) : Type 1 where
  hU : U ^ 2 = algebraMap GF K' 7
  bV : ℕ
  hv : ∀ b, (vOC b).Bounded bV
  Rm : List UInt8 → Bool
  Ks : Option Dig → Prop
  [decKs : DecidablePred Ks]
  off : Option Dig → UInt64
  Wf : UInt64 → ℕ
  hWf : ∀ k, 0 < Wf k
  hW64 : ∀ k, Wf k ≤ 2 ^ 64
  ι : Type
  [decι : DecidableEq ι]
  st : ι → QB L
  hinj : Function.Injective st
  hst : ∀ c, decodeLink (st c).2.1 = none
  Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks L) (QB L) Dig α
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
  hdis : ∀ (τ : List (ForestJ.ItF Rm Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
    sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b
  iP : ℕ
  iA : ℕ
  f : ℕ
  lbl : List UInt8
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂
  hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
    (∃ hs' : List (ForestJ.ItF Rm Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) →
    ¬ Wd.St w P τ →
    (PMF.uniformOfFintype (Fin ((WinSt.stepsF Rm Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
      {b | Wd.St w P (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it
  hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF Rm Ks L × Dig)) (qs : List (QB L)),
    ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
    (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
    (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF Rm Ks L) (ds : List Dig),
      (Wd.St w P (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it ds) ↔
        Wd.St w P' (τ ++ (WinSt.stepsF Rm Ks L off Wf hWf hW64).ents it ds))
  chs : α → List (ι × List (ForestJ.ItF Rm Ks L))
  hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd
  ℓ : ℕ
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ
  nV : ℕ
  hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks L off Wf hWf hW64) (chs o) ≤ nV
  hA : Adv.Bounded qa
  hV : bV + nV + 1 ≤ 2 ^ 63
  hR_hd : (QB L → Dig) → List (ForestJ.ItF Rm Ks L)
  hT_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)
  hA_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)
  hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)
  hpfx : ∀ G q, q ∈ chs ((Adv.bind vOC).run G) →
    ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items <+:
        r.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items
  hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ
  hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) G
    (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
    ((vOC (Adv.run G)).runLog G).2
  hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks L st hinj hst).toEnc q.1).chainOC
      (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst
  eFst : List (ForestJ.ItF Rm Ks L × Dig) → ForestJ.ItF Rm Ks L → ℝ≥0∞
  eLat : List (ForestJ.ItF Rm Ks L × Dig) → ForestJ.ItF Rm Ks L → ℝ≥0∞
  heFst : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it
  heLat : ∀ (k : Fin blocks) τ it,
    (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it
  bR : JWin5 → ℝ≥0∞
  hRw : ∀ G w, Wd.root w = cR →
    cW (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w
  hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budNC w : ℝ≥0∞) * uJ
  hTwF : ∀ G, ∀ k < blocks,
    ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ
  hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
    ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ
  hcovL : ∀ w H P τ qs pre it post,
    ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst)
      (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    NoCollL (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      (Adv.bind vOC) chs)).2 →
    ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
    Wd.heads w (OC.run H (Adv.bind vOC)) = pre ++ it :: post →
    Wd.s w ≤ pre.length →
    τ = ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
      (pre.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) →
    (∀ z ∈ qs, z ∈ P.map Prod.fst) →
    P <+: (OC.runLog H (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      (Adv.bind vOC) chs)).2 →
    (wdCT Wd (fun k => ctInWR (ForestJ.forestJ Rm Ks L st hinj hst)
      (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK Rm Ks L off) iP iA f lbl cR lo hi k.1)).inW w P τ
  fams : List (ℕ × ℕ)
  hFm : ZK60.Circuit.FamsOK fams
  hW : ∀ k, ZK60.Layout.W16Widths (S k) fams
  h24 : ∀ k, (S k).h24 = true
  hlp : ℕ → (QB L → Dig) → Prop
  lkIn : (QB L → Dig) → Prop
  lkOut : (QB L → Dig) → Prop
  Xw : JWin5 → (QB L → Dig) → Prop
  hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ + εS
  hcInLk : ∀ G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 → lkIn G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inl .inLk) G
      ∨ Xw (.inl .inLk) G
  hcInSd : ∀ G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    CensusOK E R B I BT JT blocks
      segs U ev X G →
    ¬ InSat G → ¬ lkIn G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inl .inSd) G
      ∨ Xw (.inl .inSd) G
  hcOutLk : ∀ G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 → lkOut G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inl .outLk) G
      ∨ Xw (.inl .outLk) G
  hcOutSd : ∀ G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    CensusOK E R B I BT JT blocks
      segs U ev X G →
    ¬ OutSat G → ¬ lkOut G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inl .outSd) G
      ∨ Xw (.inl .outSd) G
  hcFirst : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
    ¬ bndOf (evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs) k.1 G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .first)) G
      ∨ Xw (.inr (k, .first)) G
  hcLater : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evLaterG LC key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .later)) G
      ∨ Xw (.inr (k, .later)) G
  hcM : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evMG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .m)) G
      ∨ Xw (.inr (k, .m)) G
  hcSc : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evScG LC U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .sc)) G
      ∨ Xw (.inr (k, .sc)) G
  hcRel : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    ¬ (¬ evRelG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .rel)) G
      ∨ Xw (.inr (k, .rel)) G
  hcLk : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evLkG LC U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .lk)) G
      ∨ Xw (.inr (k, .lk)) G
  hcIO : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
      segs G →
      ¬ FreshHitQ (guessTgtJ Rm Ks st hinj hst) (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst)
        (WinSt.stepsF Rm Ks L off Wf hWf hW64) (Adv.bind vOC) chs)).2 →
      NoCollL (OC.runLog G (runF (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
        (Adv.bind vOC) chs)).2 →
    evIOG LC U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
    evWin (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64)
      Wd (AsmInst.runP Adv vOC) chs (.inr (k, .io)) G
      ∨ Xw (.inr (k, .io)) G
attribute [instance] J7RestS.decKs J7RestS.decι

section ToG

variable {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
  {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (LC : (HIn → Dig) → LaterCh) (U : K') (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
  (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
  (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k))
  (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ)
  {β : Type} (Adv : OC (QB L) Dig β) (segs : (QB L → Dig) → List Sg.Bytes) (qa : ℕ)
  {α : Type} (vOC : β → OC (QB L) Dig α) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (εS : ℝ≥0∞)

/-- **The rest, with a bridge and IO claims at its first rung, is a `J7DataTQS`** (fields copied by name). -/
def J7RestS.toS
    (D : J7RestS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS)
    (hBr : JcBrHG LC key domain E R B I BT JT blocks segs (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL E R B I BT JT blocks segs ev X b4) :
    J7DataTQS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC εS :=
  { D with fH := fH, hBr := hBr, hcsIO := hcsIO }

end ToG

/-! ## 2. The constructor at S -/

section AtS

open ZK60.ProtocolClassify (ClsStmt clsHdrOf rcCx0)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT b4S b4S_run b4S_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS OutS hBrS hcsIOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcCsAHR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVd (b4SS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.RunShape.Shield (shieldShape)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K]
  {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (U : K) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB Lq → Dig) → ℕ → K)
  (InSat OutSat : (QB Lq → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ) (qa : ℕ)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (εS : ℝ≥0∞)

/-- **THE BUNDLE AT S** from the other lanes' fields (`D`), the value equations of the block instances and the matrix
pin `hX` on accepted runs: `hBr` is `SBHBr.hBrS`, `hcsIO` is `SBHBr.hcsIOS` at the bundle's matrix. -/
noncomputable def vdS3 (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (S k) (Lay k))
    (D : J7RestS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X b4 InSat OutSat π ix P (aSg P) qa
      (vOCS Lq cfg sJ decOut d0 o0) (fHS cfg sJ) εS)
    (hjp : ∀ k, (jb4Base b4 k).jp = jpS cfg sJ k) (hhl : ∀ k, (jb4Base b4 k).hdrLen = hdrLenS cfg sJ k)
    (hrun : ∀ k G, (b4 k).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hlogA : ∀ k G, ((b4 k).A.runLog G).2 = ((P.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2)
    (hjpos : ∀ k, (b4 k).jpos = 9)
    (csAH4 : ℕ → Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (b4 k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (P.bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G) :
    J7DataTQS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X b4 InSat OutSat π ix P (aSg P) qa
      (vOCS Lq cfg sJ decOut d0 o0) εS :=
  J7RestS.toS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D
    (by
      unfold aF
      exact hBrS Lq hL20 cfg hhf sJ decOut d0 o0 P b4 hjp hhl hrun)
    (by
      unfold aF at hX ⊢
      exact SBIO.jcCsIO4_ofAcc (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL _ _ _ _ _ _ blocks (aSg P) ev _ X b4
        (hcsIOS Lq hL20 cfg hhf sJ decOut d0 o0 P b4 U ev xJ hs hL (P.bind (vOCS Lq cfg sJ decOut d0 o0)) hlogA hjpos
          csAH4 hcs hrun) hX)

variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)

/-- **THE BUNDLE AT S'S BLOCK INSTANCES** (`vdS3` at `SBVd.b4SS`; every value equation discharged). Named inputs: `D` (the
other lanes' fields) and `hX` (the matrix pin on accepted runs). -/
noncomputable def vdSS3 (ixU : CtU1 × CwU1 → ℕ)
    (D : J7RestS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X
      (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX) InSat OutSat π ixU P (aSg P) qa
      (vOCS Lq cfg sJ decOut d0 o0) (fHS cfg sJ) εS)
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (P.bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G) :
    J7DataTQS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X
      (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX) InSat OutSat π ixU P (aSg P) qa
      (vOCS Lq cfg sJ decOut d0 o0) εS :=
  vdS3 Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL ev X InSat OutSat π ixU qa xJ εS
    (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX) D (fun _ => rfl) (fun _ => rfl)
    (fun k G => (b4S_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G k).trans (by rw [OC.run_bind]))
    (fun k G => b4S_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G k) (fun _ => rfl)
    (fun _ => jcCsAHR U RD) (fun _ => rfl) hX

end AtS

/-! ## 3. Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBPar.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBPar.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBVdS
