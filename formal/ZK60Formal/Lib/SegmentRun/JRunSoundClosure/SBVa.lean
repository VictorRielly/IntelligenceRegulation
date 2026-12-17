/-
Profile J v2 (D109), the J7 bundle at S, work item 2: **`vdSS3w`'s rest assembled from this lane's fields**.

* **`J7WinS`**: `SBVdS.J7RestS` without this lane's fourteen fields (`lo`, `hi`, `hrg`, `fams`, `hFm`, `hW`, `h24`,
  `hlp`, `hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk`, `hcIO`), the ranges `lo`, `hi` parameters (`hcovL` reads them).
  Its fields are the other lanes' (owners: the window system `Rm` … `hcovL`, `eFst` … `hTwL`, `hcFirst`: J7; `lkIn`,
  `lkOut`, `Xw`, `hSide`, `hcInLk`, `hcInSd`: J7c; `hR_hd` … `hrep`, `hcOutLk`, `hcOutSd`: J8 / J7; `hU`, `bV`, `hv`,
  `nV`, `hnV`, `hA`, `hV`: reduction);
* **`J7WinS.toRest`**: with this lane's fields it is a `J7RestS` (fields copied by name);
* **`DSS`**: at S's final choices (`ev := jcsEv`, endpoint matrices `SBIc.XE4Sk`, `π := piB K`, `ix := jcIxJ`, the
  pass `vOCS`, the first rung `fHS`): `toRest` with the static fields filled (`lo := SBRg.loSJ`, `hi := SBRg.hiSJ`,
  `hrg := SBRg.hrgSJ`, `fams := SBRg.famsS`, `hFm`, `hW`, `h24` (`SBRg`), `hlp := SBHg.hlpSS`); the six window fields
  are supplied by `SBLw.hcLater_jBS`, `SBFm.hcM_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS`, `SBFl.hcLk_SS`, `SBIf.hcIO_SS`
  (each from J7's per-block window data); **`vdSS3wS`**: `SBVw.vdSS3w` at `DSS`.
* **`ownSatS`**: this lane's own premises are satisfiable at S's choices.

No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBIc`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBVa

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVdS (J7RestS)

open Classical in
/-- **`SBVdS.J7RestS` without this lane's fourteen fields** (the other lanes' fields; `lo`, `hi` parameters). -/
structure J7WinS {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
    {α : Type} (vOC : β → OC (QB L) Dig α) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (εS : ℝ≥0∞) (lo hi : ℕ → ℕ) : Type 1 where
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
attribute [instance] J7WinS.decKs J7WinS.decι

section ToR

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
  (lo hi : ℕ → ℕ)

open Classical in
/-- **The other lanes' fields with this lane's fourteen are a `J7RestS`** (fields copied by name). -/
noncomputable def J7WinS.toRest
    (W : J7WinS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS lo hi)
    (hrgF : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂)
    (famsF : List (ℕ × ℕ))
    (hFmF : ZK60.Circuit.FamsOK famsF)
    (hWF : ∀ k, ZK60.Layout.W16Widths (S k) famsF)
    (h24F : ∀ k, (S k).h24 = true)
    (hlpF : ℕ → (QB L → Dig) → Prop)
    (hcLaterF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      evLaterG LC key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .later)) G
        ∨ W.Xw (.inr (k, .later)) G)
    (hcMF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      evMG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .m)) G
        ∨ W.Xw (.inr (k, .m)) G)
    (hcScF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      evScG LC U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .sc)) G
        ∨ W.Xw (.inr (k, .sc)) G)
    (hcRelF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      ¬ (¬ evRelG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlpF k.1 G) →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .rel)) G
        ∨ W.Xw (.inr (k, .rel)) G)
    (hcLkF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      evLkG LC U key domain hs hL famsF k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlpF k.1 G →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .lk)) G
        ∨ W.Xw (.inr (k, .lk)) G)
    (hcIOF : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
        segs G →
        ¬ FreshHitQ (guessTgtJ W.Rm W.Ks W.st W.hinj W.hst) (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst)
          (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64) (Adv.bind vOC) W.chs)).2 →
        NoCollL (OC.runLog G (runF (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
          (Adv.bind vOC) W.chs)).2 →
      evIOG LC U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ W.Rm W.Ks L W.st W.hinj W.hst) (WinSt.stepsF W.Rm W.Ks L W.off W.Wf W.hWf W.hW64)
        W.Wd (AsmInst.runP Adv vOC) W.chs (.inr (k, .io)) G
        ∨ W.Xw (.inr (k, .io)) G) :
    J7RestS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC fH εS :=
  { W with
    lo := lo
    hi := hi
    hrg := hrgF
    fams := famsF
    hFm := hFmF
    hW := hWF
    h24 := h24F
    hlp := hlpF
    hcLater := hcLaterF
    hcM := hcMF
    hcSc := hcScF
    hcRel := hcRelF
    hcLk := hcLkF
    hcIO := hcIOF }

end ToR

/-! ## 2. At S's final choices -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Exec.Block.Join.W16 (piB)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K]
  (U : K) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (X : (QB Lq → Dig) → ℕ → K) (InSat OutSat : (QB Lq → Dig) → Prop) (qa : ℕ)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (εS : ℝ≥0∞)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **The other lanes' fields at S's final choices.** -/
abbrev J7WinSS : Type 1 :=
  J7WinS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) jcsEv X
    (b4SSw Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2) InSat OutSat (piB K) jcIxJ P (aSg P) qa
    (vOCS Lq cfg sJ decOut d0 o0) (fHS cfg sJ) εS (SBRg.loSJ Lq hL20 cfg hhf sJ) (SBRg.hiSJ Lq hL20 cfg hhf sJ)

/-- **THE REST AT S** from the other lanes' fields `W`: this lane's static fields filled (`SBRg`, `SBHg.hlpSS`); the
result is a function of the six window fields (`hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk`, `hcIO`), which
`SBLw.hcLater_jBS`, `SBFm.hcM_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS`, `SBFl.hcLk_SS`, `SBIf.hcIO_SS` supply from J7's
per-block window data. -/
noncomputable def DSS (W : J7WinSS Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm msX h64
    hL2 e2) :=
  J7WinS.toRest (W := W) (hrgF := SBRg.hrgSJ Lq hL20 cfg hhf sJ) (famsF := SBRg.famsS) (hFmF := SBRg.hFmS)
    (hWF := SBRg.hWS) (h24F := SBRg.h24S)
    (hlpF := SBHg.hlpSS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 hs hL)

/-- **THE BUNDLE AT S'S FINAL CHOICES** (`SBVw.vdSS3w` at `DSS W …`): from the other lanes' fields `W`, the matrix
pin `hX`, and the six window fields. -/
noncomputable def vdSS3wS (W : J7WinSS Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm
    msX h64 hL2 e2)
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (P.bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G) :=
  fun hcLaterF hcMF hcScF hcRelF hcLkF hcIOF =>
    SBVw.vdSS3w (hhf := hhf) (ixU := jcIxJ)
      (D := DSS Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm msX h64 hL2 e2 W
        hcLaterF hcMF hcScF hcRelF hcLkF hcIOF) (hX := hX)

end AtS

/-! ## 3. This lane's own premises are satisfiable at S -/

section Sat

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)

/-- **This lane's own premises of `hcSc_SS`, `hcIO_SS`, `hcRel_SS`, `hcLk_SS`, `hcM_SS` hold at S's choices**: the
deployed configuration's IO rows meet `hio`; the role data `BatRS.jcRJS` (`kr = 7`) meets `hρA`, `hVA`; the mask rows
`SBPo3.RmS` with `M`'s table `SBFm.msXS` meet `hlin` (width `512`); `SBHs2.d0F` meets `hd0`; `SBDc.fxO` meets `h0`;
the label rule refusing every label (J7's `Rm := fun _ => false`) meets `hRw`. -/
theorem ownSatS {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (rows e Q : ℕ) (R : ClassifyRunPublicP shieldS0) (sc : BlockSrc) :
    (32 ≤ (jDeployedConfigS R).P₀.ioIn ∧ 32 ≤ (jDeployedConfigS R).P₀.ioOut)
      ∧ ((∀ i s, (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).isA
          ((BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).ρA i s).1 = true)
        ∧ (∀ cu rt, (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).VA cu rt
          = (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).VA (cu.1, [], []) (rt.1, none, none))
        ∧ (∀ k cu rt, MLin U (SBFm.msXS U tag (2 ^ 20) (by norm_num) k cu rt)
            (SBPo3.RmS U tag (2 ^ 20) (by norm_num) k cu rt) 512)
        ∧ SBDc.fxO.1.1 = [])
      ∧ ((SBHs2.d0F sc).2.1.length = 111 ∧ (SBHs2.d0F sc).2.2.length = 45)
      ∧ (∀ l : List UInt8, (fun _ : List UInt8 => false) l = false) :=
  ⟨SBIc.ioSatS R, SBPo3.ownSatPo U tag tags dA dH nH pos rows e Q, SBHs2.d0F_hd0 sc, fun _ => rfl⟩

end Sat

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBIc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBIc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBVa
