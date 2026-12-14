/-
D108, the S bundle's window system (the J7 instance lane): **the window bundle `O` split at what this lane supplies**.

* **`J7OthR …`**: `RedOq.J7OthQ`'s fields without the root names `cR cT cA cP` and their separations, the rung data
  `iP iA f lbl`, `hwin` and `hcFirst`, at named roots `cR`, `cT` and rung data (they become structure parameters);
* **`J7OthR.toQ`**: `J7OthQ` from a `J7OthR`, the anchor and plan roots `cA`, `cP`, the five separations, `hwin` and
  `hcFirst` (at S: `cR = .run`, `cT = .tower`, `cA = .anchor`, `cP = .plan`, separations by `decide`,
  `hwin := CBFor2.chsW_hwin`, `hcFirst := BatHcO.hcFirst_O`).

The remaining fields (`hroot`, `he`, `hdis`, `hround`, `hstab`, `hℓ`, `eFst`, `eLat`, `heFst`, `heLat`, `bR`, `hRw`,
`hRbud`, `hTwF`, `hTwL`, `hcovL`) are this structure's: the punch list still open for `O`. No premise carries a
conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BundleSG`'s (as `RedOq`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedOq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOth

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunSG (jrunClosedGQS)

open Classical in
/-- **`RedOq.J7OthQ`'s window fields other than the roots' names and separations, the rung data `iP iA f lbl`, `hwin`
and `hcFirst`** (those are supplied by `toQ`), at named roots `cR`, `cT` and rung data. -/
structure J7OthR {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
    {α : Type} (vOC : β → OC (QB L) Dig α) 
    (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (ι : Type) [DecidableEq ι]
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks L) (QB L) Dig α) (lo hi : ℕ → ℕ)
    (chs : α → List (ι × List (ForestJ.ItF Rm Ks L))) (Xw : JWin5 → (QB L → Dig) → Prop)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) 
    (ℓ : ℕ) (hR_hd : (QB L → Dig) → List (ForestJ.ItF Rm Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)) (cR cT : ι) (iP iA f : ℕ) (lbl : List UInt8) : Type where
  hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w
  he : ∀ w τ it, Wd.e w τ it ≤ εJ w
  hdis : ∀ (τ : List (ForestJ.ItF Rm Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
    sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b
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
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ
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

open Classical in
/-- **`J7OthQ` FROM `J7OthR`**, the roots `cA`, `cP`, their separations, `hwin` and `hcFirst`. -/
def J7OthR.toQ {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
    {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
    [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
    {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
    {LC : (HIn → Dig) → LaterCh} {U : K'} {key : Option Dig} {domain : List UInt8}
    {hs : decodeLink (startMsg domain) = none} {hL : (startMsg domain).length ≤ L}
    {E : (QB L → Dig) → Entry Sg} {R : (QB L → Dig) → RunSteps Sg} {B : (QB L → Dig) → BlockSteps Sg}
    {I : (QB L → Dig) → StageSteps Sg}
    {BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof}
    {ev : (ℕ → K') → ℕ → ℕ → List K' → K'} {X : (QB L → Dig) → ℕ → K'}
    {b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)}
    {InSat OutSat : (QB L → Dig) → Prop} {π : K' → GF} {ix : Ct × Cw → ℕ}
    {β : Type} {Adv : OC (QB L) Dig β} {segs : (QB L → Dig) → List Sg.Bytes} {qa : ℕ}
    {α : Type} {vOC : β → OC (QB L) Dig α} 
    {Rm : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {off : Option Dig → UInt64}
    {Wf : UInt64 → ℕ} {hWf : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {ι : Type} [DecidableEq ι]
    {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {Wd : RunFS.Wins JWin5 ι (ForestJ.ItF Rm Ks L) (QB L) Dig α} {lo hi : ℕ → ℕ}
    {chs : α → List (ι × List (ForestJ.ItF Rm Ks L))} {Xw : JWin5 → (QB L → Dig) → Prop}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} 
    {ℓ : ℕ} {hR_hd : (QB L → Dig) → List (ForestJ.ItF Rm Ks L)}
    {hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)}
    (cR cT : ι) (iP iA f : ℕ) (lbl : List UInt8)
    (OR : J7OthR LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH ℓ hR_hd hT_hd hA_hd hP_hd cR cT iP iA f lbl)
    (cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc E R B I BT JT blocks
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
      ∨ Xw (.inr (k, .first)) G) :
    RedOq.J7OthQ LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH ℓ hR_hd hT_hd hA_hd hP_hd where
  cR := cR
  cT := cT
  cA := cA
  cP := cP
  hRT := hRT
  hAR := hAR
  hAT := hAT
  hPR := hPR
  hPT := hPT
  hroot := OR.hroot
  he := OR.he
  hdis := OR.hdis
  iP := iP
  iA := iA
  f := f
  lbl := lbl
  hround := OR.hround
  hstab := OR.hstab
  hwin := hwin
  hℓ := OR.hℓ
  eFst := OR.eFst
  eLat := OR.eLat
  heFst := OR.heFst
  heLat := OR.heLat
  bR := OR.bR
  hRw := OR.hRw
  hRbud := OR.hRbud
  hTwF := OR.hTwF
  hTwL := OR.hTwL
  hcovL := OR.hcovL
  hcFirst := hcFirst

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOth
