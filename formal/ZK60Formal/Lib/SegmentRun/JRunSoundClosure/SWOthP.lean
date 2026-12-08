/-
Profile J v2 (D109), the S bundle's replay listings at the final pass (the coordinator's session-20 item 2), part 1:
**the other lanes' fields with the replay listings as parameters**.

* **`J7OthP … ℓ hR_hd hT_hd hA_hd hP_hd`**: `SWDryW.J7OthW`'s fields without the replay listings `ℓ`, `hR_hd`, `hT_hd`,
  `hA_hd`, `hP_hd` (parameters here, so `hℓ`, `hRw`, `hTwF`, `hTwL` are stated at them) and without the four
  listing facts `hpfx`, `hℓr`, `hposN`, `hrep`;
* **`J7OthP.toW`**: `J7OthW` from a `J7OthP` and the four listing facts (each field put back by name; the elaborator
  checks that the field lists match).

`SWRepS` instantiates the listings at S's final pass (`RDSe2.hRSE2`, `RDSe2.hTSE2`, the anchor and plan listings
empty, `ℓ := RDLn.NRS`) and discharges `hℓr`, `hrep` and `hpfx` there.

No theorem here; no premise; no probability bound. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BundleSG`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDryW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOthP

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
/-- **The other lanes' fields of the window-pass bundle, with the replay listings as parameters**: `SWDryW.J7OthW`
without `ℓ`, `hR_hd`, `hT_hd`, `hA_hd`, `hP_hd` (parameters here) and `hpfx`, `hℓr`, `hposN`, `hrep` (the
arguments of `toW`). -/
structure J7OthP {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF Rm Ks L)) : Type where
  hU : U ^ 2 = algebraMap GF K' 7
  bV : ℕ
  hv : ∀ b, (vOC b).Bounded bV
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
  hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd
  hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ
  nV : ℕ
  hnV : ∀ o, RunFS.fLen (WinSt.stepsF Rm Ks L off Wf hWf hW64) (chs o) ≤ nV
  hA : Adv.Bounded qa
  hV : bV + nV + 1 ≤ 2 ^ 63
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

open Classical in
/-- **`J7OthW` FROM `J7OthP`** and the four replay-listing facts. -/
def J7OthP.toW {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
    (O : J7OthP LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH ℓ hR_hd hT_hd hA_hd hP_hd)
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind vOC).run G) →
    ∃ r ∈ repJ O.cR O.cT O.cA O.cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items <+:
        r.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ O.cR O.cT O.cA O.cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) G
    (repJ O.cR O.cT O.cA O.cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
    ((vOC (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ O.cR O.cT O.cA O.cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
    ∀ z ∈ OC.queries G (((ForestJ.forestJ Rm Ks L st hinj hst).toEnc q.1).chainOC
      (q.2.flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((vOC (Adv.run G)).runLog G).2).map Prod.fst)
    : SWDryW.J7OthW LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH where
  hU := O.hU
  bV := O.bV
  hv := O.hv
  cR := O.cR
  cT := O.cT
  cA := O.cA
  cP := O.cP
  hRT := O.hRT
  hAR := O.hAR
  hAT := O.hAT
  hPR := O.hPR
  hPT := O.hPT
  hroot := O.hroot
  he := O.he
  hdis := O.hdis
  iP := O.iP
  iA := O.iA
  f := O.f
  lbl := O.lbl
  hround := O.hround
  hstab := O.hstab
  hwin := O.hwin
  hℓ := O.hℓ
  nV := O.nV
  hnV := O.hnV
  hA := O.hA
  hV := O.hV
  eFst := O.eFst
  eLat := O.eLat
  heFst := O.heFst
  heLat := O.heLat
  bR := O.bR
  hRw := O.hRw
  hRbud := O.hRbud
  hTwF := O.hTwF
  hTwL := O.hTwL
  hcovL := O.hcovL
  hcFirst := O.hcFirst
  ℓ := ℓ
  hR_hd := hR_hd
  hT_hd := hT_hd
  hA_hd := hA_hd
  hP_hd := hP_hd
  hpfx := hpfx
  hℓr := hℓr
  hposN := hposN
  hrep := hrep

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOthP
