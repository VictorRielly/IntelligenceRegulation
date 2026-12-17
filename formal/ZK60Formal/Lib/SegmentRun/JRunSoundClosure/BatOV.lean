/-
D108, the S bundle's window system (the J7 instance lane): **O's remaining window fields without `hroot`, `eFst`,
`eLat`, `heFst`, `heLat`, `hTwF`, `hTwL`**, and the plug of those into the final theorem.

* **`J7OthV …`**: `BatOth.J7OthR`'s fields `he hdis hround hstab hℓ bR hRw hRbud hcovL`;
* **`J7OthV.toR`**: `J7OthR` from a `J7OthV`, `hroot`, `hTwL` at `eLat := WinSEf.eLatS Wd` and `hTwF` at
  `eFst := WinSEf.eFstS Wd` (the suprema over the blocks' windows); `heFst`, `heLat` are `WinSEf.heFst_S` / `heLat_S`
  (no premise);
* **`ksJ7V`** / **`ksSUVJ7V`**: `BatKs.ksJ7` with `OR := J7OthV.toR .. (OV ..) (BatRtS.hroot_S ..) (BatTwF.hTwL_S ..)
  (BatTwF.hTwF_S ..)`: O's `hroot`, `eFst`, `eLat`, `heFst`, `heLat`, `hTwF` and `hTwL` are discharged at the final
  family for every adversary. New binders: `OV` (the nine fields left) in place of `OR`, and two facts of the census
  lane's `.later` skeletons `skL` (`hskL`: one skeleton for every block; `hpotL`: its potential within
  `budB .later · uJ`), which that lane supplies with `csL`, `skL`.

No premise carries a conclusion. No probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatTwF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatKs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOV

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
/-- **`BatOth.J7OthR`'s fields other than `hroot`, `eFst`, `eLat`, `heFst`, `heLat`, `hTwF`** (module header). -/
structure J7OthV {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
  bR : JWin5 → ℝ≥0∞
  hRw : ∀ G w, Wd.root w = cR →
    cW (ForestJ.forestJ Rm Ks L st hinj hst) (WinSt.stepsF Rm Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w
  hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budNC w : ℝ≥0∞) * uJ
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
/-- **`J7OthR` FROM `J7OthV`, `hroot` and `hTwF`** (module header). -/
noncomputable def J7OthV.toR {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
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
    (OV : J7OthV LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH ℓ hR_hd hT_hd hA_hd hP_hd cR cT iP iA f lbl)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom (WinSEf.eLatS Wd) G []
    ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
    ((ForestJ.forestJ Rm Ks L st hinj hst).toEnc cT).vSumFrom (WinSEf.eFstS Wd) G []
      ((hT_hd G k).flatMap (WinSt.stepsF Rm Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ) :
    BatOth.J7OthR LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC Rm Ks off Wf hWf hW64 ι st hinj hst Wd lo hi chs Xw fH ℓ hR_hd hT_hd hA_hd hP_hd cR cT iP iA f lbl where
  hroot := hroot
  he := OV.he
  hdis := OV.hdis
  hround := OV.hround
  hstab := OV.hstab
  hℓ := OV.hℓ
  eFst := WinSEf.eFstS Wd
  eLat := WinSEf.eLatS Wd
  heFst := WinSEf.heFst_S Wd
  heLat := WinSEf.heLat_S Wd
  bR := OV.bR
  hRw := OV.hRw
  hRbud := OV.hRbud
  hTwF := hTwF
  hTwL := hTwL
  hcovL := OV.hcovL

/-! ## The final theorem with `hroot` and `hTwF` discharged -/

section Final

open ZK60.Exec ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (budB uJ)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM, `hroot` AND `hTwF` DISCHARGED** (module header). -/
noncomputable def ksJ7V :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (csL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa),
      Fin blocks → List (QB Lq × Dig) → List (CSub Dig))
    (skL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), Fin blocks → List CSk)
    (hskL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (k : Fin blocks),
      skL qa A h1 hqa hA0 k = skL qa A h1 hqa hA0 ⟨0, by decide⟩)
    (hpotL : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa),
      ((skL qa A h1 hqa hA0 ⟨0, by decide⟩).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (budB .later : ℝ≥0∞) * uJ)
    (OV : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (co : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  BatKs.ksJ7 Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio csL skL
    (fun qa A h1 hqa hA0 => J7OthV.toR JRootT.run JRootT.tower 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") (OV qa A h1 hqa hA0)
      (BatRtS.hroot_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (csL qa A h1 hqa hA0)
        (skL qa A h1 hqa hA0) _)
      (fun G _ _ => BatTwF.hTwL_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
        (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) (hskL qa A h1 hqa hA0) (hpotL qa A h1 hqa hA0) _ G _)
      (fun G _ _ => BatTwF.hTwF_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
        (csL qa A h1 hqa hA0) (skL qa A h1 hqa hA0) _ G _))
    hB hBi hBT co hcLaterF hcMF hcScF hcRelF hcLkF

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM, `hroot` AND `hTwF` DISCHARGED** (the statement of `ksJ7V`). -/
theorem ksSUVJ7V : type_of% @ksJ7V := @ksJ7V

/-! ## Non-vacuity -/

/-- `BatTwF`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTwF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTwF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOV
