/-
Profile J v2 (D109), mismatch M1 (the coordinator's 15:29:50Z ruling): **the twin of `SBVa.vdSS3wS` / `J7WinSS` at the
final instance's pass `vOC := RDSe2.vOCSE2`**.

`SBVdS.vdS3`, `SBVw.vdSS3w`, `SBVa.J7WinSS`, `SBVa.DSS` and `SBVa.vdSS3wS` fix the bundle's window pass to
`SBHBr.vOCS`, so `vd := vdSS3wS` does not type at `vOC := vOCSE2`. Their proofs never read the window pass: `hBr`
(`SBHBr.hBrS`), `hcsIO` (`SBHBr.hcsIOS`) and the matrix pin `hX` read the block provers and the RECORDING pass `vOCS`
(`hlogA` equates the block provers' log with `P.bind vOCS`'s, `SBLs.b4SSw_log`, by definition; it is not a premise
against the window prover's log). So the twins take the pass as a parameter:

* **`vdS3E`**, **`vdSS3wE`**, **`J7WinSE`**, **`DSSE`**, **`vdSS3wSE`**: the five with `vOC` a parameter (same proofs);
* **`vdSS3wSE2`**: `vdSS3wSE` at `vOC := vOCSE2 … nE kO nT dT dA dP` (runs `vOCSE2_run`, logs `vOCSE2_log` are the
  other lanes' fields' business, at `vOCSE2` through `J7WinSE`);
* **`hX_fin`**: the matrix pin `hX` holds at the final instance (`P := aProj s0 A`, `X := XfS … (PreOCS kc)`,
  `xJ := xJB …`: `SBX.hX_XfS`), so the remaining log equality premise is satisfiable.

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBIc`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdE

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

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVdS (J7RestS vdS3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVdS (J7RestS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVa (J7WinS)

section AtS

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

variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **`SBVdS.vdS3` AT ANY WINDOW PASS `vOC`** (same proof: `hBr`, `hcsIO` and `hX` read the block provers and the
recording pass `vOCS`, never the window prover). -/
noncomputable def vdS3E (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (S k) (Lay k))
    {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α)
    (D : J7RestS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X b4 InSat OutSat π ix P (aSg P) qa
      vOC (fHS cfg sJ) εS)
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
      vOC εS :=
  J7RestS.toS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D
    (by
      unfold aF
      exact hBrS Lq hL20 cfg hhf sJ decOut d0 o0 P b4 hjp hhl hrun)
    (by
      unfold aF at hX ⊢
      exact SBIO.jcCsIO4_ofAcc (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL _ _ _ _ _ _ blocks (aSg P) ev _ X b4
        (hcsIOS Lq hL20 cfg hhf sJ decOut d0 o0 P b4 U ev xJ hs hL (P.bind (vOCS Lq cfg sJ decOut d0 o0)) hlogA hjpos
          csAH4 hcs hrun) hX)

/-- **`SBVw.vdSS3w` AT ANY WINDOW PASS `vOC`** (`vdS3E` at `SBLs.b4SSw`). -/
noncomputable def vdSS3wE (ixU : CtU1 × CwU1 → ℕ)
    {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α)
    (D : J7RestS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) InSat OutSat π ixU P
      (aSg P) qa vOC (fHS cfg sJ) εS)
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
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) InSat OutSat π ixU P
      (aSg P) qa vOC εS :=
  vdS3E Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL ev X InSat OutSat π ixU qa xJ εS
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) vOC D (fun _ => rfl)
    (fun _ => rfl)
    (fun k G => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G)
    (fun k G => b4SSw_log Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G)
    (fun _ => rfl) (fun _ => jcCsAHR U RD) (fun _ => rfl) hX

end AtS

section AtSW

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
abbrev J7WinSE {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) : Type 1 :=
  J7WinS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
    (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) jcsEv X
    (b4SSw Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2) InSat OutSat (piB K) jcIxJ P (aSg P) qa
    vOC (fHS cfg sJ) εS (SBRg.loSJ Lq hL20 cfg hhf sJ) (SBRg.hiSJ Lq hL20 cfg hhf sJ)

/-- **THE REST AT S** from the other lanes' fields `W`: this lane's static fields filled (`SBRg`, `SBHg.hlpSS`); the
result is a function of the six window fields (`hcLater`, `hcM`, `hcSc`, `hcRel`, `hcLk`, `hcIO`), which
`SBLw.hcLater_jBS`, `SBFm.hcM_SS`, `SBIc.hcSc_SS`, `SBFl.hcRel_SS`, `SBFl.hcLk_SS`, `SBIf.hcIO_SS` supply from J7's
per-block window data. -/
noncomputable def DSSE {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (W : J7WinSE Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm msX h64
    hL2 e2 vOC) :=
  J7WinS.toRest (W := W) (hrgF := SBRg.hrgSJ Lq hL20 cfg hhf sJ) (famsF := SBRg.famsS) (hFmF := SBRg.hFmS)
    (hWF := SBRg.hWS) (h24F := SBRg.h24S)
    (hlpF := SBHg.hlpSS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 hs hL)

/-- **THE BUNDLE AT S'S FINAL CHOICES** (`SBVw.vdSS3w` at `DSS W …`): from the other lanes' fields `W`, the matrix
pin `hX`, and the six window fields. -/
noncomputable def vdSS3wSE {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (W : J7WinSE Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm
    msX h64 hL2 e2 vOC)
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (P.bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G) :=
  fun hcLaterF hcMF hcScF hcRelF hcLkF hcIOF =>
    vdSS3wE (hhf := hhf) (ixU := jcIxJ) (vOC := vOC)
      (D := DSSE Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm msX h64 hL2 e2 vOC W
        hcLaterF hcMF hcScF hcRelF hcLkF hcIOF) (hX := hX)


variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)

/-- **THE BUNDLE AT S'S FINAL PASS** (`vdSS3wSE` at `vOC := vOCSE2`): from the other lanes' fields at `vOCSE2`, the
matrix pin `hX` and the six window fields at `vOCSE2`. -/
noncomputable abbrev vdSS3wSE2 :=
  vdSS3wSE Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL X InSat OutSat qa xJ εS hR RD Rm msX h64 hL2 e2
    (RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)

end AtSW

section Pin

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS hX_XfS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hhf in
/-- **The matrix pin `hX` of `vdSS3wSE2` holds at the final instance** (`P := aProj s0 A`, `X := XfS … (PreOCS kc)`,
`xJ := xJB U (tgS cfg) …`; `SBX.hX_XfS`). -/
theorem hX_fin (kc : ClsStmt Hdr × ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw.JFrames → Tr →
      JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (U : K) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) :
    ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A G
        = jcXW (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          ((aProj s0 A).bind (vOCS Lq cfg sJ decOut d0 o0)) (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A)) (aSg (aProj s0 A)) G :=
  fun G hacc => hX_XfS Lq hL20 cfg sJ decOut d0 o0 hhf kc U s0 A hs hL G hacc

end Pin

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBIc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBIc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdE
