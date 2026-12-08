/-
Profile J v2 (D109), the J7 bundle at S (the ruling on the block towers' later rungs, option (a)): **the bundle at S's
block instances with the salted W2 goodness**.

* **`vdSS3w`**: `SBVdS.vdS3` at `SBLs.b4SSw` (S's block instances whose `W2Good` is block `k`'s salted W2 goodness),
  every value equation discharged as at `SBVdS.vdSS3` (`SBLs.b4SSw_run`, `b4SSw_log`, `rfl`). Named inputs: `D` (the
  other fields, among them `hcLater`, whose block event is now the later rungs' failure and is covered by
  `SBLw.hcLater_jBS` at `b4SSw`) and `hX`. This is the `vd` input of `FinalCSJ3.jDeployedSU_knowledgeSoundF3`.

No premise carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBLs`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVdS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBVw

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

/-- **THE BUNDLE AT S'S BLOCK INSTANCES WITH THE SALTED W2 GOODNESS** (`vdS3` at `SBLs.b4SSw`). -/
noncomputable def vdSS3w (ixU : CtU1 × CwU1 → ℕ)
    (D : J7RestS (laterChainR lrV2) U cfg.key cfg.domain hs hL (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sRS cfg (icsDS hL20 cfg)) P) (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) ev X
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) InSat OutSat π ixU P
      (aSg P) qa (vOCS Lq cfg sJ decOut d0 o0) (fHS cfg sJ) εS)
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
      (aSg P) qa (vOCS Lq cfg sJ decOut d0 o0) εS :=
  vdS3 Lq hL20 cfg hhf sJ decOut d0 o0 P U hs hL ev X InSat OutSat π ixU qa xJ εS
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) D (fun _ => rfl)
    (fun _ => rfl)
    (fun k G => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G)
    (fun k G => b4SSw_log Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G)
    (fun _ => rfl) (fun _ => jcCsAHR U RD) (fun _ => rfl) hX

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBLs.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBLs.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBVw
