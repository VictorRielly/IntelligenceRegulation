/-
Profile J v2 (D109), lane J7b, the block window fields at the SUV seal, ruling (a) on FINDING J7b-sH1: **the field
`hcM` at the final window prover with `M`'s OWN head start** (`SBShF.sHM`), generic in the window family.

* **`hcM_SE2H`**: `SBMfS.hcM_SE2F` at S's window objects (rule `WfS .. 7 69 551 (rsLat laterV2)`, offsets `offS`, keys
  `KsT`, `RedGs.oS`), header data `RedHk.ZhS` / `RedHk.eIS` and head start `SBShF.sHM`, with `hoff` (`RedGs.hoffS`),
  `hWr` (`RedGs.hWrS`) and the output guard `hok` (`SBShF.hokM_S`) DISCHARGED. Remaining inputs: the family `Wd`, its
  listing `chs` and forest starts, `hw` (the family's `M` window at `sHM`; the reduction lane's family twin), and the side
  slot `hXw` (ruling (a) on FINDING J7b-m1, owner the reduction lane).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBShF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMfS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBShF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMhK

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (colsG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evMG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs (EvXJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS prS_hPm hsqS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc (hdecS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (apSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (hAl_SE2)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMfS (hcM_SE2F)

section Fld

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **THE FIELD `hcM` AT THE FINAL WINDOW PROVER WITH `M`'S OWN HEAD START** (module header). -/
theorem hcM_SE2H (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hmsX : ∀ k cu rt ts, msX k cu rt ts = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
     (Wd : Wins JWin5 ιw (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ιw × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (hw : ∀ k : Fin blocks, IsBWinRB (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) ((RedGs.oS cfg) k) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))
      ((RedHk.ZhS cfg) k) ((SBShF.sHM cfg sJ) k) (hdrLenS cfg sJ k.1 + 8) ((RedHk.eIS cfg sJ) k) st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (fOutT o0 k.1 a))))
      (mSkG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) (jpS cfg sJ k.1).P.nFunctionals 23) Wd (fOutT o0 k.1) (.inr (k, .m)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (hXw : ∀ (k : Fin blocks) G, EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A G
        → Xw (.inr (k, .m)) G) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL
          (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
          (fHS cfg sJ) G) G →
      evWin (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst) (stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))) Wd
        (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G :=
  hcM_SE2F Lq cfg sJ decOut d0 o0 U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 nE kO nT dT dA dP s0 A hU hbij
    hL20 hL64 hr hhf hs hL hd0 h0 hmsX (fun _ => false) (fun _ => rfl) (KsT cfg.key cfg.P₀.blockKey) st hinj hst
    (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Wd chs (RedGs.oS cfg) (RedHk.ZhS cfg)
    (SBShF.sHM cfg sJ) (RedHk.eIS cfg sJ) (RedGs.hoffS cfg) (RedGs.hWrS cfg sJ) hw
    (fun k G hg hsh hnr => SBShF.hokM_S Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k G hg hsh hnr)
    Xw hXw

end Fld

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBShF`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBShF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBShF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMhK
