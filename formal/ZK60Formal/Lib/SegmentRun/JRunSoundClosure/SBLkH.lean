/-
Profile J v2 (D109), lane J7b, the block window fields at the SUV seal, ruling (a) on FINDING J7b-sH1: **the field
`hcLk` at the final window prover `ApSE2` with `Lk`'s OWN head start** (`SBShF.sHL`), generic in the window family.

* **`hcLk_SE2H`**: `SBFfS.hcLk_SE` at the final prover `aProj s0 A`, the window prover `ApSE2`, the outputs
  `fOutT o0 k`, S's window objects (rule `WfS .. 7 69 551 (rsLat laterV2)`, offsets `offS`, keys `KsT`, `RedGs.oS`),
  header data `RedHk.ZhS` / `RedHk.eIS` and head start `SBShF.sHL`, with `hoff` (`RedGs.hoffS`), `hWr` (`RedGs.hWrS`),
  `hrun` / `hlog` (`SBMfS.hrunM_SE2` / `hlogM_SE2`) and the output guard `hok` (`SBShF.hokLk_S`) DISCHARGED. Remaining
  inputs: the family `Wd`, its listing `chs` and forest starts, the skeleton `sk` and cap `εmax`, and `hw` (the family's
  `Lk` window at `sHL`; the reduction lane's family twin).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBShF`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFfS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMfS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBShF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLkH

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run famsLogUpW16U1)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr (DRb DHb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz (drawF drawF_hdr1 drawF_mem drawF_van gd_of_drawF rs_some_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFl
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

section Fld

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **THE FIELD `hcLk` AT `ApSE2` WITH `Lk`'S OWN HEAD START** (module header). -/
theorem hcLk_SE2H (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq)
    (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
     (Wd : Wins JWin5 ιw (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS) 
    (chs : OutS → List (ιw × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (sk : Fin blocks → List CSk) (εmax : Fin blocks → ℝ≥0∞) 
    (hw : ∀ k : Fin blocks, IsBWinRB (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) ((RedGs.oS cfg) k) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) ((RedHk.ZhS cfg) k) ((SBShF.sHL cfg sJ) k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posA + 1) ((RedHk.eIS cfg sJ) k) st cfg.domain hL
      (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (SBFr.AlkS U (bS Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) cfg.key cfg.domain hs hL)
          (TU1 (bS Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).Pb (shieldShape (jcLyJ k.1)).nG) (SBFr.mlkS U (bS Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) cfg.key cfg.domain hs hL)]
        ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (fOutT o0 k.1 a))))
      (sk k) (εmax k) Wd (fOutT o0 k.1) (.inr (k, .lk)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks
        (aSg (aProj s0 A)) G →
      evLkG (laterChainR lrV2) U cfg.key cfg.domain hs hL famsLogUpW16U1 k.1
      (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
      ¬ SBHg.hlpSS Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 hs hL k.1
        G →
    evWin (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst) (stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))) Wd (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs (.inr (k, .lk)) G
      ∨ Xw (.inr (k, .lk)) G :=
  SBFfS.hcLk_SE Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 hU hcard hL20 hL64 hhf
    hs hL hd0 h0 hρA hVA (fun _ => false) (fun _ => rfl) (KsT cfg.key cfg.P₀.blockKey) st hinj hst (Or.inl rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Wd
    (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs (RedGs.oS cfg) (RedHk.ZhS cfg) (SBShF.sHL cfg sJ)
    (RedHk.eIS cfg sJ) sk εmax (fun k => fOutT o0 k.1) (RedGs.hoffS cfg) (RedGs.hWrS cfg sJ) hw
    (fun k G => SBMfS.hrunM_SE2 Lq cfg sJ decOut d0 o0 U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2
      e2 nE kO nT dT dA dP s0 A k.1 G)
    (fun k G => SBMfS.hlogM_SE2 Lq cfg sJ decOut d0 o0 U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2
      e2 nE kO nT dT dA dP s0 A k.1 G)
    (fun k G hg hsh hnr => SBShF.hokLk_S Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A hL20 hL64 hd0 h0 k G hg hsh hnr)
    Xw

end Fld

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBShF`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBShF.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBShF.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLkH
