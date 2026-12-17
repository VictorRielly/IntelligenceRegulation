/-
Profile J v2 (D109), the reduction lane, the ruling on FINDING J7b-m1 (option (a)), at S: **the `M` side slot at the
final instance, the side field with it, the window bundle at the new side family, and the dry-run chain at the new
allowance** (`sQ4 = sQ3 + 1`, `sF4 = sF3 + 1`).

* **`hrS`**: `32 + 8·(2·23 + 4) ≤ Lq` (M's opening geometry, from `2^20 ≤ Lq`);
* **`xMS b4 k`**: `SBMs.EvXJS` at S's stage tag, `S = 23`, the key and domain, at block `k`'s prover `(b4 k).A`
  (exactly the side event the J7b lane's `SBMhK.hcM_SE2H` takes as `hXw`'s antecedent);
* **`xMS_le`**: at the final instance's block provers (`b4SSw .. (aProj s0 A) ..`, at most `qa + qPreS` queries,
  `RedXm.b4Prv_bounded`, `DecOutS.vOCS_decOutS_bounded`), `Pr[xMS k] ≤ SBMs.extract_fail_jmS`'s term at
  `q = qa + qPreS`;
* **`hSide_MF`**: `Σ_{w ≠ census} Pr[XwM XwFin (xMS ..) w] ≤ sideN·2^-128 + (sQ4·qa + sF4)·2^-128`
  (`SWSdP.hSide_SE2B` plus `RedXm.extTerm_le`: the 26 extraction terms are within `(qa + 1)·2^-128`);
* **`toWinM`**: `SWDry2.toWinF` with side family `XwM XwFin (xMS ..)` and allowance `(sQ4·qa + sF4)·2^-128`
  (`RedXm.J7WinS.withM`);
* **`dry2m_badSUV`** / **`dry3m_badSUV`** / **`dry5m_badSUV`**: `RedCh.dry2h_badSUV` / `dry3h_badSUV` /
  `dry5h_badSUV` at `toWinM`, the IO field's side family `XwM XwFin (xMS ..)`, and the bound
  `FinSUV.badSUV_leS` at `sQ4`, `sF4`. Every binder is unchanged; the window fields' side events are now `XwM`'s, so the
  `M` field's side event `EvXJS` has its slot (`RedXm.XwM_m`).
Definitions whose types are the theorems; their binder lists are the punch list.

No premise carries a conclusion. The added side mass is a gated bound (`SBMs.extract_fail_jmS`); the bound moves by one
per-query unit and one fixed unit (`RedXm.d111m_bound`), still within `εJ_d111`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedXm`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedCh
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedXm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedCm


open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg IncV)
open ZK60.B6b.TowerExec (BlockSrc Role Shp)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS tlWS twS offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (XinSdG lkInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnO (lkOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW (XoutSdFVG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWFitO (opsGS)
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw (XwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS (xFS xLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS h64cS hLwS hSide_SE2B)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPin (GfS hLaS hLhS absOfS AfS rAS rHS VfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnI (wInSdG wInLkG isInSd_G isInLk_G hcInLk_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSGnO (wOutSdG wOutLkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (hAl_SE2 hAr_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg FarFactsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat (OutSatVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG (J7DataTQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDryO (J7OthS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (evWin_bndW)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry (XwFin hkeyF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDryW (J7OthW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdE (J7WinSE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdF (vdFin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoE (hcIO_SE2F)
open ZK60.Exec.Block (Cuts3 RootsO)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOthP (J7OthP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (hRSE2 hTSE2 hrep_SE2 hlr_SE2 hpfx_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (towerDom anchorDom planDom towerDom_len anchorDom_len planDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS vOCSE)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepA (AqAP ancP_ran plnP_ran ancP_len plnP_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (ancP plnP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTrpP (FnP RanP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (x1A t0A)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins rmPins_false)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepS (othS)
open ZK60.J.Blk (jCfgV2)
open ZK60.Exec.Block (Core)
open ZK60.B6b.TowerExec (BlockCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepB (blkSP ancS plnS ancF plnF FnS ancF_len plnF_len logS_lift)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry2 (toWinF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S)

open ZK60.B6b.TowerExec (FirstRungP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedXm (XwM xMw J7WinS.withM b4Prv_bounded extTerm_le sQ4 sF4 allowM
  hSide_XwM)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs (EvXJS extract_fail_jmS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (qPreS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (b4FS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS)

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
variable (kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS (cInS cfg) (gOS cfg) kr m2 wB lat k)
  (hW64 : ∀ k, WfS (cInS cfg) (gOS cfg) kr m2 wB lat k ≤ 2 ^ 64) (nI : ℕ)
variable (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))

/-- The final run prover `ApSE2` (decoder `decOutS`, opening key `cfg.P₀.blockKey`). -/
local notation "ApF" => ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A

/-- The final pass `vOCSE2`. -/
local notation "vOCF" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP

/-- The bundle's matrix `XfS … (PreOCS kc)`. -/
local notation "XF" => XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A

/-- `hhf` from the header pin. -/
local notation "hhfF" => hhf_of_pinS cfg.hw hp hL20

/-- The IN-C reader (guarded at `MS`). -/
local notation "opsIF" => gOps (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 cfg.key (Or.inl rfl)
  (MS cfg) (opsIS (MS cfg) (cInS cfg))

/-- The guarded OUT-C reader (at `NOS`). -/
local notation "opsOF" => opsGS Lq R cfg (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
  (cInS cfg) (gOS cfg) (twS kr m2 wB lat) hW hW64 (Or.inl rfl) (NOS cfg sJ0)


variable (hR : ShieldU1Run R) {krD : ℕ} {μ ιD : Type} [Fintype μ] [DecidableEq μ] [Fintype ιD]
  (RD : JcRD Lq krD μ ιD) (RmB : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (qa : ℕ)

/-- The final run's joint reader. -/
local notation "xJF" => xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)

/-- The block computations at the final instance. -/
local notation "b4F" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U jcsEv xJF hR RD
  (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ0 xJF) RmB cfg.P₀.ioIn cfg.P₀.ioOut msX h64
  hL2 e2

local notation "InF" => InSatA Lq hL20 R cfg hs hL (ZK60.Exec.Block.Join.W16.piB K) s0 A XF
local notation "OutF" => OutSatVS Lq R (ZK60.Exec.Block.Join.W16.piB K) s0 A XF
local notation "εF" => (((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ)
local notation "loF" => SBRg.loSJ Lq hL20 cfg hhfF sJ0
local notation "hiF" => SBRg.hiSJ Lq hL20 cfg hhfF sJ0
local notation "WinF" => J7WinSE (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhfF) (sJ := sJ0)
  (decOut := decOutS Lq cfg) (d0 := d0) (o0 := o0) (P := aProj s0 A) (U := U) (hs := hs) (hL := hL) (X := XF)
  (InSat := InF) (OutSat := OutF) (qa := qa) (xJ := xJF) (εS := εF) (hR := hR) (RD := RD) (Rm := RmB) (msX := msX)
  (h64 := h64) (hL2 := hL2) (e2 := e2) vOCF

include hL20 in
/-- **`M`'s opening geometry fits**: `32 + 8·(2·23 + 4) ≤ Lq`. -/
theorem hrS : 32 + 8 * (2 * 23 + 4) ≤ Lq := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

/-- **THE `M` SIDE SLOT AT THE FINAL INSTANCE** (module header): block `k`'s salted extraction failure at `M`'s root,
at block `k`'s prover. -/
def xMS (b4 : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k)) :
    Fin blocks → (QB Lq → Dig) → Prop :=
  fun k G => EvXJS cfg.P₀.stageTag Lq 23 h64 (hrS Lq hL20) cfg.key cfg.domain hs hL (b4 k.1).A G

/-- **THE `M` SLOT IS RARE AT THE FINAL INSTANCE** (module header): `SBMs.extract_fail_jmS` at block `k`'s prover,
which asks at most `qa + qPreS` queries. -/
theorem xMS_le (hA0 : A.Bounded qa) (k : Fin blocks) :
    prH (xMS Lq hL20 R cfg hs hL h64 (b4F) k)
      ≤ collBound (qa + qPreS + 256 * (12 + 2)) Dig
        + ((2 * (qa + qPreS + 256 * (12 + 2)) * (qa + qPreS + 256 * (12 + 2))
          + (1 + 1) * (qa + qPreS + 256 * (12 + 2)) : ℕ) : ℝ≥0∞) / Fintype.card Dig :=
  extract_fail_jmS cfg.P₀.stageTag Lq 23 h64 (hrS Lq hL20) cfg.key cfg.domain hs hL (qa + qPreS) _
    (b4Prv_bounded (b4FS hR U (jpS cfg sJ0) (jpS_hlc cfg sJ0) (hdrLenS cfg sJ0) (fun _ => 9) o0 RD
      (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ0 xJF) RmB cfg.P₀.ioIn cfg.P₀.ioOut
      jcsEv xJF msX) (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0) (fOutT o0) (aProj s0 A) qa qPreS (aProj_bounded s0 hA0)
      (fun b => (DecOutS.vOCS_decOutS_bounded Lq cfg sJ0 d0 o0 b).1) k.1)

include hp hU hbij hK hL64 in
/-- **THE SIDE FIELD WITH THE `M` SLOT AT THE FINAL INSTANCE** (module header). -/
theorem hSide_MF (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwM
        (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI)
        (xMS Lq hL20 R cfg hs hL h64 (b4F)) w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ4 * qa + sF4 : ℕ) : ℝ≥0∞) * uJ := by
  refine hSide_XwM _ _ ((sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ) _ _
    (hSide_SE2B (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL) (hL64 := hL64) (U := U)
      (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := d0) (o0 := o0) (nE := nE) (nT := nT) (dT := dT)
      (dA := dA) (dP := dP) (s0 := s0) (A := A) (kr := kr) (m2 := m2) (wB := wB) (lat := lat) (hW := hW)
      (hW64 := hW64) (nI := nI) (h64 := h64) (P0 := aProj s0 A) hp hd0 qa hqa hA0 (aProj_bounded s0 hA0))
    (xMS_le Lq hL20 R cfg hs hL h64 U sJ0 d0 o0 s0 A hR RD RmB msX hL2 e2 qa hA0) ?_
  rw [add_assoc, ← allowM]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  exact extTerm_le _ qa (by omega) (by unfold qPreS; omega) hqa

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE WINDOW BUNDLE AT THE SIDE FAMILY WITH THE `M` SLOT** (module header): `SWDry2.toWinF` with
`RedXm.J7WinS.withM` at `xMS`, allowance `(sQ4·qa + sF4)·2^-128`. -/
noncomputable def toWinM :=
  fun (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) hPV hVV hEF hPv
    hnI gS gB chs hgI hgL hgO hgK O =>
  J7WinS.withM
    (W := toWinF Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI kc
      hR RD RmB msX hL2 e2 qa hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB chs hgI hgL hgO hgK O)
    (xM := xMS Lq hL20 R cfg hs hL h64 (b4F))
    (hSide' := hSide_MF Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64
      nI hR RD RmB msX hL2 e2 qa hqa hA0 hd0)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
open Classical in
/-- **THE FINAL THEOREM AT THE WINDOW-PASS BUNDLE WITH THE `M` SIDE SLOT** (`dry2h_badSUV` at `toWinM`, the IO
field at `XwM`, the bound at `sQ4`, `sF4`; the ruling on FINDING J7b-m1, option (a)). A definition whose type is the theorem: the
binders after `ff` have the types the application fixes; `hCen` is `FinSUV.badSUV_leS`'s census slot. -/
noncomputable def dry2m_badSUV (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid)
    (hOut : R.out.Valid) (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (_h1 : 1 ≤ qa)
    (_hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
    (ff : FarFactsS Lq R cfg (icsDS hL20 cfg) hs hL) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hPV : cfg.P₀.statement.inp.Valid) (hVV : cfg.P₀.statement.inp.V = 131072)
    (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp) (hPv : cfg.P₀.statement.out.Valid)
    (hnI : nI ≤ 32)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (hgI : gS .inSd = wInSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U hbij ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) nI (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
      32 4)
    (hgL : gS .inLk = wInLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) shdP_eI 13 (2 ^ 19))
    (hgO : gS .outSd = wOutSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U hbij ApF id opsOF 7 38 8 (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
      (NOS cfg sJ0) 12)
    (hgK : gS .outLk = wOutLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U ApF id opsOF (hlS cfg sJ0 + 2) shdP_eO (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1)
      (NOS cfg sJ0) (2 ^ 16))
    (O : J7OthW (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4F InF OutF (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCF
      (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 JRootT (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
      (HdisJ.wdB gS gB hiF) loF hiF chs
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI) (fHS cfg sJ0)) :=
  fun hCen hcLaterF hcMF hcScF hcRelF hcLkF h0 hio hlin o Zh sH eI sk εmax hoff hWr hw hok =>
  FinSUV.badSUV_leS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL (icsDS hL20 cfg) (laterChainR lrV2) U
    (ZK60.Exec.Block.Join.W16.piB K) jcsEv vOCF s0 A qa hA0 hqa sQ4 sF4 XF b4F (fun _ _ => rfl)
    (vdFin (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhfF) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0)
      (o0 := o0) (U := U) (hs := hs) (hL := hL) (InSat := InF) (OutSat := OutF) (qa := qa) (εS := (((sQ4 * qa + sF4 : ℕ) : ℝ≥0∞) * uJ)) (hR := hR)
      (RD := RD) (Rm := RmB) (msX := msX) (h64 := h64) (hL2 := hL2) (e2 := e2) (s0 := s0) (A := A) (nE := nE)
      (kO := cfg.P₀.blockKey) (nT := nT) (dT := dT) (dA := dA) (dP := dP) (kc := kc)
      (toWinM Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI kc hR
        RD RmB msX hL2 e2 qa hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB chs hgI hgL hgO hgK O)
      hcLaterF hcMF hcScF hcRelF hcLkF
      (fun k G hacc _ _ hev => hcIO_SE2F (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0)
        (o0 := o0) (U := U) (xJ := xJF) (hR := hR) (RD := RD) (Rm := RmB) (msX := msX) (h64 := h64) (hL2 := hL2)
        (e2 := e2) (nE := nE) (kO := cfg.P₀.blockKey) (nT := nT) (dT := dT) (dA := dA) (dP := dP) (s0 := s0) (A := A)
        hU hbij hL20 hL64 hhfF hs hL hd0 h0 hio hlin XF
        (SWVdE.hX_fin Lq hL20 cfg hhfF sJ0 (decOutS Lq cfg) d0 o0 kc U s0 A hs hL)
        (fun _ => false) (fun _ => rfl) (KsT cfg.key cfg.P₀.blockKey) (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
        (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs) (Or.inl rfl)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64
        (HdisJ.wdB gS gB hiF) chs o Zh sH eI sk εmax hoff hWr hw hok
        (XwM (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI)
          (xMS Lq hL20 R cfg hs hL h64 (b4F))) k G hacc hev))
    hCen ff

end Final

/-! ## The dry run at the pinned tower rule, census term -/

section Final3

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (nI : ℕ)
variable (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
variable (hR : ShieldU1Run R) {krD : ℕ} {μ ιD : Type} [Fintype μ] [DecidableEq μ] [Fintype ιD]
  (RD : JcRD Lq krD μ ιD) (RmB : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (qa : ℕ)

set_option linter.defProp false in
/-- **THE DRY RUN AT THE PINNED TOWER RULE, CENSUS TERM** (`RedCh.dry3h_badSUV` over `dry2m_badSUV`). A definition
whose type is the theorem. -/
noncomputable def dry3m_badSUV :=
  dry2m_badSUV Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A 7 69 551
    (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI kc hR RD RmB msX hL2
    e2 qa

end Final3

/-! ## The dry run at S with `hFn` guarded, census term -/

section Final5

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ)
variable (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
variable (hR : ShieldU1Run R) {krD : ℕ} {μ ιD : Type} [Fintype μ] [DecidableEq μ] [Fintype ιD]
  (RD : JcRD Lq krD μ ιD) (RmB : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (qa : ℕ)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE DRY RUN AT S WITH `hFn` GUARDED, CENSUS TERM** (`RedCh.dry5h_badSUV` over `dry3m_badSUV`; same binders
in the same order). A definition whose type is the theorem. -/
noncomputable def dry5m_badSUV :=
  fun hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O' hcR hcT
    hcA hcP hS hSi hB hBi hBT hposN hFn =>
  dry3m_badSUV Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 NRS NRS towerDom anchorDom planDom s0 A nI kc hR
    RD RmB msX hL2 e2 qa hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    (chsW (HdisJ.wdB gS gB (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0))) hgI hgL hgO hgK
    (SWFnA.othS2g (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (hs := hs) (hL := hL) (hL64 := hL64) (h64 := h64) (U := U)
      (sJ0 := sJ0) (d0 := d0) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (kc := kc) (hR := hR) (RD := RD) (RmB := RmB)
      (msX := msX) (hL2 := hL2) (e2 := e2) (qa := qa) (gS := gS) (gB := gB) (O' := O') (hcR := hcR) (hcT := hcT)
      (hcA := hcA) (hcP := hcP) (hS := hS) (hSi := hSi) (hB := hB) (hBi := hBi) (hBT := hBT) (hposN := hposN) (hFn := hFn))

end Final5

/-! ## Non-vacuity -/

/-- `RedXm`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedXm.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedXm.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedCm
