/-
Profile J v2 (D109), the S bundle's replay listings at the final pass (the coordinator's session-20 item 2), part 2:
**O's `hR_hd` … `hrep` at S's actual objects** (the final pass `vOCSE2` at `kO := cfg.P₀.blockKey`, `Adv := aProj s0 A`,
S's forest `stT` / `KsT` with the four roots `run`, `tower`, `anchor`, `plan`, the pinned step rule
`WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)`, S's window family `HdisJ.wdB gS gB hiSJ`), with J7's `hposN`
choice `nE = nT = ℓ := RDLn.NRS` and the chains' domains `ForestJT.towerDom`, `anchorDom`, `planDom` (the domains
`stT` starts the three `K_open` roots at).

* the listings: `hR_hd := RDSe2.hRSE2 …` (the run root's), `hT_hd := RDSe2.hTSE2 …` (block `k`'s tower record's run
  heads), `hA_hd = hP_hd := []`, `ℓ := NRS`;
* **`othS`**: `SWDryW.J7OthW` at S's objects from `O' : SWOthP.J7OthP …` at those listings, with **`hℓr`**
  (`RDSe2.hlr_SE2`), **`hrep`** (`RDSe2.hrep_SE2` at S's start map: the four starts by `rfl`, `ℓ ≤ nE`, `ℓ ≤ nT` with
  equality) and **`hpfx`** (`RDSe2.hpfx_SE2`, the root map from `O'.hroot`) discharged;
* **`dry4_badSUV`**: `SWDry3.dry3_badSUV` at the pinned `nE nT dT dA dP` and `chs := CBFor2.chsW (HdisJ.wdB gS gB
  hiSJ)`, with `O := othS …`: a definition whose type is the theorem; its binder list is the punch list.

Named inputs of `othS` (none carries a conclusion): J7's root pins `O'.cR = .run`, `O'.cT = .tower`, `O'.cA = .anchor`,
`O'.cP = .plan` (the values `BatWS.hroot_WS` and `stT` use; each satisfiable by J7's choice), the window-head facts of
`hpfx` (`hS`, `hSi`, `hB`, `hBi`, `hBT`: each window's heads below the run chain's heads at the extended pass's
operations, within `NRS` items, the tower kinds' below `hT_hd`; the windows' own analysis), and **`hposN`** at the four
roots (the one listing fact still open: `PosN 56` of the final pass's log after the adversary's).

No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RDSe2`'s (an output's block chains' list carries `26 + 2` replays;
failure control: `26 + 2 ≠ 26`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOthP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDLn
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWCenZ (cenSU_leZ)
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S dry3_badSUV)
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

section Final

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

/-- The final pass at the pinned replay caps and domains. -/
local notation "vOCR" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom

/-- The extended pass `vOCSE` at the pinned run-replay cap. -/
local notation "vOCER" => vOCSE cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS

/-- S's forest. -/
local notation "fR" => forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
  (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
  (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)

/-- S's steps at the pinned tower rule. -/
local notation "stpR" => stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
  (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))

/-- The run root's listing at the final pass. -/
local notation "hRS" => hRSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
  (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
  (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
  (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl)

/-- Block `k`'s tower listing at the final pass. -/
local notation "hTS" => hTSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
  (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
  (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
  (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inr rfl)

/-- The run chain's heads at the extended pass's operations (the windows' `hpfx` reference). -/
local notation "rHdR" => runHd (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq cfg.key (Or.inl rfl)
  (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (c + offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) cfg.key))

local notation "XF" => XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A
local notation "b4F" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U jcsEv
  (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) hR RD
  (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ0 (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)))
  RmB cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2
local notation "InF" => InSatA Lq hL20 R cfg hs hL (ZK60.Exec.Block.Join.W16.piB K) s0 A
  (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A)
local notation "OutF" => OutSatVS Lq R (ZK60.Exec.Block.Join.W16.piB K) s0 A
  (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A)
local notation "loF" => SBRg.loSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0
local notation "hiF" => SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0

include hp in
/-- **O AT S WITH THE REPLAY LISTINGS**: `J7OthW` at S's objects from `O'` at the listings `hRSE2` / `hTSE2` / `[]` /
`[]`, `ℓ := NRS`; `hℓr`, `hrep`, `hpfx` discharged; `hposN` and the windows' head facts named. -/
noncomputable def othS
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (O' : J7OthP (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4F InF OutF (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCR
      (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) JRootT (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
      (HdisJ.wdB gS gB hiF) loF hiF (chsW (HdisJ.wdB gS gB hiF))
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 NRS NRS towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2)
        (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI) (fHS cfg sJ0)
      NRS (fun G => hRS G) (fun G k => hTS G k) (fun _ _ => []) (fun _ _ => []))
    (hcR : O'.cR = JRootT.run) (hcT : O'.cT = JRootT.tower) (hcA : O'.cA = JRootT.anchor)
    (hcP : O'.cP = JRootT.plan)
    (hS : ∀ G s, (gS s).heads () (((aProj s0 A).bind vOCER).run G) <+: rHdR (ropsS ((vOCER ((aProj s0 A).run G)).run G)))
    (hSi : ∀ G s, (((gS s).heads () (((aProj s0 A).bind vOCER).run G)).flatMap (stpR).items).length ≤ NRS)
    (hB : ∀ G (k : Fin blocks) j, CBForest.onT j = false →
      (gB k j).heads () (((aProj s0 A).bind vOCER).run G) <+: rHdR (ropsS ((vOCER ((aProj s0 A).run G)).run G)))
    (hBi : ∀ G (k : Fin blocks) j, CBForest.onT j = false →
      (((gB k j).heads () (((aProj s0 A).bind vOCER).run G)).flatMap (stpR).items).length ≤ NRS)
    (hBT : ∀ G (k : Fin blocks) j, CBForest.onT j = true →
      (gB k j).heads () (((aProj s0 A).bind vOCER).run G) <+: hTS G k.1)
    (hposN : ∀ G, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (fun _ => []) (fun _ => []) blocks) 56 ((aProj s0 A).runLog G).2 ((vOCR ((aProj s0 A).run G)).runLog G).2) :
    J7OthW (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4F InF OutF (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCR
      (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) JRootT (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
      (HdisJ.wdB gS gB hiF) loF hiF (chsW (HdisJ.wdB gS gB hiF))
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 NRS NRS towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2)
        (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI) (fHS cfg sJ0) :=
  O'.toW
    (fun G q hq => hpfx_SE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
      (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) gS gB hiF O'.cR O'.cT O'.cA O'.cP
      (fun G k => hTS G k) (fun _ _ => []) (fun _ _ => []) O'.hroot hS hSi hB hBi hBT G q hq)
    (hlr_SE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
      (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) (Or.inr rfl) O'.cR O'.cT O'.cA O'.cP)
    (by rw [hcR, hcT, hcA, hcP]; exact hposN)
    (by
      rw [hcR, hcT, hcA, hcP]
      exact hrep_SE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
        (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
        (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
        (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) (Or.inr rfl)
        (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
        (hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
        (hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
        JRootT.run JRootT.tower JRootT.anchor JRootT.plan hL rfl (by rw [towerDom_len]; omega) rfl
        (by rw [anchorDom_len]; omega) rfl (by rw [planDom_len]; omega) rfl le_rfl le_rfl)

include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH O's REPLAY LISTINGS AT S**: `SWDry3.dry3_badSUV` at `nE = nT := NRS`, the chains' domains
`towerDom`, `anchorDom`, `planDom`, `chs := chsW (HdisJ.wdB gS gB hiSJ)` and `O := othS …`. A definition whose type
is the theorem; its binder list is the punch list. -/
noncomputable def dry4_badSUV :=
  fun hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O' hcR hcT
    hcA hcP hS hSi hB hBi hBT hposN =>
  dry3_badSUV Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 NRS NRS towerDom anchorDom planDom s0 A nI kc hR
    RD RmB msX hL2 e2 qa hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    (chsW (HdisJ.wdB gS gB hiF)) hgI hgL hgO hgK
    (othS (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (hs := hs) (hL := hL) (hL64 := hL64) (h64 := h64) (U := U)
      (sJ0 := sJ0) (d0 := d0) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (kc := kc) (hR := hR) (RD := RD) (RmB := RmB)
      (msX := msX) (hL2 := hL2) (e2 := e2) (qa := qa) (gS := gS) (gB := gB) (O' := O') (hcR := hcR) (hcT := hcT)
      (hcA := hcA) (hcP := hcP) (hS := hS) (hSi := hSi) (hB := hB) (hBi := hBi) (hBT := hBT) (hposN := hposN))

end Final

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RDSe2.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RDSe2.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepS
