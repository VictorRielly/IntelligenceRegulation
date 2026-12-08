/-
Profile J v2 (D109), the S bundle's `hposN` at the pass's own listings, part 8: **`hposN` and `hFn` AT S** (the dry run's
binders of `SWRepB.dry5_badSUV`), from `SWPosF.passPF` at S's recording pass and `SWPosR.hposN_red`.

* **`hparO_S`**, **`hfitO_S`** (S's recording output's operations parse under S's run rule at the run key and fit, at
  every input and oracle: `RDPa.vOCS_ropsF` + `RDPa.runParseJ` with an empty tail; `RDPb.hfit_SR` on a prefix);
* **`vOCS_opsA`** (when IN-C decodes, S's recording output's operations are `RepSRun.opsA … blocks` at S's block
  computation `SWRepB.blkSP`);
* **`hpf_S`** (`passPF`'s `hpf` at the final instance: `hpar`, `hfit` and the bridge `hdsRA`'s items `<+:` the final
  run listing `hRSE2`'s, via `RunHd.hdsR_items`, `SWPosR.pfx_trI_runHd` at `opsE`, `SWLpA.items_pfx_of_map`);
* **`hE_S`**, **`hR_S`** (the final pass's run replay and block-chain replays ask only replayed steps at S:
  `SWPosR.repE_posN` with `RDPa.hpar_S`, `RDPb.hfit_SR`, `RDOc.vOCS_opsELenS`; `SWPosR.towR_posN` with
  `SWTwS.hparT_SE2`, `SWTwS.hfitT_SE2`, `RDTw.vOCS_towLen_NRS`);
* **`posFn_S`**: `dry5_badSUV`'s `hposN` and `hFn` at the final instance (`vOCSE2` at the pinned caps and domains,
  `Adv := aProj s0 A`, the listing `repJ` at `hRSE2` / `hTSE2` / `ancF` / `plnF`).

Named premises (none carries a conclusion): `hd0` (the default source's lengths, a `dry5` binder), the decoders'
`PosN 0` at the final listing (`hIS`, `hFS`, `hOS`), and `hBlkS`: `SWPosF.BlkP` (the path-pinned block premise of
`root_passTP`) at S's objects, the listing `(run, hdsRA …) :: repJ …` and the carried fact `SWRepA.AqAP` at `ancF` /
`plnF`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RDSe2`'s (an output's block chains' list carries `26 + 2` replays;
failure control: `26 + 2 ≠ 26`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDPb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWX
import ZK60Formal.Lib.NonVacuity


namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024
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
open ZK60.J.Blk (jCfgV2)
open ZK60.Exec.Block (Core)
open ZK60.B6b.TowerExec (BlockCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepB (blkSP ancF plnF FnS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosF (BlkP passPF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRun (opsA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot (hdsRA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (opsE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepA (aqAP_mono)
open ZK60.B6b.TowerExec (NIt)

/-! ## 1. S's recording output's operations -/

section Out

variable {Hdr PB Θ : Type} (Lq : ℕ) {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0)
  (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S's recording output's operations parse under S's run rule** at the run key, at every input and oracle. -/
theorem hparO_S (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (kO : Dig) (gO kr m2 wB : ℕ)
    (lat : List ℕ) (hkey : cfg.key ≠ some kO) (h64 : (jIncPart (pDS cfg)).sq + 28366 + gO < 2 ^ 64)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ∃ Z : List Link.Stp, Link.stpsOps Z = ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G).1.2.2
      ∧ Link.StpOK (fun c => WfS (jIncPart (pDS cfg)).sq gO kr m2 wB lat
          (c + offS kO (jIncPart (pDS cfg)).sq gO cfg.key)) 0 Z := by
  have ho : offS kO (jIncPart (pDS cfg)).sq gO cfg.key = 0 := offS_key _ _ _ _ hkey
  rw [ho]
  rcases RDPa.vOCS_ropsF Lq cfg sJ (decOutS Lq cfg) d0 o0 hL20 hd0 b G with ⟨h1, -⟩ | ⟨P0, bs, hP0, hm, hb, he⟩
  · exact ⟨[], h1.symm, trivial⟩
  · obtain ⟨Z, hZ, hok⟩ := RDPa.runParseJ (jIncPart (pDS cfg)).sq gO (twS kr m2 wB lat) P0 [] bs hP0 hb hm
      (Nat.zero_le _) (Nat.zero_le _) h64
    refine ⟨Z, ?_, hok⟩
    rw [hZ, List.append_nil]
    exact he.symm

/-- **S's recording output's items fit** (a prefix of the extended record's). -/
theorem hfitO_S (hp : JHdrPinS cfg.hw) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (key : Option Dig) (b : ClsStmt Hdr × JFrames)
    (G : QB Lq → Dig) :
    ∀ t ∈ opItems 0 (((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G).1.2.2),
      (NIt.std key t).Fits (fun _ => false) Lq := by
  intro t ht
  refine RDPb.hfit_SR Lq cfg sJ d0 o0 (hhf_of_pinS cfg.hw hp hL20) hL20 hL64 hd0 key b G t ?_
  unfold opsE
  rw [opItems_append]
  exact List.mem_append_left _ ht

/-- **When IN-C decodes, S's recording output's operations are `opsA … blocks`.** -/
theorem vOCS_opsA
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (x : Tr × List Op)
    (hx : x1A G cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
      (jIncPart (pDS cfg)).len (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) b.2 = some x) :
    ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.2
      = opsA G cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
        (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1))
        (fun j fr t => prj (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ)
          d0 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
          j fr t)) b.2 blocks := by
  rw [RepSRun.opsA_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ x hx]
  unfold vOCS ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT.vOCJsTG
  exact SWPosF.vSingOCT_opsA G cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt b.1).stmtDigest (cfg.pubAt b.1).blockDigest Tr.state posOC (decOS Lq cfg b.1)
    (decFrameOCA lrV2OC (cfg.pubAt b.1))
    (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ) d0
      (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)))
    o0 blocks (decOut b.1) b.2 x hx

end Out

/-- `cIn + 28,366 + gO + 2,866 < 2^64` at S (the tower records' parse bound). -/
theorem h64TS {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) :
    cInS cfg + 28366 + gOS cfg + 2866 < 2 ^ 64 := by
  have h1 := OutPadS.part_sq_le (jIncPart (pDS cfg)) (OutPadS.hpsDS cfg)
  rw [SBHs2.pDS_len] at h1
  have h2 : gOS cfg = 708 := PfVS.pOS_sq cfg
  have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  show (jIncPart (pDS cfg)).sq + 28366 + gOS cfg + 2866 < 2 ^ 64
  omega

/-! ## 2. `hposN` and `hFn` at the final instance -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- The final pass at the pinned replay caps and domains. -/
local notation "vOCR" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom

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

/-- The pass's anchor listings at the adversary's output. -/
local notation "aLs" => ancF Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)

/-- The pass's plan listings at the adversary's output. -/
local notation "pLs" => plnF Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)

/-- S's run-rule offset. -/
local notation "offR" => offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)

/-- S's run rule. -/
local notation "WfR" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

include hL20 hL64 hp in
/-- **`hposN` AND `hFn` AT S** (`SWRepB.dry5_badSUV`'s binders): `PosN 56` of the final pass's log after the
adversary's at the final listing, and every block that runs on S's pass has its anchor and plan chains' queries in
the adversary's log followed by the recording pass's. -/
theorem posFn_S (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hIS : ∀ G P raw bb q, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (aLs G) (pLs G) blocks) 0 P ((decOS Lq cfg ((aProj s0 A).run G).1 raw bb q).runLog G).2)
    (hFS : ∀ G P j raw bb q, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (aLs G) (pLs G) blocks) 0 P
      ((decFrameOCA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1) j raw bb q).runLog G).2)
    (hOS : ∀ G P raw bb q, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (aLs G) (pLs G) blocks) 0 P ((decOutS Lq cfg ((aProj s0 A).run G).1 raw bb q).runLog G).2)
    (hBlkS : ∀ G, BlkP (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs) offR WfR
      (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) G
      ((JRootT.run, hdsRA offR WfR G cfg.domain cfg.key (Or.inl rfl) (clsHdrOf cfg.hw ((aProj s0 A).run G).1)
        (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt ((aProj s0 A).run G).1) (decOS Lq cfg ((aProj s0 A).run G).1)
        (decFrameOCA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1)) (blkSP Lq cfg sJ0 d0 ((aProj s0 A).run G).1)
        ((aProj s0 A).run G).2)
        :: repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G) (aLs G) (pLs G) blocks)
      (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (Or.inl rfl) (clsHdrOf cfg.hw ((aProj s0 A).run G).1)
      (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt ((aProj s0 A).run G).1) (decOS Lq cfg ((aProj s0 A).run G).1)
      (decFrameOCA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1)) (jpS cfg sJ0) (nBS cfg sJ0) d0 (cfg.pubAt sJ0).tags
      (jCfgV2 (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog) (firstOCTA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1))
      ((aProj s0 A).run G).2 JRootT.run (AqAP fR stpR G JRootT.anchor JRootT.plan (aLs G) (pLs G))) :
    (∀ G, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (aLs G) (pLs G) blocks) 56 ((aProj s0 A).runLog G).2 ((vOCR ((aProj s0 A).run G)).runLog G).2)
    ∧ (∀ G, FnS Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A) fR stpR
      JRootT.anchor JRootT.plan G
      (((aProj s0 A).runLog G).2 ++ ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).runLog G).2)) := by
  have hpass : ∀ G, PosN fR stpR G (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G)
      (aLs G) (pLs G) blocks) 56 ((aProj s0 A).runLog G).2
        ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).runLog G).2
      ∧ FnS Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A) fR stpR
        JRootT.anchor JRootT.plan G
        (((aProj s0 A).runLog G).2 ++ ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).runLog G).2) := by
    intro G
    have h8 : (clsHdrOf cfg.hw ((aProj s0 A).run G).1).length = 8 := rfl
    refine passPF offR WfR (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) G
      (repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan (hRS G) (hTS G) (aLs G) (pLs G) blocks)
      (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (Or.inl rfl) (clsHdrOf cfg.hw ((aProj s0 A).run G).1)
      (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt ((aProj s0 A).run G).1) (decOS Lq cfg ((aProj s0 A).run G).1)
      (decFrameOCA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1)) (decOutS Lq cfg ((aProj s0 A).run G).1)
      (jpS cfg sJ0) (nBS cfg sJ0) d0 (cfg.pubAt sJ0).tags (jCfgV2 (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog)
      (firstOCTA lrV2OC (cfg.pubAt ((aProj s0 A).run G).1)) o0 ((aProj s0 A).run G).2 lrV2 Lq hL20
      (icsDS hL20 cfg ((aProj s0 A).run G).1) JRootT.run (hRS G)
      (RepJ.repJ_memR _ _ _ _ _ _ _ _ _) hL rfl ?_ (hIS G) (hFS G) (hOS G)
      (AqAP fR stpR G JRootT.anchor JRootT.plan (aLs G) (pLs G))
      (aqAP_mono fR stpR G JRootT.anchor JRootT.plan (aLs G) (pLs G)) (hBlkS G) (by omega)
      ((aProj s0 A).runLog G).2
    intro x hx
    have hO := vOCS_opsA Lq cfg sJ0 d0 o0 (decOutS Lq cfg) ((aProj s0 A).run G) G x hx
    have hpar' := hparO_S Lq cfg sJ0 d0 o0 hL20 hd0 cfg.P₀.blockKey (gOS cfg) 7 69 551 (rsLat laterV2)
      (BatWX.hkeyS cfg sJ0) (h64cS cfg) ((aProj s0 A).run G) G
    have hfit' := hfitO_S Lq cfg sJ0 d0 o0 hp hL20 hL64 hd0 cfg.key ((aProj s0 A).run G) G
    rw [← hO]
    refine ⟨hpar', hfit', ?_⟩
    unfold hdsRA
    rw [← hO]
    have hi := RunHd.hdsR_items (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq offR WfR
      (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl) _ hpar' hfit'
    have hl := SWPosR.pfx_trI_runHd (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (L := Lq) offR WfR
      (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS cfg.key (Or.inl rfl)
      (opsE cfg ((aProj s0 A).run G).1.verdict ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).run G))
      _ ⟨_, rfl⟩
      (RDPa.hpar_S Lq cfg sJ0 d0 o0 hL20 hd0 cfg.P₀.blockKey (gOS cfg) 7 69 551 (rsLat laterV2)
        (BatWX.hkeyS cfg sJ0) (le_of_eq (PfVS.pOS_sq cfg).symm) (h64cS cfg) ((aProj s0 A).run G) G)
      (RDPb.hfit_SR Lq cfg sJ0 d0 o0 (hhf_of_pinS cfg.hw hp hL20) hL20 hL64 hd0 cfg.key ((aProj s0 A).run G) G)
      (RDOc.vOCS_opsELenS Lq cfg sJ0 d0 o0 hL20 hd0 ((aProj s0 A).run G) G)
    rw [← hi] at hl
    have e : hRS G = trI stpR NRS (runHd (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq cfg.key (Or.inl rfl)
        (fun c => WfR (c + offR cfg.key))
        (opsE cfg ((aProj s0 A).run G).1.verdict
          ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).run G))) := by
      unfold hRSE2
      rw [SWPosR.ropsS_SE2]
    rw [e]
    exact SWLpA.items_pfx_of_map _ _ _ _ hl
  refine ⟨fun G => ?_, fun G => (hpass G).2⟩
  refine SWPosR.hposN_red cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
    (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) offR WfR (hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) _ G 56 _ (hpass G).1 ?_ ?_
  · exact SWPosR.repE_posN cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
      (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) offR WfR (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) JRootT.run hL rfl _ G (RepJ.repJ_memR _ _ _ _ _ _ _ _ _)
      (RDPa.hpar_S Lq cfg sJ0 d0 o0 hL20 hd0 cfg.P₀.blockKey (gOS cfg) 7 69 551 (rsLat laterV2)
        (BatWX.hkeyS cfg sJ0) (le_of_eq (PfVS.pOS_sq cfg).symm) (h64cS cfg) ((aProj s0 A).run G) G)
      (RDPb.hfit_SR Lq cfg sJ0 d0 o0 (hhf_of_pinS cfg.hw hp hL20) hL20 hL64 hd0 cfg.key ((aProj s0 A).run G) G)
      (RDOc.vOCS_opsELenS Lq cfg sJ0 d0 o0 hL20 hd0 ((aProj s0 A).run G) G) _
  · exact SWPosR.towR_posN cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
      (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) offR WfR (hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inr rfl) JRootT.tower JRootT.anchor JRootT.plan _ G
      (by rw [towerDom_len]; omega) rfl (by rw [anchorDom_len]; omega) rfl (by rw [planDom_len]; omega) rfl
      (fun k hk => RepJ.repJ_memT _ _ _ _ _ _ _ _ _ hk)
      ⟨_, RepJ.repJ_memA _ _ _ _ _ _ _ _ _ (k := 0) (by decide)⟩
      ⟨_, RepJ.repJ_memP _ _ _ _ _ _ _ _ _ (k := 0) (by decide)⟩
      (fun k => SWTwS.hparT_SE2 Lq hL20 cfg sJ0 (decOutS Lq cfg) d0 o0 (cInS cfg) (gOS cfg) cfg.P₀.blockKey NRS NRS
        towerDom anchorDom planDom (aProj s0 A) G k (h64TS cfg))
      (fun k => SWTwS.hfitT_SE2 Lq hL20 cfg sJ0 (decOutS Lq cfg) d0 o0 cfg.P₀.blockKey NRS NRS towerDom anchorDom
        planDom hL64 (aProj s0 A) G k)
      (fun k => by
        rw [SWTwS.recSE2]
        exact RDTw.vOCS_towLen_NRS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G) G k) _

end Final

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RDSe2.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RDSe2.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosS
