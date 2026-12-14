/-
Profile J v2 (D109), the S bundle's `hposN` at the pass's own listings, part 9: **the decoders ask no forest link at
S**: `SWPosS.posFn_S`'s `hIS`, `hFS`, `hOS` discharged.

* generic: **`posN0_keys`** (a computation whose every query is at a key outside the forest's key predicate `Ks` asks
  no link: `PosN 0` at any listing, by `ForestJ.forestJ_ldec_none`);
* at S: **`tagS_ne_blk`** (the stage tag's Merkle keys are not `K_open` at the pinned v2 keys), **`tagS_notKs`** (nor
  the run key: they lie outside `ForestJT.KsT`), **`hIS_S`**, **`hFS_S`**, **`hOS_S`** (S's IN-C, block-frame and
  OUT-C decoders: `PosN 0` at every listing, oracle and input, from `KeyDecS.decOS_keysQ`, `KeyFrS.decFrS_keysQ`,
  `KeyFrS.decOutS_keysQ`);
* **`posFn_SD`**: `SWPosS.posFn_S` with `hIS`, `hFS`, `hOS` discharged (a definition whose type is the theorem; its
  binders `hd0` and the path-pinned block premise `hBlkS` are all that remain of `dry5_badSUV`'s `hposN` and `hFn`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `KeyDecS`'s (the stage tag is separated from the run key at the pinned
v2 keys, so the chain refuses a query at the stage tag's leaf key; failure control: a run-key query whose bytes decode
as a link IS a link).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPosS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyFrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyDecS
import ZK60Formal.Lib.NonVacuity

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosD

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosF (BlkP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSRoot (hdsRA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_log KQ TagK)

/-! ## 1. Queries outside the forest's keys (generic) -/

section Gen

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **A computation asking only outside the forest's keys asks no link**: `PosN 0` at any listing. -/
theorem posN0_keys (S : Steps (ItF R Ks L)) (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) {α : Type}
    (c : OC (QB L) Dig α) (K : Option Dig → Prop) (hc : AllQ (KQ (L := L) K) c) (hK : ∀ k, K k → ¬ Ks k)
    (P : List (QB L × Dig)) : PosN (forestJ R Ks L st hinj hst) S H rep 0 P (c.runLog H).2 :=
  ⟨∅, by simp, fun _ e he => Or.inl (ForestJ.forestJ_ldec_none (R := R) (Ks := Ks) (L := L) (st := st) (hinj := hinj)
    (hst := hst) e.1 (hK _ (allQ_log H hc e (List.mem_of_getElem? he))))⟩

end Gen

/-! ## 2. S's decoders -/

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R0)

/-- **The stage tag's Merkle keys are not `K_open`** at the pinned v2 keys. -/
theorem tagS_ne_blk : ∀ k, TagK cfg.P₀.stageTag k → k ≠ some cfg.P₀.blockKey :=
  KeyFrS.tagK_ne _ _ (by
    rw [cfg.hkeys.stageTag, cfg.hkeys.blockKey]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)

/-- **The stage tag's Merkle keys lie outside S's forest keys** (`KsT`: the run key and `K_open`). -/
theorem tagS_notKs : ∀ k, TagK cfg.P₀.stageTag k → ¬ KsT cfg.key cfg.P₀.blockKey k := by
  intro k hk h
  rcases h with h | h
  · exact KeyFrS.stageK_ne cfg k hk h
  · exact tagS_ne_blk cfg k hk h

variable {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
  (S : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))

/-- **S's IN-C decoder asks no forest link.** -/
theorem hIS_S (G : QB Lq → Dig) (rep : List (ι × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (s : ClsStmt Hdr) (P : List (QB Lq × Dig)) (raw : List UInt8) (bb q : Dig) :
    PosN (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst) S G rep 0 P
      ((decOS Lq cfg s raw bb q).runLog G).2 :=
  posN0_keys S G rep _ _ (KeyDecS.decOS_keysQ Lq cfg s raw bb q) (tagS_notKs cfg) P

/-- **S's block-frame decoder asks no forest link.** -/
theorem hFS_S (G : QB Lq → Dig) (rep : List (ι × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (s : ClsStmt Hdr) (P : List (QB Lq × Dig)) (j : ℕ) (raw : List UInt8) (bb q : Dig) :
    PosN (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst) S G rep 0 P
      ((decFrameOCA lrV2OC (cfg.pubAt s) j raw bb q).runLog G).2 :=
  posN0_keys S G rep _ _ (KeyFrS.decFrS_keysQ Lq cfg s j raw bb q) (tagS_notKs cfg) P

/-- **S's OUT-C decoder asks no forest link.** -/
theorem hOS_S (G : QB Lq → Dig) (rep : List (ι × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
    (s : ClsStmt Hdr) (P : List (QB Lq × Dig)) (raw : List UInt8) (bb q : Dig) :
    PosN (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq st hinj hst) S G rep 0 P
      ((decOutS Lq cfg s raw bb q).runLog G).2 :=
  posN0_keys S G rep _ _ (KeyFrS.decOutS_keysQ Lq cfg s raw bb q) (tagS_notKs cfg) P

end AtS

/-! ## 3. `hposN` and `hFn` at S from `hd0` and the block premise -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

set_option linter.defProp false in
/-- **`hposN` AND `hFn` AT S FROM `hd0` AND `hBlkS`** (`SWPosS.posFn_S` with the decoders' premises discharged): a
definition whose type is the theorem; its binders are `hd0` and `hBlkS`. -/
noncomputable def posFn_SD :=
  fun hd0 hBlkS => SWPosS.posFn_S Lq hL20 R cfg hp hs hL hL64 h64 sJ0 d0 o0 s0 A hd0
    (fun G P raw bb q => hIS_S Lq cfg _ G _ _ P raw bb q)
    (fun G P j raw bb q => hFS_S Lq cfg _ G _ _ P j raw bb q)
    (fun G P raw bb q => hOS_S Lq cfg _ G _ _ P raw bb q) hBlkS

end Final

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := KeyDecS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := KeyDecS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWPosD
