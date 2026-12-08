/-
Profile J v2 (D109), the S bundle's replay listings with the anchor and plan chains of ruling J7c-pos1 (a), part 5:
**O at S at the pass's own anchor and plan listings** (`SWAnL.ancP` / `plnP` at S's recording pass), the coordinator's
session-22 item 1.

* generic: **`ancQ_of_fn`**, **`plnQ_of_fn`** (when every block that runs has its anchor and plan chains' queries in a
  log (`SWTrpP.FnP` of `SWRepA.AqAP`), a non-empty listed chain's queries are in that log);
* at S's objects (the block computation `blkSP`: `TwTerm.blkOCJT` at the rule-`lrV2` authenticator, `jpS`, `nBS`,
  `jCfgV2 (cfg.pubAt sJ).blockKey …`, `firstOCTA lrV2OC`, exactly as `SBHBr.vOCS` runs it): **`ancS`**, **`plnS`**
  (block `k`'s listings at the pass on the prover's output `b`), `ancF`, `plnF` (at the adversary's output), **`FnS`**
  (every block that runs on S's pass has its anchor and plan chains' queries in the log), `ancS_q`, `plnS_q`,
  `ancF_len`, `plnF_len`, `logS_lift` (the recording pass's log lies in the final pass's);
* **`othS2`**: `SWDryW.J7OthW` at S's objects from `O' : SWOthP.J7OthP …` at the listings `hRSE2` / `hTSE2` /
  **`ancF`** / **`plnF`**, `ℓ := NRS`, with **`hℓr`** (each anchor or plan chain carries at most three items),
  **`hrep`** (the run and tower chains and the empty anchor and plan listings by `RDSe2.hrep_SE2`; a non-empty listing
  by `FnS` at the recording pass's log, carried into the final pass's) and **`hpfx`** (`RDSe2.hpfx_SE2` at these
  listings) discharged;
* **`dry5_badSUV`**: `SWDry3.dry3_badSUV` with `O := othS2 …`: a definition whose type is the theorem; its binder list
  is the punch list. FINDING J7c-pos1 is fixed by construction: `hposN` is asked at the listings the pass itself asks.

Named inputs of `othS2` (none carries a conclusion): those of `SWRepS.othS` (`hposN` now at the new listings) and
**`hFn`** (`FnS` at the adversary's log followed by the recording pass's: `SWRepA.root_passTP`'s third conclusion, to be
discharged with `hposN` from the path-pinned block premise at S). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RDSe2`'s (an output's block chains' list carries `26 + 2` replays;
failure control: `26 + 2 ≠ 26`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRepA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepB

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepS (othS)
open ZK60.J.Blk (jCfgV2)
open ZK60.Exec.Block (Core)
open ZK60.B6b.TowerExec (BlockCfg)

/-! ## 1. A non-empty listed chain's queries from the carried fact (generic) -/

section Gen

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
variable (H : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) {InSeg : Type}
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List (List UInt8))
variable (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
  (cfg : BlockCfg) (F : FirstOC L BlockSrc FP) (hkO : Ks (some cfg.kOpen))
variable {ι : Type} (C : ChainEncF ι (ItF R Ks L) (QB L) Dig) (S : Steps (ItF R Ks L)) (cA cP : ι) (nb : ℕ)
  (P : List (QB L × Dig))

/-- **A non-empty anchor listing's chain queries are in the log** where every block that runs has its fact. -/
theorem ancQ_of_fn
    (hFn : FnP H decFC posC (st0 (t0A H domain key hdr)) blkOC segs
      (AqAP C S H cA cP
        (ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO)
        (plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO)) nb
      (x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs) P)
    (k : ℕ) (hk : k < nb)
    (h : ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO k
      ≠ []) :
    ∀ z ∈ OC.queries H ((C.toEnc cA).chainOC
      ((ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO
        k).flatMap S.items)), z ∈ P.map Prod.fst := by
  obtain ⟨x, hx, hr⟩ := ancP_ran R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB
    d0 cfg F hkO k h
  exact (hFn x hx k hk hr).1

/-- **A non-empty plan listing's chain queries are in the log** where every block that runs has its fact. -/
theorem plnQ_of_fn
    (hFn : FnP H decFC posC (st0 (t0A H domain key hdr)) blkOC segs
      (AqAP C S H cA cP
        (ancP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO)
        (plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO)) nb
      (x1A H domain key hdr inOps inLen stmtD0 st0 posC decInC segs) P)
    (k : ℕ) (hk : k < nb)
    (h : plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO k
      ≠ []) :
    ∀ z ∈ OC.queries H ((C.toEnc cP).chainOC
      ((plnP R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB d0 cfg F hkO
        k).flatMap S.items)), z ∈ P.map Prod.fst := by
  obtain ⟨x, hx, hr⟩ := plnP_ran R Ks H domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC segs J bdig0 nB
    d0 cfg F hkO k h
  exact (hFn x hx k hk hr).2

end Gen

/-! ## 2. The listings at S's recording pass -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0)
  (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
variable (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hkO : Ks (some cfg.P₀.blockKey))

/-- **S's block computation** at the statement `s` (as `SBHBr.vOCS` runs it). -/
noncomputable def blkSP (s : ClsStmt Hdr) : ℕ → Core × Option (List UInt8) → Tr → OC (QB Lq) Dig (List Op × Tr) :=
  fun j fr t => prj (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt s).blockDigest (nBS cfg sJ) d0
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) j fr t)

/-- **Block `k`'s anchor listing at S's pass** on the prover's output `b`, at the oracle `G`. -/
noncomputable def ancS (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) : ℕ → List (ItF Rm Ks Lq) :=
  ancP Rm Ks G cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1))
    (blkSP Lq cfg sJ d0 b.1) b.2 (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)).toFirstOC hkO

/-- **Block `k`'s plan listing at S's pass** on the prover's output `b`, at the oracle `G`. -/
noncomputable def plnS (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) : ℕ → List (ItF Rm Ks Lq) :=
  plnP Rm Ks G cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1))
    (blkSP Lq cfg sJ d0 b.1) b.2 (jpS cfg sJ) (cfg.pubAt b.1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)).toFirstOC hkO

variable (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

/-- The anchor listings at the adversary's output (O's `hA_hd`). -/
noncomputable def ancF (G : QB Lq → Dig) : ℕ → List (ItF Rm Ks Lq) := ancS Lq cfg sJ d0 Rm Ks hkO (Adv.run G) G

/-- The plan listings at the adversary's output (O's `hP_hd`). -/
noncomputable def plnF (G : QB Lq → Dig) : ℕ → List (ItF Rm Ks Lq) := plnS Lq cfg sJ d0 Rm Ks hkO (Adv.run G) G

variable {ι : Type} (C : ChainEncF ι (ItF Rm Ks Lq) (QB Lq) Dig) (S : Steps (ItF Rm Ks Lq)) (cA cP : ι)

/-- **Every block that runs on S's pass** at the adversary's output has its anchor and plan chains' queries in `P`. -/
def FnS (G : QB Lq → Dig) (P : List (QB Lq × Dig)) : Prop :=
  FnP G (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) posOC
    (Tr.state (t0A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1))) (blkSP Lq cfg sJ d0 (Adv.run G).1)
    (Adv.run G).2
    (AqAP C S G cA cP (ancF Lq cfg sJ d0 Rm Ks hkO Adv G) (plnF Lq cfg sJ d0 Rm Ks hkO Adv G)) blocks
    (x1A G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
      (jIncPart (pDS cfg)).len (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
      (Adv.run G).2) P

theorem ancS_q (G : QB Lq → Dig) (P : List (QB Lq × Dig)) (hFn : FnS Lq cfg sJ d0 Rm Ks hkO Adv C S cA cP G P)
    (k : ℕ) (hk : k < blocks) (h : ancF Lq cfg sJ d0 Rm Ks hkO Adv G k ≠ []) :
    ∀ z ∈ OC.queries G ((C.toEnc cA).chainOC ((ancF Lq cfg sJ d0 Rm Ks hkO Adv G k).flatMap S.items)),
      z ∈ P.map Prod.fst :=
  ancQ_of_fn Rm Ks G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 (jpS cfg sJ)
    (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC hkO C S cA cP blocks P hFn k hk h

theorem plnS_q (G : QB Lq → Dig) (P : List (QB Lq × Dig)) (hFn : FnS Lq cfg sJ d0 Rm Ks hkO Adv C S cA cP G P)
    (k : ℕ) (hk : k < blocks) (h : plnF Lq cfg sJ d0 Rm Ks hkO Adv G k ≠ []) :
    ∀ z ∈ OC.queries G ((C.toEnc cP).chainOC ((plnF Lq cfg sJ d0 Rm Ks hkO Adv G k).flatMap S.items)),
      z ∈ P.map Prod.fst :=
  plnQ_of_fn Rm Ks G cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 (jpS cfg sJ)
    (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC hkO C S cA cP blocks P hFn k hk h

variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

theorem ancF_len (hR : RmPins Rm) (hL : 256 ≤ Lq) (G : QB Lq → Dig) (k : ℕ) :
    ((ancF Lq cfg sJ d0 Rm Ks hkO Adv G k).flatMap (stepsF Rm Ks Lq off W hW hW64).items).length ≤ 3 :=
  ancP_len Rm Ks off W hW hW64 hR hL G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC hkO
    cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 k

theorem plnF_len (hR : RmPins Rm) (hL : 256 ≤ Lq) (G : QB Lq → Dig) (k : ℕ) :
    ((plnF Lq cfg sJ d0 Rm Ks hkO Adv G k).flatMap (stepsF Rm Ks Lq off W hW hW64).items).length ≤ 3 :=
  plnP_len Rm Ks off W hW hW64 hR hL G (jpS cfg sJ) (cfg.pubAt (Adv.run G).1).blockDigest (nBS cfg sJ) d0
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt (Adv.run G).1)).toFirstOC hkO
    cfg.domain cfg.key (clsHdrOf cfg.hw (Adv.run G).1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt (Adv.run G).1).stmtDigest Tr.state posOC (decOS Lq cfg (Adv.run G).1)
    (decFrameOCA lrV2OC (cfg.pubAt (Adv.run G).1)) (blkSP Lq cfg sJ d0 (Adv.run G).1) (Adv.run G).2 k

/-- **The recording pass's log lies in the final pass's** (after the adversary's). -/
theorem logS_lift
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (G : QB Lq → Dig) (z : QB Lq)
    (h : z ∈ ((Adv.runLog G).2 ++ ((vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).runLog G).2).map Prod.fst) :
    z ∈ ((Adv.runLog G).2
      ++ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).runLog G).2).map Prod.fst := by
  rw [vOCSE2_log, vOCSE_log]
  rw [List.map_append, List.mem_append] at h
  simp only [List.map_append, List.mem_append]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl h))

end AtS

/-! ## 3. O at S at the pass's own listings, and the dry run -/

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

/-- The pass's anchor listings at the adversary's output. -/
local notation "aLs" => ancF Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)

/-- The pass's plan listings at the adversary's output. -/
local notation "pLs" => plnF Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)

include hp in
/-- **O AT S AT THE PASS'S OWN LISTINGS**: `J7OthW` at S's objects from `O'` at the listings `hRSE2` / `hTSE2` /
`ancF` / `plnF`, `ℓ := NRS`; `hℓr`, `hrep`, `hpfx` discharged; `hposN`, `hFn` and the windows' head facts named. -/
noncomputable def othS2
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
      NRS (fun G => hRS G) (fun G k => hTS G k) aLs pLs)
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
      (aLs G) (pLs G) blocks) 56 ((aProj s0 A).runLog G).2 ((vOCR ((aProj s0 A).run G)).runLog G).2)
    (hFn : ∀ G, FnS Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A) fR stpR
      JRootT.anchor JRootT.plan G
      (((aProj s0 A).runLog G).2 ++ ((vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 ((aProj s0 A).run G)).runLog G).2)) :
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
      (fun G k => hTS G k) aLs pLs O'.hroot hS hSi hB hBi hBT G q hq)
    (fun G => ChsJ.repJ_hℓ (stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))) O'.cR O'.cT O'.cA O'.cP _ _ _ _ blocks NRS
      (ChsJ.trI_items _ _ _) (fun _ => ChsJ.trI_items _ _ _)
      (fun k => (ancF_len Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) rmPins_false (le_trans (by norm_num) hL20)
        G k).trans (by rw [RDLn.NRS_eq]; omega))
      (fun k => (plnF_len Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl) (aProj s0 A)
        (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) rmPins_false (le_trans (by norm_num) hL20)
        G k).trans (by rw [RDLn.NRS_eq]; omega)))
    (by rw [hcR, hcT, hcA, hcP]; exact hposN)
    (by
      rw [hcR, hcT, hcA, hcP]
      intro G q hq z hz
      have hold := hrep_SE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
          (aProj s0 A) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
          (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) NRS (Or.inl rfl) (Or.inr rfl)
          (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
          (hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
          (hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
          JRootT.run JRootT.tower JRootT.anchor JRootT.plan hL rfl (by rw [towerDom_len]; omega) rfl
          (by rw [anchorDom_len]; omega) rfl (by rw [planDom_len]; omega) rfl le_rfl le_rfl G
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hold _ (RepJ.repJ_memR _ _ _ _ _ _ _ _ _) z hz
      · obtain ⟨k, hk', hkq⟩ := List.mem_flatMap.mp hq
        have hkb : k < blocks := List.mem_range.mp hk'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkq
        rcases hkq with rfl | rfl | rfl
        · exact hold _ (RepJ.repJ_memT _ _ _ _ _ _ _ _ _ hkb) z hz
        · by_cases h0 : aLs G k = []
          · rw [h0] at hz
            exact hold _ (RepJ.repJ_memA JRootT.run JRootT.tower JRootT.anchor JRootT.plan _ _ (fun _ => [])
              (fun _ => []) blocks hkb) z hz
          · exact logS_lift Lq cfg sJ0 d0 (aProj s0 A) (decOutS Lq cfg) o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom
              planDom G z (ancS_q Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl)
                (aProj s0 A) fR stpR JRootT.anchor JRootT.plan G _ (hFn G) k hkb h0 z hz)
        · by_cases h0 : pLs G k = []
          · rw [h0] at hz
            exact hold _ (RepJ.repJ_memP JRootT.run JRootT.tower JRootT.anchor JRootT.plan _ _ (fun _ => [])
              (fun _ => []) blocks hkb) z hz
          · exact logS_lift Lq cfg sJ0 d0 (aProj s0 A) (decOutS Lq cfg) o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom
              planDom G z (plnS_q Lq cfg sJ0 d0 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inr rfl)
                (aProj s0 A) fR stpR JRootT.anchor JRootT.plan G _ (hFn G) k hkb h0 z hz))

include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH O AT THE PASS'S OWN LISTINGS AT S**: `SWDry3.dry3_badSUV` at `nE = nT := NRS`, the chains'
domains, `chs := chsW (HdisJ.wdB gS gB hiSJ)` and `O := othS2 …`. A definition whose type is the theorem; its binder
list is the punch list. -/
noncomputable def dry5_badSUV :=
  fun hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O' hcR hcT
    hcA hcP hS hSi hB hBi hBT hposN hFn =>
  dry3_badSUV Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 NRS NRS towerDom anchorDom planDom s0 A nI kc hR
    RD RmB msX hL2 e2 qa hWeights hIn hOut dBase rJ tJ rB tB h1 hdom ff hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    (chsW (HdisJ.wdB gS gB hiF)) hgI hgL hgO hgK
    (othS2 (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (hs := hs) (hL := hL) (hL64 := hL64) (h64 := h64) (U := U)
      (sJ0 := sJ0) (d0 := d0) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (kc := kc) (hR := hR) (RD := RD) (RmB := RmB)
      (msX := msX) (hL2 := hL2) (e2 := e2) (qa := qa) (gS := gS) (gB := gB) (O' := O') (hcR := hcR) (hcT := hcT)
      (hcA := hcA) (hcP := hcP) (hS := hS) (hSi := hSi) (hB := hB) (hBi := hBi) (hBT := hBT) (hposN := hposN) (hFn := hFn))

end Final

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RDSe2.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RDSe2.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRepB
