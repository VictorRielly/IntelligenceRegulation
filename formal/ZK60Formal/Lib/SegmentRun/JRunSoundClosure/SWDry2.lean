/-
Profile J v2 (D109), the S bundle's integration dry run re-run (the coordinator's session-19 item 2), part 3: **the
final theorem `FinSUV.badSUV_leS` at the bundle built through the window-pass route** (`SWVdE.vdSS3wSE2` at the final
pass, the matrix pin discharged by `SWVdE.hX_fin`), with the IO window field from `SWIoE.hcIO_SE2F`, the census term
from the ruled census data `co := SBCz.J7CenOpZ` (`SWCenZ.cenSU_leZ`, the prediction event `PredWR'` inside its one
census guard) and the block computations `b4 := SBLs.b4SSw …` at `P := aProj s0 A`.

* **`toWinF`**: the window-pass bundle `SWVdE.J7WinSE … vOCSE2` at the final instance from the other lanes' fields
  `O : SWDryW.J7OthW …` (S's window system `Rm := fun _ => false`, `KsT`, `offS`, `WfS`, `JRootT`, `stT`,
  `Wd := HdisJ.wdB gS gB hiSJ`, `lo/hi := SBRg.loSJ/hiSJ`, the side family `SWDry.XwFin`, the first rung `fHS`) and
  this lane's eight fields, exactly `SWDry.vdDry`'s (`lkInG`, `lkOutG`, `XwFin`, `hSide_SE2B`, `hcInLk_G`,
  `hcInSd_G`, `hcOutLk_SWG`, `hcOutSd_SVG` at `ApSE2`);
* **`dry2_badSUV`**: `FinSUV.badSUV_leS` at `vd := SWVdF.vdFin … (toWinF …) hcLater hcM hcSc hcRel hcLk hcIO` with
  `hcIO := SWIoE.hcIO_SE2F …` (its extra `FreshHitQ` / `NoCollL` hypotheses unused) and `hCen := SWCenZ.cenSU_leZ …
  co`. It is a definition whose type is the theorem (the binder types of the five other window fields and of
  `hcIO_SE2F`'s inputs are those the application fixes); its binder list is the final theorem's punch list.

Named inputs, none a conclusion: the other lanes' fields `O` (incl. J7's `hcFirst`), the five other window fields
(J7b / J7), `hcIO_SE2F`'s window inputs (J7's `BatIo.hwIO_BJ`, `hok`, the offsets), the census data `co` (J7b; its
`hFCen` is being restated after FINDING J7b-hd1), the stage pins `hgI` … `hgK`, the deployed public facts (satisfiable:
`SWDry.pubSatS`, `SWVdF.statSatF`), `1 ≤ qa < 2^100`, `A.Bounded qa`, `ff`. Discharged here: `hPb` (`rfl` at
`b4SSw`), `hcIO_SE2F`'s `hX` (`SWVdE.hX_fin`), `hRw`, `hk'` (`KsT`'s left disjunct).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWCenZ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDryW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWVdF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWCenZ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry2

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

include hp hU hbij hK hL64 in
/-- **THE WINDOW-PASS BUNDLE AT THE FINAL INSTANCE, FROM THE OTHER LANES' FIELDS `O` AND THIS LANE'S EIGHT.** -/
noncomputable def toWinF (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa)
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
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI) (fHS cfg sJ0)) :
    WinF where
  hU := O.hU
  bV := O.bV
  hv := O.hv
  Rm := fun _ => false
  Ks := KsT cfg.key cfg.P₀.blockKey
  off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)
  Wf := WfS (cInS cfg) (gOS cfg) kr m2 wB lat
  hWf := hW
  hW64 := hW64
  ι := JRootT
  st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64
  hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0)
  hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs
  Wd := HdisJ.wdB gS gB hiF
  chs := chs
  cR := O.cR
  cT := O.cT
  cA := O.cA
  cP := O.cP
  hRT := O.hRT
  hAR := O.hAR
  hAT := O.hAT
  hPR := O.hPR
  hPT := O.hPT
  hroot := O.hroot
  he := O.he
  hdis := O.hdis
  iP := O.iP
  iA := O.iA
  f := O.f
  lbl := O.lbl
  hround := O.hround
  hstab := O.hstab
  hwin := O.hwin
  ℓ := O.ℓ
  hℓ := O.hℓ
  nV := O.nV
  hnV := O.hnV
  hA := O.hA
  hV := O.hV
  hR_hd := O.hR_hd
  hT_hd := O.hT_hd
  hA_hd := O.hA_hd
  hP_hd := O.hP_hd
  hpfx := O.hpfx
  hℓr := O.hℓr
  hposN := O.hposN
  hrep := O.hrep
  eFst := O.eFst
  eLat := O.eLat
  heFst := O.heFst
  heLat := O.heLat
  bR := O.bR
  hRw := O.hRw
  hRbud := O.hRbud
  hTwF := O.hTwF
  hTwL := O.hTwL
  hcovL := O.hcovL
  lkIn := lkInG Lq hL20 R cfg hs hL U ApF (cInS cfg) (tlWS (gOS cfg) kr m2 wB lat) shdP_eI 13 id opsIF
  lkOut := lkOutG Lq hL20 R cfg hs hL U s0 A ApF (hlS cfg sJ0 + 2) shdP_eO (hlS cfg sJ0 + 2 + 1) id opsOF
  Xw := XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI
  hSide := hSide_SE2B (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL) (hL64 := hL64) (U := U)
    (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := d0) (o0 := o0) (nE := nE) (nT := nT) (dT := dT)
    (dA := dA) (dP := dP) (s0 := s0) (A := A) (kr := kr) (m2 := m2) (wB := wB) (lat := lat) (hW := hW)
    (hW64 := hW64) (nI := nI) (h64 := h64) (P0 := aProj s0 A) hp hd0 qa hqa hA0 (aProj_bounded s0 hA0)
  hcInLk := fun G _ _ _ hlk => Or.inl ((evWin_bndW _ _ _ _ _ _ _ _).mpr
    (hcInLk_G (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL) (hL64 := hL64) (U := U)
      (Ap := ApF) (Ks := KsT cfg.key cfg.P₀.blockKey) (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs) (hk := Or.inl rfl)
      (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (hoff := offS_key (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) cfg.key (hkeyF R cfg sJ0))
      (cIn := cInS cfg) (tl := tlWS (gOS cfg) kr m2 wB lat) (hW := hW) (hW64 := hW64) (eI := shdP_eI) (s2 := 13)
      (emax := 2 ^ 19) (hs2 := by norm_num) (f := id) (ops := opsIF) (w := (.inl .inLk : JWin5))
      (hwl := isInLk_G (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL)
        (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) (kr := kr) (m2 := m2) (wB := wB) (lat := lat)
        (hW := hW) (hW64 := hW64) (hk := Or.inl rfl) (U := U) (Ap := ApF) (f := id)
        (ops := opsIS (MS cfg) (cInS cfg)) h64 (MS cfg) shdP_eI 13 (2 ^ 19) gS gB hgL)
      (chs := chs) G hlk))
  hcInSd := fun G hacc _ _ hcen hIn hlk => Or.imp (fun h => (evWin_bndW _ _ _ _ _ _ _ _).mpr h) id
    (SWGnI.hcInSd_G (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hhf := hhfF) (hs := hs) (hL := hL)
      (hL64 := hL64) (U := U) (hbij := hbij) (hU := hU) (sJ0 := sJ0) (decOut := decOutS Lq cfg) (d0 := d0)
      (o0 := o0) (kc := kc) (s0 := s0) (A := A) (Ap := ApF)
      (hAl := hAl_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A)
      (hPV := hPV) (hVV := hVV) (hEF := hEF)
      (hcan := fun s G r b x y h => (HcanS.hcanS Lq cfg s G r b x y h).1)
      (n0 := nI) (rH := (icsDS hL20 cfg sJ0).pH.rows) (S := (pDS cfg).S) (eI := shdP_eI) (hn0 := hnI)
      (Ks := KsT cfg.key cfg.P₀.blockKey) (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (hinj := stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (hst := stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs) (hk := Or.inl rfl)
      (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (hoff := offS_key (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) cfg.key (hkeyF R cfg sJ0))
      (cIn := cInS cfg) (tl := tlWS (gOS cfg) kr m2 wB lat) (h64c := by have := h64cS cfg; omega)
      (hW := hW) (hW64 := hW64) (s1 := 32) (s2 := 13) (emax := 4) (hs1 := by norm_num) (h2 := by norm_num)
      (f := id) (ops := opsIF) (w := (.inl .inSd : JWin5))
      (hwd := isInSd_G (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hs := hs) (hL := hL)
        (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) (kr := kr) (m2 := m2) (wB := wB) (lat := lat)
        (hW := hW) (hW64 := hW64) (hk := Or.inl rfl) (U := U) (hbij := hbij) (Ap := ApF) (f := id)
        (ops := opsIS (MS cfg) (cInS cfg)) h64 (MS cfg) nI (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S 32 4 gS gB hgI)
      (chs := chs)
      (hopsA := fun G T => SWGnI.hopsA_G (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hhf := hhfF) sJ0
        (decOutS Lq cfg) d0 o0 nE s0 A ApF (hAr_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP
          s0 A) cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64 (Or.inl rfl) (MS cfg) (MS cfg) hL64
        (hkeyF R cfg sJ0) (by have := h64cS cfg; omega) (Nat.le_add_right _ _) rfl le_rfl G T)
      (hsqA := fun G => SWOpsI.hsqA_SE Lq R cfg cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64 (Or.inl rfl)
        (MS cfg) (MS cfg) _)
      G hacc hcen hIn hlk)
  hcOutLk := fun G hacc _ _ hlk => Or.inl ((evWin_bndW _ _ _ _ _ _ _ _).mpr
    (SWLkG.hcOutLk_SWG (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hhf := hhfF) (hs := hs) (hL := hL)
      (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) (kr := kr) (m2 := m2) (wB := wB) (lat := lat)
      (hW := hW) (hW64 := hW64) (U := U) (sJ0 := sJ0) (d0 := d0) (o0 := o0) (nE := nE) (s0 := s0) (A := A)
      (Ap := ApF) hL64 h64 (hkeyF R cfg sJ0)
      (hAr_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) hd0 rfl le_rfl (h64cS cfg)
      shdP_eO (2 ^ 16) gS gB hgK chs G hacc hlk))
  hcOutSd := fun G hacc _ _ hcen hO hlk => Or.imp (fun h => (evWin_bndW _ _ _ _ _ _ _ _).mpr h) id
    (SWGnW.hcOutSd_SVG (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hhf := hhfF) (hs := hs) (hL := hL)
      (kO := cfg.P₀.blockKey) (cIn := cInS cfg) (gO := gOS cfg) (kr := kr) (m2 := m2) (wB := wB) (lat := lat)
      (hW := hW) (hW64 := hW64) (U := U) (hbij := hbij) (hU := hU) (sJ0 := sJ0) (d0 := d0) (o0 := o0) (nE := nE)
      (kc := kc) (s0 := s0) (A := A) (Ap := ApF) hL64 h64 (hkeyF R cfg sJ0)
      (hAl_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A)
      (hAr_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A) hPv hd0 rfl le_rfl
      (h64cS cfg) 7 shdP_eO 12 (by norm_num) (by omega) gS gB hgO chs G hacc hcen hO hlk)
  hcFirst := O.hcFirst


include hp hU hbij hK hL64 in
open Classical in
/-- **THE FINAL THEOREM AT THE WINDOW-PASS BUNDLE** (the dry-run re-run): `FinSUV.badSUV_leS` at
`vd := vdFin … (toWinF …) hcLater hcM hcSc hcRel hcLk hcIO` with `hcIO` from `SWIoE.hcIO_SE2F` and the census term
from the census data `co : SBCz.J7CenOpZ …` (`SWCenZ.cenSU_leZ`). A definition whose type is the theorem: the binders
after `ff` (the census data, the five other window fields, `hcIO_SE2F`'s window inputs) have the types the application
fixes. -/
noncomputable def dry2_badSUV (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid)
    (hOut : R.out.Valid) (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (h1 : 1 ≤ qa)
    (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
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
  fun co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio hlin o Zh sH eI sk εmax hoff hWr hw hok =>
  FinSUV.badSUV_leS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL (icsDS hL20 cfg) (laterChainR lrV2) U
    (ZK60.Exec.Block.Join.W16.piB K) jcsEv vOCF s0 A qa hA0 hqa sQ3 sF3 XF b4F (fun _ _ => rfl)
    (vdFin (Lq := Lq) (hL20 := hL20) (cfg := cfg) (hhf := hhfF) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := d0)
      (o0 := o0) (U := U) (hs := hs) (hL := hL) (InSat := InF) (OutSat := OutF) (qa := qa) (εS := εF) (hR := hR)
      (RD := RD) (Rm := RmB) (msX := msX) (h64 := h64) (hL2 := hL2) (e2 := e2) (s0 := s0) (A := A) (nE := nE)
      (kO := cfg.P₀.blockKey) (nT := nT) (dT := dT) (dA := dA) (dP := dP) (kc := kc)
      (toWinF Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI kc hR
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
        (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI) k G hacc hev))
    (cenSU_leZ Lq hL20 R cfg U hbij hU hdom (PreOCS Lq cfg kc) s0 A qa hA0 hqa h1 co) ff

end Final

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWCenZ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWCenZ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry2
