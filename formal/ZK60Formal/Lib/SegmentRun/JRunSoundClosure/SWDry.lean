/-
Profile J v2 (D109), the S bundle's integration dry run, part 2 (the coordinator's session-17 item 1): **this lane's
eight fields of `BundleSG.J7DataTQS` at the FINAL INSTANCE, put into the bundle, and the bundle put into the final
theorem `FinSUV.badSUV_leS`**.

The final instance (rulings in force): `vOC := RDSe2.vOCSE2` (decoder `DecOutS.decOutS`, opening key
`kO := cfg.P₀.blockKey`), the run prover `OpnOutE2.ApSE2 = AsmInst.runP (aProj s0 A) vOCSE2`, `π := piB K`,
`ix := jcIxJ`, `ev := jcsEv`, `X := FinalCSJ2.XfS … (SBX.PreOCS kc)`, `InSat := InSatA`, `OutSat := OutSatVS`, the
families `aF (s?S …) (aProj s0 A)` at `Vi := viDS cfg`, `prt := pDS cfg`, `Ics := icsDS hL20 cfg`, the side allowance
`εS := (sQ3·qa + sF3)·2^-128`; S's window system `Rm := fun _ => false`, `Ks := KsT cfg.key kO`,
`off := offS kO cIn gO`, `Wf := WfS cIn gO kr m2 wB lat` (`cIn := cInS cfg`, `gO := gOS cfg`), `ι := JRootT`,
`st := stT …`, `Wd := HdisJ.wdB gS gB hi` (J7's bounded family).

* **`XwFin`**: the side family `SWXw.XwS` at `XinSdG` / `XoutSdFVG` at `ApSE2` and the per-block pins of
  `SWSdP.hSide_SE2B` (`BatPin` first rungs, `SBVl` later rungs, shared `T := qa + 2^63`, bundle prover
  `P0 := aProj s0 A`);
* **`vdDry`**: a `J7DataTQS` at the final instance from the other lanes' fields `O : SWDryO.J7OthS …` (at S's window
  system and `XwFin`) and this lane's eight fields: `lkIn := lkInG … ApSE2`, `lkOut := lkOutG … ApSE2`, `Xw := XwFin`,
  `hSide := SWSdP.hSide_SE2B`, `hcInLk := WinSGnI.hcInLk_G`, `hcInSd := SWGnI.hcInSd_G`,
  `hcOutLk := SWLkG.hcOutLk_SWG`, `hcOutSd := SWGnW.hcOutSd_SVG`, each at `ApSE2` (`hAl_SE2`, `hAr_SE2`) with its
  window from the stage components `gS .inSd/.inLk/.outSd/.outLk` (`hgI`, `hgL`, `hgO`, `hgK`);
* **`dry_badSUV`**: `FinSUV.badSUV_leS` at `vd := vdDry …` (the final theorem type-checks with this lane's fields);
* item 2 (satisfiability of the covers' remaining premises): **`gSS`**, **`gSS_pins`** (the four stage-component pins
  hold together at `gSS gc`, any census component `gc`), **`pubSatS`** (the deployed public facts at
  `DeployedV2Inst.jDeployedConfigS jZeroRun`); `hcInSd_G`'s and `hcOutLk_SWG`'s other premises are discharged inside
  `vdDry` (`hAl_SE2`, `hAr_SE2`, `HcanS.hcanS`, `offS_key`, `h64cS`, `hopsA_G`, `hsqA_SE`, `isInSd_G`).

Named inputs, none a conclusion: `O` (the other lanes' fields), the stage components' pins `hgI` … `hgK` (the window
lane's choice of `gS`; satisfiable: `gS` is ANY family, take it to be these four windows on those four kinds), the
deployed public facts `hp`, `hPV`, `hVV`, `hEF`, `hPv`, `hd0` (all hold at `DeployedV2Inst.jDeployedConfigS jZeroRun`:
`pubSatS`), `nI ≤ 32`, the widths `hW`, `hW64`, the budget `A.Bounded qa`, `qa < 2^100`, and `badSUV_leS`'s own
inputs (`hCen`, `ff`, `hPb`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C slots/define start `32` and LogUp start `13` meet `hcInSd_G`'s
`s1 < 34`, `s2 ≤ 34` and `hcInLk_G`'s `s2 < 16`, the OUT-C start count `7` meets `6 < n0`; failure control: the start
`34` does not meet `s1 < 34`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDryO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSGnI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSdP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWLkG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinSUV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdisJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry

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

/-- The run key is not the opening key (`BatWX.hkeyS`). -/
theorem hkeyF (sJ : ClsStmt Hdr) : cfg.key ≠ some cfg.P₀.blockKey := BatWX.hkeyS cfg sJ

/-- **THE SIDE FAMILY AT THE FINAL INSTANCE** (`SWSdP.hSide_SE2B`'s). -/
noncomputable def XwFin : JWin5 → (QB Lq → Dig) → Prop :=
  XwS
    (XinSdG Lq hL20 R cfg hhfF hs hL U s0 A ApF nI (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id opsIF)
    (XoutSdFVG Lq hL20 R cfg hhfF hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat
      hW hW64 U sJ0 s0 A ApF 7 (NOS cfg sJ0))
    (xFS (cfg.pubAt sJ0).tags Lq h64 (absOfS Lq cfg hs hL)
      (fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).a.lanes)
      (fun _ => (GfS (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).h.lanes)
      (fun _ => hLaS Lq hL20 _ _) (fun _ => hLhS Lq hL20 _ _)
      (AfS Lq cfg sJ0 d0 o0 (aProj s0 A)) rAS rHS (VfS Lq cfg sJ0 h64 hL20))
    (xLS (cfg.pubAt sJ0).tags Lq h64 (fun _ => laterV2.w2) (fun _ => laterV2.w3) (fun _ => laterV2.w4)
      (fun _ => (hLwS Lq hL20).1) (fun _ => (hLwS Lq hL20).2.1) (fun _ => (hLwS Lq hL20).2.2.1)
      (fun _ => (hLwS Lq hL20).2.2.2) (AfS Lq cfg sJ0 d0 o0 (aProj s0 A)) (fun _ => rWB laterV2)
      (fun _ => r3fB laterV2) (fun _ => rBfB laterV2) (fun _ => rMfB laterV2)
      (fun _ => VB laterV2 (cfg.pubAt sJ0).tags Lq h64 laterV2.w2 laterV2.w3 laterV2.w4
        (hLwS Lq hL20).1 (hLwS Lq hL20).2.1 (hLwS Lq hL20).2.2.1 (hLwS Lq hL20).2.2.2))


/-- **The stage components at the final instance** (item 2's witness for the pins `hgI` … `hgK`): this lane's four
stage windows at `ApSE2`, and any census component `gc` (the census window is the reduction lane's). -/
noncomputable def gSS (gc : Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS) :
    JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS
  | .census => gc
  | .inLk => wInLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) shdP_eI 13 (2 ^ 19)
  | .inSd => wInSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U hbij ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) nI (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
      32 4
  | .outLk => wOutLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U ApF id opsOF (hlS cfg sJ0 + 2) shdP_eO (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1)
      (NOS cfg sJ0) (2 ^ 16)
  | .outSd => wOutSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
      (Or.inl rfl) U hbij ApF id opsOF 7 38 8 (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
      (NOS cfg sJ0) 12

/-- **Item 2: the four stage-component pins of `vdDry` hold together** at `gSS gc` (any census component). -/
theorem gSS_pins (gc : Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS) :
    gSS Lq hL20 R cfg hs hL U hbij sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI gc .inSd
        = wInSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
          (Or.inl rfl) U hbij ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) nI (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
          32 4
      ∧ gSS Lq hL20 R cfg hs hL U hbij sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI gc .inLk
        = wInLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
          (Or.inl rfl) U ApF id (opsIS (MS cfg) (cInS cfg)) (MS cfg) shdP_eI 13 (2 ^ 19)
      ∧ gSS Lq hL20 R cfg hs hL U hbij sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI gc .outSd
        = wOutSdG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
          (Or.inl rfl) U hbij ApF id opsOF 7 38 8 (hlS cfg sJ0 + 2) (hlS cfg sJ0 + 10 - 6890) (hlS cfg sJ0 + 2 + 8)
          (NOS cfg sJ0) 12
      ∧ gSS Lq hL20 R cfg hs hL U hbij sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI gc .outLk
        = wOutLkG Lq hL20 R cfg hs hL cfg.P₀.blockKey (cInS cfg) (gOS cfg) kr m2 wB lat hW hW64
          (Or.inl rfl) U ApF id opsOF (hlS cfg sJ0 + 2) shdP_eO (hlS cfg sJ0 + 3 - 6890) (hlS cfg sJ0 + 2 + 1)
          (NOS cfg sJ0) (2 ^ 16) :=
  ⟨rfl, rfl, rfl, rfl⟩

include hp hU hbij hK hL64 in
/-- **THE RESTATED BUNDLE AT THE FINAL INSTANCE, FROM THE OTHER LANES' FIELDS `O` AND THIS LANE'S EIGHT** (the
integration dry run of `BundleSG.J7DataTQS`). -/
noncomputable def vdDry (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type}
    (b4 : (k : ℕ) → BlkInst4 K Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (qa : ℕ) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    -- the deployed public facts
    (hPV : cfg.P₀.statement.inp.Valid) (hVV : cfg.P₀.statement.inp.V = 131072)
    (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp) (hPv : cfg.P₀.statement.out.Valid)
    (hnI : nI ≤ 32)
    -- the window lane's family and its four stage components
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (lo hi : ℕ → ℕ) (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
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
    -- the other lanes' fields at S's window system and this lane's side family
    (O : J7OthS LC (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4 (InSatA Lq hL20 R cfg hs hL (ZK60.Exec.Block.Join.W16.piB K) s0 A XF)
      (OutSatVS Lq R (ZK60.Exec.Block.Join.W16.piB K) s0 A XF) (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCF
      (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 JRootT (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
      (HdisJ.wdB gS gB hi) lo hi chs
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI)) :
    J7DataTQS LC (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4 (InSatA Lq hL20 R cfg hs hL (ZK60.Exec.Block.Join.W16.piB K) s0 A XF)
      (OutSatVS Lq R (ZK60.Exec.Block.Join.W16.piB K) s0 A XF) (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCF (((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ) where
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
  Wd := HdisJ.wdB gS gB hi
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
  lo := lo
  hi := hi
  hrg := O.hrg
  hround := O.hround
  hstab := O.hstab
  chs := chs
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
  fams := O.fams
  hFm := O.hFm
  hW := O.hW
  h24 := O.h24
  fH := O.fH
  hlp := O.hlp
  lkIn := lkInG Lq hL20 R cfg hs hL U ApF (cInS cfg) (tlWS (gOS cfg) kr m2 wB lat) shdP_eI 13 id opsIF
  lkOut := lkOutG Lq hL20 R cfg hs hL U s0 A ApF (hlS cfg sJ0 + 2) shdP_eO (hlS cfg sJ0 + 2 + 1) id opsOF
  hBr := O.hBr
  hcsIO := O.hcsIO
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
  hcLater := O.hcLater
  hcM := O.hcM
  hcSc := O.hcSc
  hcRel := O.hcRel
  hcLk := O.hcLk
  hcIO := O.hcIO

include hp hU hbij hK hL64 in
/-- **THE FINAL THEOREM AT THE DRY-RUN BUNDLE**: `FinSUV.badSUV_leS` at `vd := vdDry …` (this lane's eight fields at
the final instance, the other lanes' fields `O`), side allowance `(sQ3·qa + sF3)·2^-128`. -/
theorem dry_badSUV (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid)
    (hOut : R.out.Valid) (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type}
    (b4 : (k : ℕ) → BlkInst4 K Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ k < blocks, (jb4Base b4 k).Pb = jcPbJ hR k)
    (qa : ℕ) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hPV : cfg.P₀.statement.inp.Valid) (hVV : cfg.P₀.statement.inp.V = 131072)
    (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp) (hPv : cfg.P₀.statement.out.Valid)
    (hnI : nI ≤ 32)
    (gS : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (gB : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS)
    (lo hi : ℕ → ℕ) (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)))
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
    (O : J7OthS LC (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      jcsEv XF b4 (InSatA Lq hL20 R cfg hs hL (ZK60.Exec.Block.Join.W16.piB K) s0 A XF)
      (OutSatVS Lq R (ZK60.Exec.Block.Join.W16.piB K) s0 A XF) (ZK60.Exec.Block.Join.W16.piB K) jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) qa vOCF
      (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) kr m2 wB lat) hW hW64 JRootT (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain hL cfg.P₀.blockKey h64 (hkeyF R cfg sJ0))
      (stT_hst cfg.key cfg.domain hL cfg.P₀.blockKey h64 hs)
      (HdisJ.wdB gS gB hi) lo hi chs
      (XwFin Lq hL20 R cfg hp hs hL h64 U sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI))
    (hCen : prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U jcsEv XF G)
      ≤ εCenJ qa + (qa : ℝ≥0∞) * uJ)
    (ff : FarFactsS Lq R cfg (icsDS hL20 cfg) hs hL) :
    prH (fun G =>
        (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G
            (A.runLog G).1.1 (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1
              (A.runLog G).1.2))
      ≤ (((qa * (totQ + 4 + 8220 + sQ3) + (totCB 3909225842 + 129218400 + sF3) : ℕ) : ℝ≥0∞)) * uJ :=
  FinSUV.badSUV_leS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL (icsDS hL20 cfg) LC U
    (ZK60.Exec.Block.Join.W16.piB K) jcsEv vOCF s0 A qa hA0 hqa sQ3 sF3 XF b4 hPb
    (vdDry Lq hL20 R cfg hp hs hL hL64 h64 U hU hbij hK sJ0 d0 o0 nE nT dT dA dP s0 A kr m2 wB lat hW hW64 nI kc LC b4
      qa hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB lo hi chs hgI hgL hgO hgK O)
    hCen ff

end Final

/-! ## Item 2: the deployed public facts are satisfiable -/

section Sat

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jZeroRun jZeroRun_inValid jZeroRun_outValid
  jZeroRun_V jDeployedConfigS_embFold)

/-- **The deployed public facts `vdDry` asks hold at the concrete deployed configuration** at the concrete valid run
statement `jZeroRun`: `P₀`'s input is valid with `V = 131,072`, its embedding fold is the input's, its output is
valid (with `SWSdP.hpS_deployed` for `hp`, `hs`, `hL` and `SWSdP.d0S_len` for `hd0`). -/
theorem pubSatS :
    (jDeployedConfigS jZeroRun).P₀.statement.inp.Valid
      ∧ (jDeployedConfigS jZeroRun).P₀.statement.inp.V = 131072
      ∧ (jDeployedConfigS jZeroRun).P₀.embeddingFold = embFoldL (jDeployedConfigS jZeroRun).P₀.statement.inp
      ∧ (jDeployedConfigS jZeroRun).P₀.statement.out.Valid :=
  ⟨jZeroRun_inValid, jZeroRun_V, jDeployedConfigS_embFold jZeroRun, jZeroRun_outValid⟩

end Sat

/-! ## Non-vacuity -/

/-- Premises: the IN-C slots/define start `32` meets `s1 < 34`, the LogUp start `13` meets `s2 ≤ 34` and `s2 < 16`, the
OUT-C count `7` meets `6 < n0`. Failure control: the start `34` does not meet `s1 < 34`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ
  premises x := x.1 < 34 ∧ x.2.1 ≤ 34 ∧ x.2.1 < 16 ∧ 6 < x.2.2
  honestAccepts _ := ¬ ((34 : ℕ) < 34)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((32 : ℕ), (13 : ℕ), (7 : ℕ)), by dsimp only [nonVacuitySpec]; omega, by dsimp only [nonVacuitySpec]; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry
