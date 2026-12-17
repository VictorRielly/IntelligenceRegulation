/-
Profile J v2 (D109), the reduction lane: **the final knowledge-soundness theorem at SUV with the four block window
fields `hcMF`, `hcScF`, `hcRelF`, `hcLkF` discharged** at the per-kind block family (`ks12`, `ksSUV12`).

* **`ks12`** / **`ksSUV12`**: `SBKlP.ksJ7WPL` (the window lane's O / `hB` / `hBi`, the census lane's `.later` items
  and `hcLaterF` from the block facts provider `hF`) with, for every `(qa, A)` (`1 ≤ qa < 2^100`, `A.Bounded qa`), at
  the window family `wdB gSF (gBKS A gT) hiSJ`, `gT := BatHcG.gTLG .. csLB skLB (gBKS A)`, its listing `chsW`, the
  forest starts `stT`, the final pass `vOCSE2` and the window prover `ApSE2 = runP (aProj s0 A) vOCSE2`:
  - `hcMF := SBMhK.hcM_SE2H` with `hw := RedGk.hwM_K .. rfl` (`M` at its own head start `SBShF.sHM`), the side slot
    `hXw := RedXm.XwM_m` (the field's side family is `XwM XwFin (RedCm.xMS ..)`), `hmsX` by `rfl`, `hr := RedCm.hrS`;
  - `hcLkF := SBLkH.hcLk_SE2H` with `hw := RedGk.hwLk_K .. rfl` (`Lk` at `SBShF.sHL`), the role data's `hρA` / `hVA`
    (`BatRS.jcRJS_hρA` at `kr = 7`, `BatRS.jcRJS_hVA`);
  - `hcScF := SBFfS.hcSc_SE` with `hw := RedGk.hwSc_K .. rfl` (at `RedHk.sHS`), `hrun` / `hlog` (`SWIoE.hrun_SE2` /
    `hlog_SE2`: the window prover's log EXTENDS block `k`'s, a prefix fact), the guard `hok := RedHk.hokS`, `hlin`
    (`SBPo3.hlinS`);
  - `hcRelF := SBFfS.hcRel_SE` with `hw := RedGk.hwRel_K .. rfl`, `hrun` / `hlog` (`SBMfS.hrunM_SE2` / `hlogM_SE2`),
    `hok := RedHk.hokS`, `hρA` / `hVA`, `hlin`.
  The fields' antecedents `¬ FreshHitQ` / `NoCollL` on the window run are not used by these producers (each concludes
  from `RunAcc` and the block event alone), so no binder over them remains.
  Remaining binders: the public premises and the block facts provider `hF` (the census lane's, a named input).

No premise carries a conclusion. No new probability bound: `RedCm`'s per-adversary bound
`(52,347,025·qa + 7,461,525,369)·2^-128 ≤ εJ_d111 qa`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBKlP`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKlP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMhK
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLkH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedK11
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedK12

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK keyBytes WTerm Shp)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (evLaterG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS hLwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm (LaterFactsESG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF (G0S JkS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (budB)

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV WITH THE FOUR BLOCK WINDOW FIELDS DISCHARGED** (module header).
A definition whose type is the theorem; its binder list is the punch list. -/
noncomputable def ks12 :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio hF =>
  SBKlP.ksJ7WPL Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR hdom hWeights hIn hOut dBase
    rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio hF
    -- hcMF
    (fun _ A _ _ _ k G hacc _ _ hev =>
      SBMhK.hcM_SE2H (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) (ev := jcsEv) (rE := fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (QE := fun _ => QES)
        (XE4 := XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (ioIn := cfg.P₀.ioIn) (ioOut := cfg.P₀.ioOut)
        (hU := hU) (hbij := hbij) (hL20 := hL20) (hL64 := hL64) (hr := RedCm.hrS Lq hL20) (hhf := (hhf_of_pinS cfg.hw hp hL20))
        (hs := (hs_of_domS hdom)) (hL := (hL_of_domS hdom hL20)) (hd0 := SBHs2.d0F_hd0 b0) (h0 := h0) (hmsX := fun _ _ _ _ => rfl)
        (st := (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)) (hinj := (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))) (hst := (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
        (hw := RedGk.hwM_K (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (h64 := h64) (U := U) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := (SBHs2.d0F b0)) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (hR := hR) (hdom := hdom) (gB := (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)) (sHK := RedGk.sHKS cfg sJ0) (hkw := fun _ _ _ => rfl) (hsM := rfl) (gT := (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))))
        (hXw := fun k' G' h => RedXm.XwM_m _
          (RedCm.xMS Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) h64 (b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))
            hR (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn
            cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)) k' G' h) (Wd := _) (chs := _) (Xw := _) k G hacc hev)
    -- hcScF
    (fun _ A _ _ _ k G hacc _ _ hev =>
      SBFfS.hcSc_SE (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (P := aProj s0 A) (hU := hU) (hbij := hbij) (hL20 := hL20) (hL64 := hL64) (hhf := (hhf_of_pinS cfg.hw hp hL20))
        (hs := (hs_of_domS hdom)) (hL := (hL_of_domS hdom hL20)) (hd0 := SBHs2.d0F_hd0 b0) (h0 := h0) (hio := hio)
        (hlin := SBPo3.hlinS U cfg.P₀.stageTag Lq h64) (Rw := fun _ => false) (hRw := fun _ => rfl)
        (Ks := KsT cfg.key cfg.P₀.blockKey) (st := (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)) (hinj := (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))) (hst := (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))) (hk' := Or.inl rfl)
        (off := (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) (Wf := (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))) (hW := (SWDry3.hW_S (cInS cfg) (gOS cfg))) (hW64 := (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
        (Ap := OpnOutE2.ApSE2 Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
          s0 A)
        (o := RedGs.oS cfg) (Zh := RedHk.ZhS cfg) (sH := RedHk.sHS cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (fk := fun k' => SBInst.fOutT o0 k'.1) (hoff := RedGs.hoffS cfg) (hWr := RedGs.hWrS cfg sJ0)
        (hw := RedGk.hwSc_K (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (h64 := h64) (U := U) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := (SBHs2.d0F b0)) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (hR := hR) (hdom := hdom) (gB := (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)) (sHK := RedGk.sHKS cfg sJ0) (hkw := fun _ _ _ => rfl) (hsSc := rfl) (gT := (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))))
        (hrun := fun k' G' => SWIoE.hrun_SE2 (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) k'.1 G')
        (hlog := fun k' G' => SWIoE.hlog_SE2 (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) k'.1 G')
        (hok := fun k' G' hg hsh hnr => RedHk.hokS Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom s0 A hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k' G' hg hsh hnr)
        (Wd := _) (chs := _) (sk := _) (εmax := _) (Xw := _) k G hacc hev)
    -- hcRelF
    (fun _ A _ _ _ k G hacc _ _ hev =>
      SBFfS.hcRel_SE (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (P := aProj s0 A) (ev := jcsEv) (rE := fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
        (QE := fun _ => QES) (XE4 := XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
        (hU := hU) (hbij := hbij) (hcard := RedGs.hcardS hK) (hL20 := hL20) (hL64 := hL64) (hhf := (hhf_of_pinS cfg.hw hp hL20))
        (hs := (hs_of_domS hdom)) (hL := (hL_of_domS hdom hL20)) (hd0 := SBHs2.d0F_hd0 b0) (h0 := h0)
        (hρA := BatRS.jcRJS_hρA (cfg.pubAt sJ0).tags Lq h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256 le_rfl)
        (hVA := BatRS.jcRJS_hVA (cfg.pubAt sJ0).tags Lq h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256)
        (hlin := SBPo3.hlinS U cfg.P₀.stageTag Lq h64) (Rw := fun _ => false) (hRw := fun _ => rfl)
        (Ks := KsT cfg.key cfg.P₀.blockKey) (st := (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)) (hinj := (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))) (hst := (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))) (hk' := Or.inl rfl)
        (off := (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) (Wf := (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))) (hW := (SWDry3.hW_S (cInS cfg) (gOS cfg))) (hW64 := (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
        (Ap := OpnOutE2.ApSE2 Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom planDom
          s0 A)
        (o := RedGs.oS cfg) (Zh := RedHk.ZhS cfg) (sH := RedHk.sHS cfg sJ0) (eI := RedHk.eIS cfg sJ0)
        (fk := fun k' => SBInst.fOutT o0 k'.1) (hoff := RedGs.hoffS cfg) (hWr := RedGs.hWrS cfg sJ0)
        (hw := RedGk.hwRel_K (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (h64 := h64) (U := U) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := (SBHs2.d0F b0)) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (hR := hR) (hdom := hdom) (gB := (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)) (sHK := RedGk.sHKS cfg sJ0) (hkw := fun _ _ _ => rfl) (hsRel := rfl) (gT := (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))))
        (hrun := fun k' G' => SBMfS.hrunM_SE2 (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) (ev := jcsEv) (rE := fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (QE := fun _ => QES) (XE4 := XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (ioIn := cfg.P₀.ioIn) (ioOut := cfg.P₀.ioOut) k'.1 G')
        (hlog := fun k' G' => SBMfS.hlogM_SE2 (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) (ev := jcsEv) (rE := fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (QE := fun _ => QES) (XE4 := XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (ioIn := cfg.P₀.ioIn) (ioOut := cfg.P₀.ioOut) k'.1 G')
        (hok := fun k' G' hg hsh hnr => RedHk.hokS Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom s0 A hL20 hL64 (SBHs2.d0F_hd0 b0) h0 k' G' hg hsh hnr)
        (Wd := _) (chs := _) (sk := _) (εmax := _) (Xw := _) k G hacc hev)
    -- hcLkF
    (fun _ A _ _ _ k G hacc _ _ hev hnh =>
      SBLkH.hcLk_SE2H (Lq := Lq) (cfg := cfg) (sJ := sJ0) (decOut := decOutS Lq cfg) (d0 := (SBHs2.d0F b0)) (o0 := o0) (U := U) (xJ := (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))) (hR := hR) (RD := (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64)) (Rm := (SBPo3.RmS U cfg.P₀.stageTag Lq h64)) (msX := (SBFm.msXS U cfg.P₀.stageTag Lq h64)) (h64 := h64) (hL2 := RedPn.hL2S hL20) (e2 := RedPn.e2S) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS) (dT := towerDom) (dA := anchorDom) (dP := planDom) (s0 := s0) (A := A) (ev := jcsEv) (rE := fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (QE := fun _ => QES)
        (XE4 := XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
        (hU := hU) (hcard := RedGs.hcardS hK) (hL20 := hL20) (hL64 := hL64) (hhf := (hhf_of_pinS cfg.hw hp hL20))
        (hs := (hs_of_domS hdom)) (hL := (hL_of_domS hdom hL20)) (hd0 := SBHs2.d0F_hd0 b0) (h0 := h0)
        (hρA := BatRS.jcRJS_hρA (cfg.pubAt sJ0).tags Lq h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256 le_rfl)
        (hVA := BatRS.jcRJS_hVA (cfg.pubAt sJ0).tags Lq h64 21 21 42 (fun j => (j : ℕ)) 7 76 524150 256)
        (st := (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)) (hinj := (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))) (hst := (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
        (hw := RedGk.hwLk_K (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (h64 := h64) (U := U) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (d0 := (SBHs2.d0F b0)) (o0 := o0) (s0 := s0) (A := A) (nI := nI) (hR := hR) (hdom := hdom) (gB := (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A)) (sHK := RedGk.sHKS cfg sJ0) (hkw := fun _ _ _ => rfl) (hsL := rfl) (gT := (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR nI (SBKr.csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (SBKr.skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) (RedK11.gBKS Lq hL20 R cfg h64 U hbij hK sJ0 b0 o0 s0 hR hdom A))))
        (Wd := _) (chs := _) (sk := _) (εmax := _) (Xw := _) k G hacc hev hnh)

end Final

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV WITH THE FOUR BLOCK WINDOW FIELDS DISCHARGED** (the statement of
`ks12`). -/
theorem ksSUV12 : type_of% @ks12 := @ks12

/-! ## Non-vacuity -/

/-- `SBKlP`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBKlP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBKlP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedK12
