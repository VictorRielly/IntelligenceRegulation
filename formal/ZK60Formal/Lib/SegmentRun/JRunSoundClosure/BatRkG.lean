/-
D108, the S bundle's window system (the J7 instance lane): **the run-kind facts of the final family, generic in the
head start and in the block family** (the ruling on FINDING red-sH2, option (a)). `BatOkS.hBok_S`, `BatDisS.hgr_S`
and `BatRwS.hBe_S` never read the start `sH` (the windows' guards, ranges and potentials do not depend on it), so they
hold at every start, hence at every block family kind-wise equal to the single-start family.

* **`hBok_Sh sH`**, **`hBok_SG`**: every block kind of `gBF .. sH ..` (any start), resp. of `gB gT` (kind-wise at
  starts `sHK`, `hkw`), is `WinOK` at `WdBlkJ.εRunJ` / `nRunJ`, the tower kinds as given;
* **`hgr_Sh sH`**, **`hgr_SG`**: every run-root block kind reads chains inside block `k`'s span `[loSJ k, hiSJ k)`;
* **`hBe_Sh sH`**, **`hBe_SG`**: every run-root block kind is within `bRJ 267 666`.

In particular the `M` and `Lk` windows at the per-kind starts `SBShF.sHM` / `sHL` meet the same `WinOK`, span and
replay facts as at `sHS`: no fact here needs those windows to be empty. Named premises: those of the three source
lemmas and `hkw` (satisfiable: `rfl` at `BatGTG.gBK`). None carries a conclusion. No probability bound; the caps are
`ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s (the fuel covers the last block; one lower fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatDisS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRwS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRkG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ (potSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot ePot_one ePot_mono ePot_wdB hRw_of_ePot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ budNC potSk_sqSk sum_scEps sqND_defSx rel_nd)
open ZK60.Lib.SegmentRun.J100.Rest100 (scEps_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wDef defSx capM_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatMS (wMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatIo (wIO1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4 (ioSq4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS)

section SBatOkS

open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- **At every start `sH`**: Every block kind of `gBF .. gT` is `WinOK`** at `εRunJ` / `nRunJ`, the tower kinds as given (module header). -/
theorem hBok_Sh (sH : Fin blocks → ℕ) (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
      (QB Lq) Dig OutS) (εT : JBW8 → ℝ≥0∞) (nT : Fin blocks → JBW8 → ℕ)
    (hTf : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .first) (εT .first) (nT k .first) ())
    (hTb : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .bind) (εT .bind) (nT k .bind) ())
    (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .later) (εT .later) (nT k .later) ()) :
    ∀ k j, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) sH
        (RedHk.eIS cfg sJ0) gT k j)
      (WdBlkJ.εRunJ (K := K) (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) εT j)
      (WdBlkJ.nRunJ (RedHk.eIS cfg sJ0 k) (nT k) j) () := by
  intro k j
  have hkF : 0 < (jpS cfg sJ0 k.1).P.nFunctionals := by
    rw [BatRwS.jpS_nFun R cfg sJ0 k.1]
    norm_num
  have hjpos : 9 < hdrLenS cfg sJ0 k.1 := by
    unfold hdrLenS
    omega
  refine BatMS.gRunSM_ok (U := U) (hbij := hbij) (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hc := ?_) (hoff := ?_) (hkF := ?_) (hjpos := ?_) (hdm := ?_)
    (hdegS := ?_) (hdgS := ?_) (hIO := ?_) (hTf := ?_) (hTb := ?_) (hTl := ?_) ..
  · rfl
  · rfl
  · exact hkF
  · exact hjpos
  · exact hdm_S R cfg sJ0 k.1
  · exact BatWd.DSF_hdeg _ _ _ _ _ _ _ _ _
  · exact BatWd.DSF_dg _ _ _ _ _ _ _ _ _
  · exact BatIo.wIOS_ok (hbij := hbij) (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (hinj := stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (hst := stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (hc := rfl) (hoff := fun _ => rfl) (k := k) ..
  · exact hTf k
  · exact hTb k
  · exact hTl k

variable (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
    Dig SBHBr.OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig SBHBr.OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hkw in
/-- **Every block kind of `gB gT` is `WinOK`** at `εRunJ` / `nRunJ`, for every block family kind-wise equal to `gBF` at starts `sHK` (`hkw`), the tower kinds as given. -/
theorem hBok_SG (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
      (QB Lq) Dig OutS) (εT : JBW8 → ℝ≥0∞) (nT : Fin blocks → JBW8 → ℕ)
    (hTf : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .first) (εT .first) (nT k .first) ())
    (hTb : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .bind) (εT .bind) (nT k .bind) ())
    (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .later) (εT .later) (nT k .later) ()) :
    ∀ k j, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (gB gT k j)
      (WdBlkJ.εRunJ (K := K) (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) εT j)
      (WdBlkJ.nRunJ (RedHk.eIS cfg sJ0 k) (nT k) j) () := by
  intro k j
  rw [hkw]
  exact hBok_Sh Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (sHK j) gT εT nT hTf hTb hTl k j

end SBatOkS

section SBatDisS

open ZK60.Lib.SegmentRun.JRunSoundClosure.BatDisS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

/-- **At every start `sH`**: Every run-root block kind reads chains inside its block's span** (any tower family `gT`). -/
theorem hgr_Sh (sH : Fin blocks → ℕ) (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS) :
    ∀ (k : Fin blocks) (j : JBW8) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
      onT j = false → j ≠ .bind →
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) sH
        (RedHk.eIS cfg sJ0) gT k j).inW () its →
      SBRg.loSJ Lq hL20 cfg hhf sJ0 k.1 ≤ its.length ∧ its.length < SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 := by
  intro k j its hj hb hin
  have hl : SBRg.loSJ Lq hL20 cfg hhf sJ0 k.1 = hdrLenS cfg sJ0 k.1 := SBRg.loSJ_eq Lq hL20 cfg hhf sJ0 k.1
  have he : RedHk.eIS cfg sJ0 k ≤ SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 := RedHk.eIS_le cfg sJ0 hL20 hhf k
  have hd : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen = hdrLenS cfg sJ0 k.1 := rfl
  cases j with
  | first => exact absurd hj (by decide)
  | later => exact absurd hj (by decide)
  | bind => exact absurd rfl hb
  | m =>
    have h : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen + 8 ≤ its.length
        ∧ its.length < RedHk.eIS cfg sJ0 k := hin
    omega
  | lk =>
    have h : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posA + 1 ≤ its.length
        ∧ its.length < RedHk.eIS cfg sJ0 k := hin
    omega
  | sc =>
    have h : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1 ≤ its.length
        ∧ its.length < RedHk.eIS cfg sJ0 k := hin
    omega
  | rel =>
    have h : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1 ≤ its.length
        ∧ its.length < RedHk.eIS cfg sJ0 k := hin
    omega
  | io =>
    have h : (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ0 k.1).srcA (jpS cfg sJ0 k.1).srcH).posH + 1 ≤ its.length
        ∧ its.length < RedHk.eIS cfg sJ0 k := hin
    omega

variable (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
    Dig SBHBr.OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig SBHBr.OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hkw in
/-- **Every run-root block kind of `gB gT` reads chains inside its block's span**, for every block family kind-wise equal to `gBF` at starts `sHK` (`hkw`). -/
theorem hgr_SG (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS) :
    ∀ (k : Fin blocks) (j : JBW8) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
      onT j = false → j ≠ .bind →
      (gB gT k j).inW () its →
      SBRg.loSJ Lq hL20 cfg hhf sJ0 k.1 ≤ its.length ∧ its.length < SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 := by
  intro k j its hj hb hin
  rw [hkw] at hin
  exact hgr_Sh Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR hhf (sHK j) gT k j its hj hb hin

end SBatDisS

section SBatRwS

open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRwS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- **At every start `sH`**: Every run-root block kind of `gBF .. gT` is within `bRJ 267 666`**, for any tower family `gT` whose `.first`
and `.later` windows are off the run root and whose bind window is within `2·uJ`. -/
theorem hBe_Sh (sH : Fin blocks → ℕ) (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS)
    (hTf : ∀ k, (gT k .first).root () ≠ JRootT.run) (hTl : ∀ k, (gT k .later).root () ≠ JRootT.run)
    (hTb : ∀ k, EPot (gT k .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ)) :
    ∀ k j, (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) sH
        (RedHk.eIS cfg sJ0) gT k j).root () = JRootT.run →
      EPot (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) sH
        (RedHk.eIS cfg sJ0) gT k j) () (bRJ 267 666 (.inr (k, j))) := by
  intro k j hr
  cases j with
  | first => exact absurd hr (hTf k)
  | later => exact absurd hr (hTl k)
  | bind => exact hTb k
  | m => exact ePot_wMS (hK := hK) (hnF := jpS_nFun R cfg sJ0 k.1) (hS := rfl) ..
  | lk => exact RwJ.ePot_wLk ..
  | sc => exact RwJ.ePot_wSc (hsl := QCntS.jpS_slots cfg sJ0 k.1) ..
  | rel =>
    refine ePot_wDefS (hks := ?_) (hdg := ?_) (hdr := QCntS.jpS_draws cfg sJ0 k.1) ..
    · exact fun i => hks_DSF ..
    · exact fun i k' => hdg_DSF ..
  | io =>
    refine ePot_mono (ePot_wIO1 ..) (le_of_eq (congrArg scEps ?_))
    exact sqND_ioSq4 (hdr := QCntS.jpS_draws cfg sJ0 k.1) ..

variable (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
    Dig SBHBr.OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig SBHBr.OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hkw in
/-- **Every run-root block kind of `gB gT` is within `bRJ 267 666`**, for every block family kind-wise equal to `gBF` at starts `sHK` (`hkw`). -/
theorem hBe_SG (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS)
    (hTf : ∀ k, (gT k .first).root () ≠ JRootT.run) (hTl : ∀ k, (gT k .later).root () ≠ JRootT.run)
    (hTb : ∀ k, EPot (gT k .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ)) :
    ∀ k j, (gB gT k j).root () = JRootT.run →
      EPot (gB gT k j) () (bRJ 267 666 (.inr (k, j))) := by
  intro k j hr
  rw [hkw] at hr ⊢
  exact hBe_Sh Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (sHK j) gT hTf hTl hTb k j hr

end SBatRwS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRkG
