/-
D108, the S bundle's window system (the J7 instance lane): **the final family's components are `WinOK`** at S's
forest and S's step rule (the PIN `7 / 69 / 551`, `rsLat laterV2`), the inputs of `BatWS.wdS_ok`.

* **`fSF`**, **`stpSF`**: S's forest (roots `JRootT`, starts `stT`, keys `KsT cfg.key P₀.blockKey`) and steps;
* **`nSS`**, **`hSok_S`**: every stage component of `RedGs.gSF` is `WinOK` at `GsJ.εSJ s` (census `0`, IN-C LogUp
  `scEps 2^19`, IN-C slots and defines `2·scEps 4`, OUT-C LogUp `scEps 2^16`, OUT-C slots and defines `2·scEps 12`),
  heads bounds `MS` (IN-C) / `NOS` (OUT-C): `WdStgJ.wCen_ok`, `WinSGnI.wInLkG_ok` / `wInSdG_ok` (define runs'
  round condition `WinSRb.hRI_S`), `WinSGnO.wOutLkG_ok` / `wOutSdG_okR`;
* **`hdm_S`** (S's slot degrees at most `5`), **`hBok_S`**: every run-root block kind of `gBF .. gT` is `WinOK` at
  `WdBlkJ.εRunJ` / `nRunJ` (`BatMS.gRunSM_ok`: `M` at the salted extractor, `Rel` at `SBFrR.DSF` with
  `BatWd.DSF_hdeg` / `DSF_dg`, `IO` by `BatIo.wIOS_ok`), for ANY tower family `gT` whose three tower kinds are
  `WinOK` (given);
* **`hBcap_S`**: those caps are within `εJ` (`WdBlkJ.gRunJ_cap`; the tower caps as given).

Named premises (none carries a conclusion): the public pins `hU` (`U² = 7`), `hVV` (`V = 131072`), `hnI`
(`nI ≤ 32`); the tower kinds' `WinOK`. No probability bound; the caps are `ConstJ.εJ`'s, the constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWS`'s (the census family meets `wdS_ok`'s premises; failure
control: a cap-`1` census component misses the cap premise).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatDisS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSRb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSGnO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GsJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS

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

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- **S's forest** (`O`'s). -/
noncomputable abbrev fSF : ChainEncF JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig :=
  forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
    (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))

/-- **S's steps** at the PIN (`O`'s). -/
noncomputable abbrev stpSF : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg))

/-- S's stage components' heads bounds. -/
noncomputable def nSS : JStW4 → ℕ
  | .census => 0
  | .inLk => MS cfg
  | .inSd => MS cfg
  | .outLk => NOS cfg sJ0
  | .outSd => NOS cfg sJ0

/-- **Every stage component of `gSF` is `WinOK`** (module header). -/
theorem hSok_S (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32) :
    ∀ s, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s) (GsJ.εSJ s) (nSS R cfg sJ0 s) ()
  | .census => WdStgJ.wCen_ok ..
  | .inLk => WinSGnI.wInLkG_ok (hL20 := hL20) (hkey := BatWX.hkeyS cfg sJ0) (hbij := hbij) (hV := SWNum.hV_S cfg hVV) ..
  | .inSd => WinSGnI.wInSdG_ok (hL20 := hL20) (hkey := BatWX.hkeyS cfg sJ0) (hbij := hbij) (hn0 := hnI)
      (hR := WinSRb.hRI_S Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) U hbij hU nI _ _) ..
  | .outLk => WinSGnO.wOutLkG_ok (hL20 := hL20) (hkey := BatWX.hkeyS cfg sJ0) (hbij := hbij) ..
  | .outSd => WinSGnO.wOutSdG_okR (hL20 := hL20) (hkey := BatWX.hkeyS cfg sJ0) (hbij := hbij) (hU := hU) (h2 := by omega) ..

/-- **S's slot degrees are at most `5`.** -/
theorem hdm_S (k : ℕ) : ∀ i, i < (jpS cfg sJ0 k).P.geom.slots.length → (slotShape (jpS cfg sJ0 k).P i).2.2 ≤ 5 := by
  intro i hi
  rw [SBPar.jpS_P] at hi ⊢
  rw [SBPar.jPkR_slotShape]
  rw [SBPar.jPkR_geomV1] at hi
  exact WdBlkJ.hdm_jPk _ _ _ _ _ k i hi

/-- **Every block kind of `gBF .. gT` is `WinOK`** at `εRunJ` / `nRunJ`, the tower kinds as given (module header). -/
theorem hBok_S (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
      (QB Lq) Dig OutS) (εT : JBW8 → ℝ≥0∞) (nT : Fin blocks → JBW8 → ℕ)
    (hTf : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .first) (εT .first) (nT k .first) ())
    (hTb : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .bind) (εT .bind) (nT k .bind) ())
    (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (gT k .later) (εT .later) (nT k .later) ()) :
    ∀ k j, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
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

include hK in
/-- **Those caps are within `εJ`** (the tower caps as given). -/
theorem hBcap_S (εT : JBW8 → ℝ≥0∞) (k : Fin blocks)
    (hTf : εT .first ≤ εJ (.inr (k, .first))) (hTb : εT .bind ≤ εJ (.inr (k, .bind)))
    (hTl : εT .later ≤ εJ (.inr (k, .later))) :
    ∀ j, WdBlkJ.εRunJ (K := K) (SBHs2.prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) εT j ≤ εJ (.inr (k, j)) :=
  fun _ => WdBlkJ.gRunJ_cap (hK := hK) (hnF := BatRwS.jpS_nFun R cfg sJ0 k.1) (hS := rfl) (k := k) (hTf := hTf) (hTb := hTb)
    (hTl := hTl) ..

end AtS

/-! ## Non-vacuity -/

/-- `BatWS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS
