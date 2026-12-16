/-
D108, the S bundle's window system (the J7 instance lane): **O's `hcovL` at the final family with block family `gB`**
(the ruling on FINDING red-sH2, option (a); twins of `BatCvF.hTr_F` / `hcovL_F`), for every prover (so for every
adversary) at the final pass `vOCSE2`, and every `gB` kind-wise equal to the single-start family `gBF .. ZhS (sHK j)
eIS` at some per-kind starts `sHK` (`hkw`; `rfl` at `BatGTG.gBK sHK`, so at the ruling's per-kind family).

* **`hTr_FG`**: `RungTr` on block `k`'s `.first` and `.later` windows of `BatWFG.WdFK` at the window run
  `runP Pr (vOCSE2 ..)` (as `BatCvF.hTr_F`: `RungTrJ.rungTr_of_termW` at `BatTmS.termW_S`, then
  `BatCvF.rungTr_mono`); `hkw` identifies `gB` with `BatGTG.gBK sHK` (function extensionality), where the tower kinds
  pass the tower windows through;
* **`hcovL_FG`**: O's `hcovL` (`BatWS.hcovL_WS` with `BatWFG.hBok_LG` and `hTr_FG`).

Named premises (none carrying a conclusion): the public pins `hU`, `hVV`, `hnI`, `hhf`, `h0`; `hTl` (the `.later`
window's `WinOK`, as in `BatWF`); `hkw` (satisfiable: `rfl` at `BatGTG.gBK`). No probability bound; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatTmS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatCvF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWFG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatCvG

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS (fSF stpSF nSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (εOfJ nOfJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ (RungTr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (keyBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (nE : ℕ) (kT : Dig) (nT : ℕ) (dT dA dP : List UInt8) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))

include hhf hkw in
/-- **`RungTr` ON THE RUNG KINDS OF THE FINAL FAMILY WITH BLOCK FAMILY `gB` AT THE FINAL PASS** (module header). -/
theorem hTr_FG (h0 : o0.1.1 = []) (k : Fin blocks) (j : JBW8) (hj : j = .first ∨ j = .later) (H : QB Lq → Dig) :
    RungTr (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (stpSF Lq R cfg) (BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf)
      (runP Pr (vOCSE2 cfg Lq sJ0 decOut d0 o0 nE kT nT dT dA dP)) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") JRootT.run JRootT.tower JRootT.anchor
      JRootT.plan (SBRg.loSJ Lq hL20 cfg hhf sJ0) (SBRg.hiSJ Lq hL20 cfg hhf sJ0) k (.inr (k, j)) H := by
  obtain rfl : gB = BatGTG.gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK :=
    funext fun gT => funext fun k => funext fun j => hkw gT k j
  have hkey : cfg.key = some ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV2StageTranscript := cfg.hkeys.key
  apply BatCvF.rungTr_mono (Rr := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey) (lo' := BatHdS.loGS cfg sJ0) (hi' := fun i => BatHdS.hiGS cfg sJ0 i - 3)
    (hlo := fun i => (SBRg.loSJ_eq Lq hL20 cfg hhf sJ0 i).le) (hhi := fun i => by
      show BatHdS.hiGS cfg sJ0 i - 3 ≤ SBRg.hiSJ Lq hL20 cfg hhf sJ0 i
      rw [SBRg.hiSJ_eq]
      unfold BatHdS.hiGS
      omega)
  apply RungTrJ.rungTr_of_termW (R := fun _ => false) (Ks := KsT cfg.key cfg.P₀.blockKey)
    (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (cT := JRootT.tower)
    (cA := JRootT.anchor) (cP := JRootT.plan) (hkO := Or.inr rfl) (hLP := ForestJT.planDom_len ▸ by omega) (hcP := rfl)
    (hLA := ForestJT.anchorDom_len ▸ by omega) (hcA := rfl) (f := 40989) (hf4 := by norm_num)
    (hfk := BatCvF.hiGS3_le R cfg sJ0 k)
  rcases hj with rfl | rfl
  · exact BatTmS.termW_S Lq hL20 cfg sJ0 decOut d0 o0 _ _ _ _ _ _ h0 nE kT nT dT dA dP Pr (Or.inr rfl) _ hkey
      (Or.inl hkey.symm) (hL_of_domS hdom hL20) JRootT.run (by rw [ForestJT.stT_run, hkey]) _ k _ 1 1
      (BatHgG.nHS (BatWF.pFS cfg sJ0 k)) (BatHdS.mHS (BatWF.pFS cfg sJ0 k)) (fun _ => rfl) le_rfl H
  · exact BatTmS.termW_S Lq hL20 cfg sJ0 decOut d0 o0 _ _ _ _ _ _ h0 nE kT nT dT dA dP Pr (Or.inr rfl) _ hkey
      (Or.inl hkey.symm) (hL_of_domS hdom hL20) JRootT.run (by rw [ForestJT.stT_run, hkey]) _ k _
      SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1) SolLatHeadsS.itemCap SolLatHeadsS.headCap (fun _ => rfl)
      (by show 1 ≤ SolLatHeadsS.sHd; decide) H

/-- The window run at the final pass. -/
noncomputable abbrev ArF := runP Pr (vOCSE2 cfg Lq sJ0 decOut d0 o0 nE kT nT dT dA dP)

variable (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (BatGTL.wLS Lq R cfg sJ0 o0 csL skL k)
    ((capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap ())
  (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32)

include hK hTl hU hVV hnI hhf hkw in
/-- **O's `hcovL` AT THE FINAL FAMILY WITH BLOCK FAMILY `gB`** (module header). -/
theorem hcovL_FG (h0 : o0.1.1 = [])
    (chs : OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))) :
    ∀ w (H : QB Lq → Dig) (P : List (QB Lq × Dig))
      (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig)) (qs : List (QB Lq))
      (pre : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))
      (it : ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
      (post : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
      ¬ FreshHitQ (guessTgtJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
          (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
          (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
          (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
        (OC.runLog H (runF (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
          (ArF Lq R cfg sJ0 d0 o0 decOut nE kT nT dT dA dP Pr) chs)).2 →
      NoCollL (OC.runLog H (runF (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
          (ArF Lq R cfg sJ0 d0 o0 decOut nE kT nT dT dA dP Pr) chs)).2 →
      ((fSF Lq hL20 R cfg hdom h64 sJ0).toEnc
        ((BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).root w)).Chain H τ qs →
      (BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).heads w
        (OC.run H (ArF Lq R cfg sJ0 d0 o0 decOut nE kT nT dT dA dP Pr)) = pre ++ it :: post →
      (BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).s w ≤ pre.length →
      τ = ((fSF Lq hL20 R cfg hdom h64 sJ0).toEnc
        ((BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).root w)).chainFrom H []
          (pre.flatMap (stpSF Lq R cfg).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
          (ArF Lq R cfg sJ0 d0 o0 decOut nE kT nT dT dA dP Pr) chs)).2 →
      (wdCT (BatWFG.WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf)
        (fun k => ctInWR (fSF Lq hL20 R cfg hdom h64 sJ0)
          (toTFK (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) 0 1
          40989 (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") JRootT.run
          (SBRg.loSJ Lq hL20 cfg hhf sJ0) (SBRg.hiSJ Lq hL20 cfg hhf sJ0) k.1)).inW w P τ := by
  obtain rfl : gB = BatGTG.gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK :=
    funext fun gT => funext fun k => funext fun j => hkw gT k j
  exact BatWS.hcovL_WS h64 cfg.key cfg.P₀.blockKey cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (BatWX.hkeyS cfg sJ0) (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) _ _ _ GsJ.εSJ (BatWF.εBF R cfg sJ0 (K := K)) (nSS R cfg sJ0)
    (BatWF.nBF cfg sJ0)
    (BatOkS.hSok_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A nI hU hVV hnI)
    (BatWFG.hBok_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL _ hTl sHK hkw)
    (fun k => BatOkT.hnb_L Lq hL20 R cfg sJ0 hhf k)
    (ArF Lq R cfg sJ0 d0 o0 decOut nE kT nT dT dA dP Pr) chs 0 1 40989
    (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") (SBRg.loSJ Lq hL20 cfg hhf sJ0)
    (fun k j hj => by rcases hj with rfl | rfl <;> rfl)
    (fun k j hj H => hTr_FG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL _ sHK hkw hhf decOut nE kT nT
      dT dA dP Pr h0 k j hj H)

end AtS

/-! ## Non-vacuity -/

/-- `BatTmS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatTmS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatTmS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatCvG
