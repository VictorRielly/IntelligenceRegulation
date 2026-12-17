/-
D108, the S bundle's window system (the J7 instance lane): **O's `hdis` and `hRw` at the final family with block
family `gB`** (the ruling on FINDING red-sH2, option (a); twins of `BatDisS.hgb_L` / `hdis_S` and
`BatRwS.hTf_L` / `hTl_L` / `hTb_L` / `hRw_S`), for every `gB` kind-wise equal to the single-start family
`gBF .. ZhS (sHK j) eIS` at some per-kind starts `sHK` (`hkw`; `rfl` at `BatGTG.gBK sHK`, so at the ruling's per-kind
family).

* **`hgb_LG`**: the bind window of `gB (gTLG .. gB)` reads chains from block `k`'s span start on (the bind kind passes
  the tower window through, `BatGTG.kw_bind`; `a₁S k − 1 ≥ hdrLenS k`);
* **`hdis_SG`**: O's `hdis` at `HdisJ.wdB gSF (gB (gTLG .. gB)) (hiSJ ..)` on the run root (`HdisJ.wdB_hdis` with
  `BatRkG.hgr_SG`, `hgb_LG`, `BatDisS.hgO_S`, `SBRg.hrgSJ`, `BatDisS.htop_S`);
* **`hTf_LG`**, **`hTl_LG`**: `gTLG`'s `.first` / `.later` windows are off the run root; **`hTb_LG`**: its bind
  windows are within `2·uJ`;
* **`hRw_SG`**: O's `hRw` at `bR := bRJ 267 666` at `HdisJ.wdB gSF (gB (gTLG .. gB)) hi`, for every bind cut, chain
  encoder, steps and head listing (`BatRkG.hBe_SG`). O's `hRbud` is `BatRwS.hRbud_S` (generic in the family).

Named premises: those of `BatDisS` / `BatRwS` (public pins) and `hkw` (satisfiable: `rfl` at `BatGTG.gBK`). None
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RwJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRkG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatDRG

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot ePot_wdB hRw_of_ePot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open scoped ENNReal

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
    OutS)

/-! ## 1. The tower item's windows (any block family) -/

/-- **`gTLG gB`'s `.first` windows are off the run root.** -/
theorem hTf_LG (k : Fin blocks) :
    (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .first).root () ≠ JRootT.run := by
  change JRootT.tower ≠ JRootT.run
  decide

/-- **`gTLG gB`'s `.later` windows are off the run root.** -/
theorem hTl_LG (k : Fin blocks) :
    (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .later).root () ≠ JRootT.run := by
  change JRootT.tower ≠ JRootT.run
  decide

include hK in
/-- **`gTLG gB`'s bind windows are within `2·uJ`** (one round at S's first rung's `errB`, `wT = 156`). -/
theorem hTb_LG (k : Fin blocks) :
    EPot (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .bind) ()
      (((2 : ℕ) : ℝ≥0∞) * uJ) :=
  RwJ.ePot_bindK2 (Jf := BatTwF.JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k) (hp := rfl) (hF := hK)
    (hw := by show (156 : ℕ) ≤ 2 ^ 60; norm_num) (k := k) ..

/-! ## 2. At the final family with block family `gB` -/

variable (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hkw in
/-- **The bind windows of `gB (gTLG .. gB)` read chains from block `k`'s span start on.** -/
theorem hgb_LG : ∀ (k : Fin blocks) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
    (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB) k .bind).inW () its →
    SBRg.loSJ Lq hL20 cfg hhf sJ0 k.1 ≤ its.length := by
  intro k its hin
  rw [BatGTG.kw_bind gB sHK hkw] at hin
  have h : BatHdS.a₁S cfg sJ0 k.1 - 1 ≤ its.length := hin
  rw [SBRg.loSJ_eq]
  unfold BatHdS.a₁S BatHdS.aMS at h
  omega

include hkw in
/-- **O's `hdis` at the final family with block family `gB`** on the run root, at the bind cut `hiSJ`. -/
theorem hdis_SG : ∀ (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig)) w w' a b,
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).root w = JRootT.run →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).root w' = JRootT.run →
    sgJB w = some a → sgJB w' = some b →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).inW w (τ.map Prod.fst) →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).inW w' (τ.map Prod.fst) →
    a = b := fun τ =>
  HdisJ.wdB_hdis _ _ JRootT.run (SBRg.loSJ Lq hL20 cfg hhf sJ0) (SBRg.hiSJ Lq hL20 cfg hhf sJ0) (hlS cfg sJ0 + 3)
    (BatRkG.hgr_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR hhf gB sHK hkw _)
    (hgb_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB sHK hkw hhf)
    (BatDisS.hgO_S Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (SBRg.hrgSJ Lq hL20 cfg hhf sJ0) (BatDisS.htop_S Lq hL20 R cfg sJ0 hhf) τ

include hkw in
/-- **O's `hRw` at the final family with block family `gB`** at `bR := bRJ 267 666`, for any bind cut, chain
encoder, steps and listing. -/
theorem hRw_SG (hi : ℕ → ℕ)
    (C : ChainEncF JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig)
    (Stp : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))
    (hd : (QB Lq → Dig) → List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ∀ G w, (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)) hi).root w = JRootT.run →
      RepJ.cW C Stp (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)) hi)
        G w (JRootT.run, hd G) ≤ bRJ 267 666 w :=
  hRw_of_ePot C Stp _ JRootT.run hd (bRJ 267 666)
    (ePot_wdB _ _ hi JRootT.run (bRJ 267 666) (BatRwS.hSe_S Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (BatRkG.hBe_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR gB sHK hkw _
        (hTf_LG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)
        (hTl_LG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB)
        (hTb_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB)))

end AtS

/-! ## Non-vacuity -/

/-- `RwJ`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RwJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RwJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatDRG
