/-
D108, the S bundle's window system (the J7 instance lane): **O's `hdis` at the final family** `HdisJ.wdB gSF
(gBF .. gTL) hiSJ` (the reduction lane's bind cut), from the components' ranges at the spans `loSJ` / `hiSJ`.

* **`hgr_S`**: every run-root block kind of `gBF .. gT` (`M`, `Lk`, `Sc`, `Rel`, `IO`) reads chains inside block
  `k`'s span `[loSJ k, hiSJ k)`: it starts after block `k`'s header (`hdrLenS k = loSJ k`) and ends at
  `eIS k ≤ hiSJ k` (`RedHk.eIS_le`), for ANY tower family `gT`;
* **`hgb_L`**: `gTL`'s bind window reads chains from `a₁S k − 1 ≥ hdrLenS k` on;
* **`hgO_S`**: OUT-C's two stage windows of `gSF` read chains from `hlS + 3` on;
* **`htop_S`**: every span ends at or before `hlS + 3` (`WdOkJ.jBlksLen_mono`);
* **`hdis_S`**: O's `hdis` on the run root at `wdB gSF (gBF .. gTL) (hiSJ ..)` (`HdisJ.wdB_hdis` with the spans ordered
  by `SBRg.hrgSJ`).

No premise carries a conclusion (the header-length fact `hhf` is a public pin, `FarDepSJ.hhf_of_pinS`). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBRg`'s (spans ordered at a fixture; failure control: a block's own
span is nonempty).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRwS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatDisS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

/-- **Every run-root block kind reads chains inside its block's span** (any tower family `gT`). -/
theorem hgr_S (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS) :
    ∀ (k : Fin blocks) (j : JBW8) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
      onT j = false → j ≠ .bind →
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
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

/-- **OUT-C's two stage windows read chains from `hlS + 3` on.** -/
theorem hgO_S : ∀ (s : JStW4) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
    (s = .outLk ∨ s = .outSd) → (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s).inW () its →
    hlS cfg sJ0 + 3 ≤ its.length := by
  rintro s its (rfl | rfl) hin
  · have h : hlS cfg sJ0 + 2 + 1 ≤ its.length := hin
    omega
  · have h : hlS cfg sJ0 + 2 + 8 ≤ its.length := hin
    omega

/-- **Every span ends at or before `hlS + 3`.** -/
theorem htop_S (k : Fin blocks) : SBRg.hiSJ Lq hL20 cfg hhf sJ0 k.1 ≤ hlS cfg sJ0 + 3 := by
  rw [SBRg.hiSJ_eq]
  have hk : k.1 + 1 ≤ 26 := k.2
  have hm := WdOkJ.jBlksLen_mono (SBHBr.nBS cfg sJ0) hk
  unfold hdrLenS hlS
  omega

variable (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)

/-- **`gTL`'s bind windows read chains from block `k`'s span start on** (`a₁S k − 1 ≥ hdrLenS k`). -/
theorem hgb_L : ∀ (k : Fin blocks) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)),
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
      (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL) k .bind).inW ()
      its →
    SBRg.loSJ Lq hL20 cfg hhf sJ0 k.1 ≤ its.length := by
  intro k its hin
  have h : BatHdS.a₁S cfg sJ0 k.1 - 1 ≤ its.length := hin
  rw [SBRg.loSJ_eq]
  unfold BatHdS.a₁S BatHdS.aMS at h
  omega

/-- **O's `hdis` at the final family** on the run root, at the reduction lane's bind cut `hiSJ`. -/
theorem hdis_S : ∀ (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig)) w w' a b,
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).root w = JRootT.run →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).root w' = JRootT.run →
    sgJB w = some a → sgJB w' = some b →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).inW w (τ.map Prod.fst) →
    (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL))
      (SBRg.hiSJ Lq hL20 cfg hhf sJ0)).inW w' (τ.map Prod.fst) →
    a = b := fun τ =>
  HdisJ.wdB_hdis _ _ JRootT.run (SBRg.loSJ Lq hL20 cfg hhf sJ0) (SBRg.hiSJ Lq hL20 cfg hhf sJ0) (hlS cfg sJ0 + 3)
    (hgr_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR hhf _)
    (hgb_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI hhf csL skL)
    (hgO_S Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (SBRg.hrgSJ Lq hL20 cfg hhf sJ0) (htop_S Lq hL20 R cfg sJ0 hhf) τ

end AtS

/-! ## Non-vacuity -/

/-- `SBRg`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBRg.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBRg.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatDisS
