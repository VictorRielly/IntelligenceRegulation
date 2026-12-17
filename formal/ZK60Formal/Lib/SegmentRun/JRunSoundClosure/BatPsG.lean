/-
D108, the S bundle's window system (the J7 instance lane, taking the position lane's item for the per-kind family):
**the run-prefix fields `hB` and `hBi` at every block family kind-wise equal to the single-start family** (the ruling
on FINDING red-sH2, option (a); twins of `SolPosRunS` / `SolPosBindParseJ`'s family statements, whose readers fix the
head start at `RedHk.sHS`).

* **`blockHeadsH sH`**: `SolPosRunS.blockHeads` with the head start `sH` an argument (`blockHeadsH_S`: at `sHS` it is
  `blockHeads`); **`blockHeadsH_count`**, **`blockHeadsH_prefix`**: its item cap and its prefix property at the final
  pass, at EVERY start (`HpfxJ.headsRB_runG` is generic in the start);
* for every `gB` kind-wise equal to `gBF .. ZhS (sHK j) eIS` (`hkw`; `rfl` at `BatGTG.gBK sHK`):
  **`gB_run_heads`** (every non-bind run kind reads `blockHeadsH (sHK j)`), **`hBi_nonbindG`**,
  **`hB_nonbind_finalG`**; with the bind producer identity `hhd` (the bind kind passes the tower window through,
  `BatGTG.kw_bind`): **`hB_finalG`**, **`hBiG`**, **`hB_EG`**, **`hBi_EG`** (the run-prefix fields at `vOCSE2` and
  at `vOCSE`, the reduction consumer's pass);
* **`hhdB_LG`**: the bind producer identity at `BatHcG.gTLG .. gB` (`rfl`, any `gB`).

Named premises: `hkw` (satisfiable: `rfl` at `BatGTG.gBK`), `hhd` (satisfiable: `hhdB_LG`, `rfl`), the public pins
`hd0`, `h0`. None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SolPosBindParseJ`'s (a concrete 1-block shape meets the cut; failure
control: the closing absorbs exceed the cap).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosBindParseJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPsG

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.Exec.StageV ZK60.Sound ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (offS WfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)

/-! ## 1. The bounded run reader at any head start -/

section Heads

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ)
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr) (o0 : JOut)

/-- **The common bounded head reader of S's five non-bind run windows at the head start `sH`.** -/
noncomputable def blockHeadsH (sH : Fin blocks → ℕ) (k : Fin blocks) (sI : ℕ) (out : OutS) :
    List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) :=
  CBBRB.headsRB (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (RedHk.ZhS cfg k) (sH k) sI (RedHk.eIS cfg sJ k) (fOutT o0 k.1 out)

/-- **At the start `sHS` it is `SolPosRunS.blockHeads`.** -/
theorem blockHeadsH_S (k : Fin blocks) (sI : ℕ) (out : OutS) :
    blockHeadsH Lq cfg sJ o0 (RedHk.sHS cfg sJ) k sI out = SolPosRunS.blockHeads Lq cfg sJ o0 k sI out := rfl

/-- **Refused readers are empty; accepted readers enforce the bounded item guard**, at every head start. -/
theorem blockHeadsH_count (sH : Fin blocks → ℕ) (k : Fin blocks) (sI : ℕ) (out : OutS) :
    ((blockHeadsH Lq cfg sJ o0 sH k sI out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  classical
  unfold blockHeadsH CBBRB.headsRB
  split_ifs with h
  · exact h.2.trans (SolPosRunS.eIS_le_NRS cfg sJ k)
  · exact Nat.zero_le _

/-- **Actual recorded S entries meet the bounded reader's prefix invariant**, at every head start. -/
theorem blockHeadsH_prefix (sH : Fin blocks → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) (sI : ℕ) :
    blockHeadsH Lq cfg sJ o0 sH k sI ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 nE kO nT dT dA dP b).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 nE kO nT dT dA dP b).run G) := by
  unfold blockHeadsH SolPosWinJ.runHeads
  exact HpfxJ.headsRB_runG (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
    (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key (Or.inl rfl)
    (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (RedGs.oS cfg k)
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (RedHk.ZhS cfg k) (sH k) sI (RedHk.eIS cfg sJ k)
    (jpS cfg sJ) k.1 o0 _ _
    (SolPosOpsJ.final_recOK Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 hd0 nE kO nT dT dA dP b G)
    (by change o0.1.1.length ≠ hdrLenS cfg sJ k.1
        rw [h0, SBHs2.hdrLenS_eq]
        simp)
    rfl rfl rfl rfl (RedGs.hWrS cfg sJ k)

end Heads

/-! ## 2. Every block family kind-wise equal to the single-start family -/

section Family

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (hdom : cfg.domain = JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig OutS)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ) gT k j)

include hkw in
/-- **Every non-bind run kind of `gB gT` reads the bounded reader at its kind's head start `sHK j`.** -/
theorem gB_run_heads (out : OutS) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    ∃ sI, (gB gT k j).heads () out = blockHeadsH Lq cfg sJ o0 (sHK j) k sI out := by
  rw [hkw]
  cases j <;> first | contradiction | exact ⟨_, rfl⟩

include hkw in
/-- **`hBi` for the five native run windows of `gB gT`, on every output.** -/
theorem hBi_nonbindG (out : OutS) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    (((gB gT k j).heads () out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  obtain ⟨sI, he⟩ := gB_run_heads Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw out k j hj hb
  rw [he]
  exact blockHeadsH_count Lq cfg sJ o0 (sHK j) k sI out

include hkw in
/-- **`hB` for the five native run windows of `gB gT` at the final pass**, for every adversary and oracle. -/
theorem hB_nonbind_finalG (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8)
    (hj : CBForest.onT j = false) (hb : j ≠ .bind) :
    (gB gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  rw [OC.run_bind]
  obtain ⟨sI, he⟩ := gB_run_heads Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw _ k j hj hb
  rw [he]
  exact blockHeadsH_prefix Lq cfg sJ o0 (sHK j) d0 hd0 h0 NRS cfg.P₀.blockKey NRS
    towerDom anchorDom planDom _ G k sI

variable (hhd : ∀ k, (gT k .bind).heads () = SolPosBindS.bindHeads Lq cfg sJ k)

include hkw hhd in
/-- **The run-prefix field `hB` at `gB gT` at the final pass `vOCSE2`** (`SolPosBindParseJ.hB_final`'s twin). -/
theorem hB_finalG (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (gB gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  by_cases hb : j = .bind
  · subst j
    rw [BatGTG.kw_bind gB sHK hkw, hhd, OC.run_bind]
    exact SolPosBindParseJ.bindHeads_prefix Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 hL20 hd0 NRS cfg.P₀.blockKey
      NRS towerDom anchorDom planDom _ G k
  · exact hB_nonbind_finalG Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw hd0 h0 G k j hj hb

include hkw hhd in
/-- **The run-window item cap `hBi` at `gB gT`, on every output** (`SolPosBindParseJ.hBi`'s twin). -/
theorem hBiG (out : SBHBr.OutS) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (((gB gT k j).heads () out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  by_cases hb : j = .bind
  · subst j
    rw [BatGTG.kw_bind gB sHK hkw, hhd]
    exact SolPosBindS.bindHeads_count Lq cfg sJ k out
  · exact hBi_nonbindG Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw out k j hj hb

include hkw hhd in
/-- **`hB` at the reduction consumer's pass `vOCSE`** (`SolPosBindParseJ.hB_E`'s twin). -/
theorem hB_EG (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (gB gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS
          ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  have h := hB_finalG Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw hhd hd0 h0 G k j hj
  simpa only [OC.run_bind, RDSe2.vOCSE2_run] using h

include hkw hhd in
/-- **`hBi` at the reduction consumer's pass `vOCSE`** (`SolPosBindParseJ.hBi_E`'s twin). -/
theorem hBi_EG (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (((gB gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)).flatMap
          (SolPosListS.stepsS Lq cfg).items).length ≤ NRS :=
  hBiG Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT gB sHK hkw hhd _ k j hj

end Family

/-! ## 3. The bind producer identity at the tower item -/

section Bind

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS)

/-- **The bind producer identity at `gTLG gB`** (the `hhd` of `hB_EG` / `hBi_EG`), at every block family. -/
theorem hhdB_LG (k : Fin blocks) :
    (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB k .bind).heads ()
      = SolPosBindS.bindHeads Lq cfg sJ0 k := rfl

end Bind

/-! ## Non-vacuity -/

/-- `SolPosBindParseJ`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SolPosBindParseJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SolPosBindParseJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPsG
