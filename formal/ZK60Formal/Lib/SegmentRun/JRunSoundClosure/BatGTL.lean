/-
D108, the S bundle's window system (the J7 instance lane): **the tower family `gT` with the block `.later` window
read by the position lane's later reader** (`SolLatHeadsS.laterHeads`, entry `a2 = 1203`, `sHd = 584`).

* **`wLS csL skL k`**: block `k`'s `.later` window, the two-start keyed window (`WdTwJ.wK2`) on the tower root
  `.tower` under `some P₀.blockKey`, cap `capB .later · uJ`, heads `laterHeads k`, `sHd = 584`, entry `a2 - 1`; its
  per-block state `csL k` and skeleton `skL k` (the later cover's `ljCsF` at block `k`, the census lane's) are NAMED
  parameters: no field of `O`'s `hcFirst`, no listing and no `hBT` reads them;
* **`gTL csL skL`** (the item `gT`): `BatGT.gTFin … (wLS csL skL)`;
* **`hhd_L`**, **`hfirst_L`**: the producer identities `(gT k .later).heads () = laterHeads k` and
  `(gT k .first).heads () = SolPosFirstS.firstHeads k` (`rfl`), so the position lane's `SolLatHeadsS.hBT_E` closes at
  `gTL` (**`hBT_L`**);
* **`hwL_F`**: block `k`'s `.later` window of the final family `wdJT gSF (gBF .. gTL)` is `IsLWinK2` at the tower
  root (`ForestJT.stT_tower`) with state `csL k`, the shape of the census lane's `hwin` (`SBLwP` / `SBLwW`).

`O.hcFirst` at this family is `BatHcO.hcFirst_O` at `wL := wLS csL skL`.

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolLatHeadsS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGTL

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT towerDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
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

/-- **Block `k`'s `.later` window** at the position lane's later reader. -/
noncomputable def wLS (k : Fin blocks) :
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS :=
  wK2 JRootT.tower (some cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (csL k) (skL k) ((capB .later : ℝ≥0∞) * uJ)
    SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1) (SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k)

/-- **THE ITEM `gT`** with the block `.later` windows `wLS`. -/
noncomputable def gTL : Fin blocks → JBW8 →
    Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS :=
  BatGT.gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI (wLS Lq R cfg sJ0 o0 csL skL)

/-- **The `.later` producer identity** (the position lane's `hhd`). -/
theorem hhd_L (k : Fin blocks) :
    (gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .later).heads ()
      = SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k := rfl

/-- **The `.first` producer identity** (the position lane's `hfirst`). -/
theorem hfirst_L (k : Fin blocks) :
    (gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .first).heads ()
      = SolPosFirstS.firstHeads Lq cfg sJ0 o0 k := rfl

/-- **The `.later` window is rooted at the tower root.** -/
theorem hwLr_L (k : Fin blocks) : (wLS Lq R cfg sJ0 o0 csL skL k).root () = JRootT.tower := rfl

/-- **Block `k`'s `.later` window of the final family** is the two-start keyed window at the tower root. -/
theorem hwL_F (hLT : (startMsg towerDom).length ≤ Lq) (k : Fin blocks) :
    IsLWinK2 (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (some cfg.P₀.blockKey) towerDom hLT
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (csL k)
      (skL k) ((capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.sHd (SolLatHeadsS.a2 - 1)
      (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) (gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)))
      (SolLatHeadsS.laterHeads Lq cfg sJ0 o0 k) (.inr (k, .later)) :=
  BatSZ.hwK2_wdJT _ _ towerDom hLT _ _ _ _ _ _ _ _ _ _ k .later JRootT.tower rfl rfl

set_option linter.defProp false in
/-- **The position lane's `hBT` (tower kinds) at `gTL`** (`SolLatHeadsS.hBT_E` with `hhd_L`, `hfirst_L`). -/
noncomputable def hBT_L :=
  fun (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = true) =>
    SolLatHeadsS.hBT_E Lq cfg sJ0 o0 d0 hL20 hdom h64 U hbij hK s0 A hR
      (gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)
      (hhd_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)
      (hfirst_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL) G k j hj

end AtS

/-! ## Non-vacuity -/

/-- `BatGT`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGTL
