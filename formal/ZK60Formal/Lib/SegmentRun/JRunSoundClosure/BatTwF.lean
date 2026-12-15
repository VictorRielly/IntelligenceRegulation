/-
D108, the S bundle's window system (the J7 instance lane): **O's tower charges `eFst`, `eLat`, `hTwF`, `hTwL` at the
final family**.

* **`vSum_eTBlock_le`** (generic): when every block's `j` window has the same per-step error `csE W sk εmax toT`, the
  tower root's charge `CBSegL.eTBlock Wd j` (the supremum over the blocks, `WinSEf.eFstS` / `eLatS`) summed along ANY
  chain from the empty prefix is at most the skeleton's potential `Σ n·ε` (`ZK60.Exec.vSumFrom_chargeC_nil_le`): the
  26 blocks charge the SAME positions, so there is no factor 26;
* **`potT`** (generic): the first rung's tower skeleton `skT J aT a₃ labB` has potential `(J.kr + 3)·J.errR`;
* **`eF_S`**: at the final family `wdB gSF (gBF .. gTL) hi` (any `hi`, any `csL`, `skL`, every adversary `A`) block
  `k`'s `.first` window error is `csE` at block `0`'s tower skeleton (the first rung's skeleton does not read `k`:
  its starts `aT = 10`, `a₃ = a₃S`, rounds and error read only the block-independent first geometry, `B`, `e`);
* **`hTwF_S`**: O's `hTwF` at `eFst := eFstS Wd`, for every oracle and every listing:
  `≤ (kr + 3)·errR ≤ 10·(capB .first)·uJ` (`BatHgS.gk7`: `kr = 7`; `CapFbJ.errR_le_first`: `errR ≤ capB .first · uJ`);
* **`hTwL_S`**: O's `hTwL` at `eLat := eLatS Wd`, from two facts of the census lane's `.later` skeletons `skL`: one
  skeleton for every block (`hskL`) whose potential is within `budB .later · uJ` (`hpotL`). Both are facts of the
  later cover's schedule at `[]` (its skeleton does not read the log), not conclusions.

`heFst` / `heLat` at `eFstS` / `eLatS` are `WinSEf.heFst_S` / `heLat_S` (no premise). No premise carries a
conclusion. No new probability bound; the constant does not move (`budB .first = 10·capB .first`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-round skeleton of error `1/2` has potential `1`, not `0`
(`fx_pot`); failure control `fx_pot_fail`: it is not at most `1/2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSEf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (a₁S a₂S a₃S jIk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS hleS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB budB uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (eTBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSEf (eFstS eLatS)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (skT)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open scoped ENNReal

/-! ## 1. Generic: one skeleton for every block, no factor 26 -/

section Gen

variable {ι It Q α : Type}

/-- **The tower root's supremum charge along any chain is at most the common skeleton's potential** (module
header). -/
theorem vSum_eTBlock_le (Wd : Wins JWin5 ι It (Q) Dig α) (j : JBW8) (C : ChainEnc It Q Dig) (toT : It → TItem)
    (W : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞)
    (he : ∀ k : Fin blocks, Wd.e (.inr (k, j)) = csE W sk εmax toT) (H : Q → Dig) (its : List It) :
    C.vSumFrom (eTBlock Wd j) H [] its ≤ (sk.map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum := by
  refine le_trans (RepJ.vSumFrom_mono C (eTBlock Wd j)
    (fun τ it => chargeC W sk εmax (τ.map (toTE toT)) (toT it)) H ?_ [] its)
    (vSumFrom_chargeC_nil_le C toT W sk εmax H its)
  intro τ it
  refine Finset.sup_le (fun k _ => ?_)
  split_ifs
  · rw [he k]
    exact le_rfl
  · exact zero_le

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}

/-- **The first rung's tower skeleton has potential `(kr + 3)·errR`.** -/
theorem potT (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L)) (aT a₃ : ℕ) (labB : List UInt8) :
    ((skT J aT a₃ labB).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum = ((J.kr + 3 : ℕ) : ℝ≥0∞) * J.errR := by
  show ((J.kr + 2 : ℕ) : ℝ≥0∞) * J.errR + (((J.kr + 3 - (J.kr + 2) : ℕ) : ℝ≥0∞) * J.errR + 0) = _
  rw [show J.kr + 3 - (J.kr + 2) = 1 by omega, add_zero, ← add_mul]
  push_cast
  ring_nf

end Gen

/-! ## 2. At the final family -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)

/-- S's block instances at the final instance's objects (`O`'s `b4`). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k) 69 551

/-- **Block `k`'s first rung at S's actual objects** (`BatHdS.jIk` as `BatGT.gTfam` instantiates it). -/
noncomputable abbrev JkS (k : Fin blocks) :=
  jIk (L := Lq) U hbij (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
    cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS)
    (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 ((BWS) k.1).jp rfl) (fun k => PSk k.1)
    (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
    laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
    (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
    (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
    (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1) k

/-- S's first geometry. -/
noncomputable abbrev G0S : ZK60.B6b.TowerExec.FirstGeo :=
  ZK60.Lib.SegmentRun.JHonest.TowerBackend.blockFirstGeometry (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog

/-- S's first rung's rounds (normal form, block-independent). -/
noncomputable def R2S : Rounds :=
  ⟨(G0S R cfg sJ0).k + 3, fun i => if i = 0 then 1 else if i ≤ (G0S R cfg sJ0).k then 1
      else if i = (G0S R cfg sJ0).k + 1 then ZK60.Lib.SegmentRun.JTower.idxCnt (G0S R cfg sJ0).a.checks (G0S R cfg sJ0).a.checks
      else 1 + 2 * (G0S R cfg sJ0).a.checks,
    fun _ => true, ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfLab (some (cfg.pubAt sJ0).blockKey) (G0S R cfg sJ0).k⟩

/-- One-sided normal form: the rounds. -/
theorem R2_S (k : Fin blocks) : (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k).R₂ = R2S R cfg sJ0 := rfl

/-- One-sided normal form: the fold count. -/
theorem kr_S (k : Fin blocks) : (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k).kr = (G0S R cfg sJ0).k := rfl

/-- S's first rung's per-round error (normal form, block-independent). -/
noncomputable def errS : ℝ≥0∞ :=
  ZK60.B6b.rungErr K (Fin (2 ^ (G0S R cfg sJ0).a.codeLog)) (2 ^ 21) 2 524150 (G0S R cfg sJ0).a.checks
    (ZK60.B6b.fp2Bias gP ^ 2) (ZK60.B6b.fp2Bias gP ^ 2) 1
    (ZK60.B6b.fp2Bias gP ^ (2 * (1 + 2 * (G0S R cfg sJ0).a.checks)))

/-- One-sided normal form: the per-round error. -/
theorem eR_S (k : Fin blocks) : (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k).errR = errS (K := K) R cfg sJ0 :=
  rfl

/-- The `.first` window's end does not read the block. -/
theorem a3_S (k : Fin blocks) : a₃S (PSk k.1) = a₃S (PSk 0) := rfl

/-- **S's tower skeleton of the `.first` windows** (block-independent). -/
noncomputable def skS : List CSk :=
  [⟨10, { R2S R cfg sJ0 with n := (G0S R cfg sJ0).k + 2 }, errS (K := K) R cfg sJ0⟩,
    ⟨a₃S (PSk 0), ZK60.Lib.SegmentRun.JTower.tailR (R2S R cfg sJ0) ((G0S R cfg sJ0).k + 2) (fun _ => true)
      (fun _ => jfBatLab (some (cfg.pubAt sJ0).blockKey)), errS (K := K) R cfg sJ0⟩]

/-- **Every block's first-rung skeleton is `skS`.** -/
theorem skT_S (k : Fin blocks) :
    skT (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k) 10 (a₃S (PSk k.1)) (jfBatLab (some (PSk k.1).kOpen))
      = skS (K := K) R cfg sJ0 := by
  unfold skT JFirst.R₂h JFirst.R₃
  rw [R2_S, kr_S, eR_S, a3_S]
  rfl

/-- **`skS`'s potential is at most `10·(capB .first)·uJ`** (`kr = 7`, `errR ≤ capB .first · uJ`). -/
theorem potS_le (herr : errS (K := K) R cfg sJ0 ≤ (capB .first : ℝ≥0∞) * uJ) :
    ((skS (K := K) R cfg sJ0).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (capB .first : ℝ≥0∞) * 10 * uJ := by
  have hk : (G0S R cfg sJ0).k = 7 :=
    BatHgS.gk7 cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog 0 0 0
  show ((((G0S R cfg sJ0).k + 2 : ℕ) : ℝ≥0∞) * errS (K := K) R cfg sJ0
    + ((((G0S R cfg sJ0).k + 3 - ((G0S R cfg sJ0).k + 2) : ℕ) : ℝ≥0∞) * errS (K := K) R cfg sJ0 + 0)) ≤ _
  rw [hk, add_zero, ← add_mul]
  calc (((7 + 2 : ℕ) : ℝ≥0∞) + ((7 + 3 - (7 + 2) : ℕ) : ℝ≥0∞)) * errS (K := K) R cfg sJ0
      ≤ (((7 + 2 : ℕ) : ℝ≥0∞) + ((7 + 3 - (7 + 2) : ℕ) : ℝ≥0∞)) * ((capB .first : ℝ≥0∞) * uJ) :=
        mul_le_mul' le_rfl herr
    _ = (capB .first : ℝ≥0∞) * 10 * uJ := by norm_num; ring

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's forest key set (`O`'s). -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's final family at the `.later` windows `wLS csL skL` and the bind cut `hi`. -/
local notation "WdF" hi:max => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
  (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
    (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)) hi

/-- **Every block's `.first` window error at the final family is `csE` at `skS`** (module header). -/
theorem eF_S (hi : ℕ → ℕ) (k : Fin blocks) :
    (WdF hi).e (.inr (k, .first))
      = csE (WS) (skS (K := K) R cfg sJ0) ((capB .first : ℝ≥0∞) * uJ)
          (toTFK (fun _ => false) (KS) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) := by
  have hLT : (startMsg ForestJT.towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  rw [HdisJ.wdB_e]
  refine ((BatHdS.hwT_F U hbij (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (WS) cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS)
      (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 ((BWS) k.1).jp rfl) (fun k => PSk k.1)
      (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
      laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
      (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
      (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
      (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1)
      (BatGT.runS Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI (BatGTL.wLS Lq R cfg sJ0 o0 csL skL)) 0 1 40989
      (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
      JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ)
      ((capB .bind : ℝ≥0∞) * uJ) 1 1 (fun k => BatHdS.sHdBS cfg sJ0 k.1)
      (fun k => BatHdS.hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WS)
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
        (BatHgG.nHS (PSk k.1)) (BatHdS.mHS (PSk k.1)) (SBInst.jpS cfg sJ0) (SBHBr.nBS cfg sJ0) (BatHdS.loGS cfg sJ0)
        (BatHdS.hiGS cfg sJ0) o0 k)
      (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WS)
        (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
        (fun j => BatHdS.sHdBS cfg sJ0 j.1) (fun j => BatHdS.eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
      (BatGTL.wLS Lq R cfg sJ0 o0 csL skL) (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      ForestJT.towerDom hLT rfl _ k rfl).e_eq).trans ?_
  rw [skT_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k]

/-- **O's `hTwF` at `eFst := eFstS`** for every oracle and every listing (module header). -/
theorem hTwF_S (hi : ℕ → ℕ) (H : QB Lq → Dig) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))).toEnc
        JRootT.tower).vSumFrom (eFstS (WdF hi)) H [] its ≤ (capB .first : ℝ≥0∞) * 10 * uJ := by
  exact (vSum_eTBlock_le (WdF hi) .first _ _ _ _ _
    (fun k => eF_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hi k) H its).trans
    (potS_le R cfg sJ0 (by
      rw [← eR_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR ⟨0, by decide⟩]
      exact CapFbJ.errR_le_first _ rfl hK rfl rfl le_rfl le_rfl ⟨0, by decide⟩))

/-- **O's `hTwL` at `eLat := eLatS`** for every oracle and every listing, from two facts of the `.later` windows'
skeletons `skL` (the census lane's later cover): the blocks share one skeleton, and its potential is within
`budB .later` (module header). -/
theorem hTwL_S (hskL : ∀ k : Fin blocks, skL k = skL ⟨0, by decide⟩)
    (hpotL : ((skL ⟨0, by decide⟩).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ (budB .later : ℝ≥0∞) * uJ)
    (hi : ℕ → ℕ) (H : QB Lq → Dig) (its : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ((forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
        (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
        (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
        (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))).toEnc
        JRootT.tower).vSumFrom (eLatS (WdF hi)) H [] its ≤ (budB .later : ℝ≥0∞) * uJ := by
  have hLT : (startMsg ForestJT.towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  refine (vSum_eTBlock_le (WdF hi) .later _
    (toTFK (fun _ => false) (KS) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))) (WS) (skL ⟨0, by decide⟩)
    ((capB .later : ℝ≥0∞) * uJ) (fun k => ?_) H its).trans hpotL
  rw [HdisJ.wdB_e, (BatGTL.hwL_F Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL hLT k).e_eq, hskL k]

end AtS


/-! ## Non-vacuity -/

section NonVac

/-- A one-member skeleton: two rounds, error `1/2`. -/
noncomputable def fxSk : List CSk := [⟨0, ⟨2, fun _ => 1, fun _ => false, fun _ => []⟩, 2⁻¹⟩]

/-- **Witness**: its potential is `1`, not `0`. -/
theorem fx_pot : (fxSk.map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum = 1 := by
  simp only [fxSk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Failure control**: the potential is not at most `1/2`. -/
theorem fx_pot_fail : ¬ ((fxSk.map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ 2⁻¹) := by
  rw [fx_pot]
  intro h
  exact absurd (lt_of_le_of_lt h (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)) (lt_irrefl 1)

/-- The component's non-vacuity (gate convention): `fx_pot`; failure control `fx_pot_fail`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List CSk
  premises sk := sk ≠ [] ∧ ¬ ((sk.map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum ≤ 2⁻¹)
  honestAccepts sk := (sk.map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxSk, ⟨List.cons_ne_nil _ _, fx_pot_fail⟩, fx_pot⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF
