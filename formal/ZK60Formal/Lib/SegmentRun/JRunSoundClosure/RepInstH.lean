/-
D102 step 7, lane J7 closure, session 10, item 3: **the block computation's premises at the oracle-indexed first rung,
DISCHARGED at J's installed instance** (`BridgeH.Hdr4.JcSrcRepH`, `BridgeH.Base.JcLenRepH`, `hd`, and so
`BridgeH.Rep4.JcBlkRepH` through `Hdr4.jcBlkRep_ofH_term`).

`RunBlk.jcInst_hd`/`jcInst_hnB` are stated with J's parameters and the block tower at the SAME first rung `first`. Their
proofs read only the frame decoder's shape and the installed parameters' counts, never the rung, so they hold with J's
parameters at any rung `first0` and the tower at any rung `first`. This file:
* `jcInst_hd2`, **`jcInst_hnB2`**: `jcInst_hd`/`jcInst_hnB` with the two rungs independent;
* **`jcInst_hdH`**, **`jcInst_hnBH`** (`JcLenRepH` at a `FirstOC F`), **`jcInst_srcRepH`** (`JcSrcRepH` at
  `srcOC := jcSrcOC J nB d0`, pointwise by `SrcRep.jcSrcRep` at the rung `F.fH (liftH G)`);
* **`jcInst_blkRepH`**: `JcBlkRepH` at J's installed instance for the block computation
  `jcBlkOC J 23 bdig0 jcNBJ (jcSrcOC J jcNBJ d0) (jcTermOCH tags cfg F jcNBJ)`, the endpoint's `hblk`.

Premises: exactly `jcInst_blkRep`'s (`hRd`: the run's frame decoder is `jDecFrame` at J's geometry; `hRs`: the
`pb-run-*` absorbs are `jStageAbsC`); nothing added.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SrcRep`'s (the constructed source part at a concrete frame, its budget
and the failure fixture that it is not bounded by `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)

section Inst

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- `jcInst_hd` with J's rung `first0` and the tower's rung `first` independent. -/
theorem jcInst_hd2 (first : SrcC → FirstBlock FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (G : QB L → Dig) (s : List (List UInt8)) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) s b j tr c tr' c') :
    ∀ i, i < Bk.fr.1.slots.length →
      1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P i).2.2 := by
  intro i hi
  have h := Bk.hdec
  rw [hRd G] at h
  obtain ⟨hsl, -⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact jPk_hgeom tag ioIn ioOut checkOpening Rp j i (hsl ▸ hi)

/-- `jcInst_hnB` with J's rung `first0` and the tower's rung `first` independent. -/
theorem jcInst_hnB2 (first : SrcC → FirstBlock FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) :
    JcLenRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) first
      (fun _ => 23) (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) := by
  intro G s b j _ tr c tr' c' Bk
  have h := Bk.hdec
  rw [hRd G] at h
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact le_of_eq (blockRun_ops_length (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    tags (jCfgV2 kOpen nttLog) first (fun _ => 23) jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (R G) s b j tr c tr' c' Bk hsl hrd)

/-- **`hd` of `jcBlkRep_ofH` at J's installed instance**, at any `FirstOC`. -/
theorem jcInst_hdH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) :
    ∀ (G : QB L → Dig) (s : List (List UInt8)) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
        first0)) (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length →
        1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P i).2.2 :=
  fun G s b j tr c tr' c' Bk => jcInst_hd2 tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
    (F.fH (liftH G)) lim mLim expand maxTower R hRd G s b j tr c tr' c' Bk

/-- **`JcLenRepH` at J's installed instance** (the cap `jcNBJ`), at any `FirstOC`. -/
theorem jcInst_hnBH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) :
    JcLenRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) F
      (fun _ => 23) (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) :=
  fun G s b j hj tr c tr' c' Bk => jcInst_hnB2 tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
    (F.fH (liftH G)) lim mLim expand maxTower R hRd G s b j hj tr c tr' c' Bk

/-- **`JcSrcRepH` at J's installed instance** for the constructed source part, at any `FirstOC`. -/
theorem jcInst_srcRepH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) (d0 : SrcC × List Fp2 × List Fp2) :
    JcSrcRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) F
      (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0) :=
  fun G s b j hj tr c tr' c' Bk => jcSrcRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    tags (jCfgV2 kOpen nttLog) (F.fH (liftH G)) (fun _ => 23)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    (jcInst_hnB2 tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 (F.fH (liftH G)) lim mLim expand
      maxTower R hRd) d0 G s b j hj tr c tr' c' Bk

/-- **`JcBlkRepH` at J's installed instance** (the endpoint's `hblk`): the constructed block computation with the
source part `jcSrcOC` and the terminal part at the oracle-indexed first rung `jcTermOCH`. -/
theorem jcInst_blkRepH (F : FirstOC L SrcC FP) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0) (d0 : SrcC × List Fp2 × List Fp2) :
    JcBlkRepH R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog)
      F.fH (fun _ => 23) bdig0
      (jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) bdig0
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
        (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0)
        (jcTermOCH tags (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))) :=
  jcBlkRep_ofH_term R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags
    (jCfgV2 kOpen nttLog) F (fun _ => tag) (fun _ => 23) (fun k => jPk_hPm tag ioIn ioOut checkOpening Rp k) bdig0 hRs
    (jcInst_hdH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    (jcInst_hnBH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd)
    _ (jcInst_srcRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd d0)

end Inst

/-! ## Non-vacuity -/

section NonVac

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH
