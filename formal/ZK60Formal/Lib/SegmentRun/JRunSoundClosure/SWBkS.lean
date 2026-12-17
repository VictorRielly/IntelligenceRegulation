/-
Profile J v2 (D109), the S bundle's block premise `hBlkS`, part 2: **the block's value and both caps at S**.

* **`blk_val`** (generic): block `j`'s projected twin computation returns the stage absorbs, the frame's operations
  and the tower's operations at the run's own source claims and terminal transcript (`SWAnL.tmA`), whatever the caps;
* **`capsBlkS`**: at S (`jpS`, `nBS`, any authenticator, digests, tower data and first rung), on every frame S's decoder
  (`SBAuS.decFrameOCA lrV2OC` at ANY statement) returns, the frame's operations and the tower's operations at the run's
  values are both within the cap `nBS j = 1551`: `SBHs2.blkS_count` (the block's `1553` operations) with `blk_val` and
  `SBHs2.nBS_c` (`blk_trpT`'s `hcap1`, `hcap2`).

Named premise: `hd0` (the default source value's lengths, public; met by `SBHs2.d0F`). No premise carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBHs2`'s (the default `d0F` meets `hd0`; failure control: one value
fewer does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBkT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcBlkOCT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)

/-! ## 1. The block's value -/

section Val

variable {L : ℕ} {FP : Type}

/-- **The block's value**: the stage absorbs, the frame's operations and the tower's operations at the run's own source
claims and terminal transcript. -/
theorem blk_val (H : QB L → Dig) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2)
    (termT : ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((prj (jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) termT j fr t)).run H).1
      = jStageOps j (bdig0 j) ++ (jcPreOps J (fun _ => 23) j fr
        ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
          ((prj (termT j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).run H)) := by
  rw [prj_jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) termT (fun j fr sc t => prj (termT j fr sc t))
    (fun _ _ _ _ => rfl) j fr t]
  simp only [jcBlkOC, OC.run_bind, OC.run]
  rfl

end Val

/-! ## 2. Both caps at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ : ClsStmt Hdr)

/-- **BOTH CAPS AT S**: on every frame S's decoder returns, the frame's and the tower's operations (at the run's
values) are within `nBS j`. -/
theorem capsBlkS (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    (jcPreOps (jpS cfg sJ) (fun _ => 23) j d.1).length ≤ nBS cfg sJ j
      ∧ (jTowerOps d.1.1.aRoot d.1.1.hRoot (tmA G (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 j d.1 t).1.2.1
          (tmA G (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 j d.1 t).1.2.2
          ((prj (jcTermOCHT au tags bc F (nBS cfg sJ) j d.1 (tmA G (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 j d.1 t).1
            (tmA G (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 j d.1 t).2)).run G)).length ≤ nBS cfg sJ j := by
  have hc := (SBHs2.blkS_count Lq cfg sJ au bdig0 d0 hd0 tags bc F s' G j raw b p d h t).2
  unfold blkOCJT at hc
  rw [blk_val] at hc
  rw [SBHs2.nBS_c cfg sJ j]
  simp only [List.length_append] at hc
  have h2 : (jStageOps j (bdig0 j)).length = 2 := rfl
  omega

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBHs2.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBHs2.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkS
