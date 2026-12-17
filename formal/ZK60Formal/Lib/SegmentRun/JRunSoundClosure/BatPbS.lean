/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 4: **`hrec0` at S's
recording pass on gated runs**, at the pass `SBHBr.vOCS` and at the final instance's extended pass `RDSe2.vOCSE2`.

* **`hIn_S`**: IN-C's cap at S (`RepSInv.jcInC_countL` at `FarDepSJ.icsDS`): `pass_blk`'s `hIn` is discharged;
* **`rec0_S`**: `BatPb.pass_blkG` at `vOCS` (`vOCJsTG` at the cap `nBS`, the parameters `jpS cfg sJ`, mask count
  `23`, the terminal part `jcTermOCHT (auLeaf lrV2OC.oc) (cfg.pubAt sJ).tags (jCfgV2 ..) (firstOCTA lrV2OC
  (cfg.pubAt b.1)) (nBS cfg sJ)`): under the rung gate at `0 < lo k` with `o0.1.1 = []`, block `k`'s `JOut` is the
  decoded frame's, its record is the terminal part's at `tM` (`BatTwW.towHd_termSW`'s `hrec0` with `nBT := nBS cfg
  sJ`), `tM` is faithful;
* **`firstOCTA_pub`**: S's recording first rung does not read the statement (`rfl`), so the terminal part is the one
  `towHd_termSW` names at `cfg.pubAt sJ`;
* **`rec0_SE2`**: the same at `vOCSE2` (its output is `outE` of `vOCS`'s, which keeps the block outputs, the
  per-block operations and the records, `RDSe2.vOCSE2_run`, `SWPassE.vOCSE_run`): the gate read at the final pass's
  output gives `hrec0` read at the final pass's output.

Named premises: `2^20 ≤ Lq`, the gate (the `.first` heads' own gate, a fact of the pass's output), `0 < lo k`,
`o0.1.1 = []`; none carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatPb`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSInv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv (jcInC_countL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (Fa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS nBS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE outE vOCSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPb (pass_blkG)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R0 : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R0) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

include hL20 sJ in
/-- **IN-C's cap at S** (module header). -/
theorem hIn_S : ∀ a r s, (jBindOps a r ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 s).length ≤ 2 + (jIncPart (pDS cfg)).len := by
  intro a r s
  have hc : (inOpsJ (viDS cfg) (pDS cfg) rcCx0 s).length = (jIncPart (pDS cfg)).len :=
    (jcInC_countL lrV2 (viDS cfg) Lq hL20 (pDS cfg) _ (icsDS hL20 cfg sJ) rcCx0 s).1
  rw [List.length_append, hc]
  simp only [jBindOps, List.length_cons, List.length_nil]
  omega

/-- **S's recording first rung does not read the statement** (module header). -/
theorem firstOCTA_pub (s : ClsStmt Hdr) :
    firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt s) = firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ) := rfl

/-- S's terminal part (`towHd_termSW`'s, at the cap `nBS cfg sJ`). -/
noncomputable abbrev termPS : ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Tr →
    OC (QB Lq) Dig (Tr × List Op) :=
  jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)) (nBS cfg sJ)

include hL20 in
/-- **`hrec0` AT S'S RECORDING PASS ON GATED RUNS** (module header). -/
theorem rec0_S (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : ℕ) (hk : k < blocks)
    (Rk : List UInt8 → Bool) (kR : Option Dig) (lo hi : ℕ → ℕ) (hlo : 0 < lo k) (h0 : o0.1.1 = [])
    (hg : GateR (L := Lq) Rk kR (jpS cfg sJ) (nBS cfg sJ) lo hi o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2.getD k [] = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ Fa G cfg.domain cfg.key (vOCS Lq cfg sJ decOut d0 o0 b)
          (tM, opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr)) :=
  by
  obtain ⟨fr, sc, tM, opsK, e1, e2, e3, e4, -⟩ := pass_blkG G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o0 blocks _ _
    (hIn_S Lq hL20 cfg sJ) k hk Rk kR lo hi hlo h0 hg
  exact ⟨fr, sc, tM, opsK, e1, e2, e3, e4⟩

include hL20 in
/-- **`hrec0` AT THE FINAL INSTANCE'S PASS `vOCSE2`** (module header). -/
theorem rec0_SE2 (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (b : ClsStmt Hdr × JFrames)
    (G : QB Lq → Dig) (k : ℕ) (hk : k < blocks) (Rk : List UInt8 → Bool) (kR : Option Dig) (lo hi : ℕ → ℕ)
    (hlo : 0 < lo k) (h0 : o0.1.1 = [])
    (hg : GateR (L := Lq) Rk kR (jpS cfg sJ) (nBS cfg sJ) lo hi o0 k
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G).2.getD k []
        = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ Fa G cfg.domain cfg.key (vOCS Lq cfg sJ decOut d0 o0 b)
          (tM, opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr)) := by
  rw [vOCSE2_run, vOCSE_run] at hg ⊢
  exact rec0_S Lq hL20 cfg sJ decOut d0 o0 b G k hk Rk kR lo hi hlo h0 hg

/-! ## Non-vacuity -/

/-- `BatPb`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatPb.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatPb.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS
