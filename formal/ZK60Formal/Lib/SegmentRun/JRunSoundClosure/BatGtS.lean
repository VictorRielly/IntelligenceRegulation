/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 5: **the rung gate `hgate`
at S on every trace**, so `BatPbS.rec0_SE2`'s gate premise is discharged.

* **`passRep_S`**: `SBGateS.PassRepG` at S's recording pass `vOCS … (P.run G)` at every block, on every trace at `G`
  of S's families read at the prover's statement (`BatPo.passRep_ofG` with `SBHBr.replaysS`'s run equations);
* **`gate_S`**: the rung gate `RungGJ.GateR` at S's recording pass with S's parameters `jpS cfg sJ`, cap `nBS cfg sJ`
  and span `BatHdS.loGS`, `BatHdS.hiGS` (the `.first` window's gate, `BatHdS.hdwF`), any rekey predicate that is
  `false` everywhere, any key (`SBGateS.gateR_of_traceG`; `loJ = loGS`, `hiJ = hiGS` by `SBHBr.rtSJ_hdrLen`);
* **`gate_SE2`**: the same gate at the FINAL pass `RDSe2.vOCSE2` (its output keeps `vOCS`'s `JOut`s and per-block
  operations);
* **`rec0_SE2T`**: `BatPbS.rec0_SE2` at `lo := loGS`, `hi := hiGS` with the gate discharged: block `k`'s record in
  the final pass is the terminal part's, on every trace.

Premises: `hL20`, `hL64`, `hhf` (the pinned header words fit, as in `SBHBr.hBrS`), `h0 : o0.1.1 = []` (the default
output), the trace `T`; none carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatPb`'s (a default output without operations fails every positive
lower bound, an output with one operation meets lower bound `1`; failure control at lower bound `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPbS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA decFrameOCA decFrameOCA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_pos iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFaJ (Fa)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (loJ hiJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBGateS (PassRepG gateR_of_traceG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ rtSJ_hdrLen vOCS nBS hdrLenS fHS blkRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (loGS hiGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatPbS (termPS rec0_SE2)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R0 : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R0)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- S's trace at `G` of S's families read at the prover's statement (`SBHBr.replaysS`'s). -/
abbrev TrGS (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig) : Type :=
  JTraceG (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (sRS cfg (icsDS hL20 cfg) (P.run G).1)
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (fun G => sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1 G)
    (jpS cfg sJ) (laterChainR lrV2) (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (fHS cfg sJ) blocks (aSg P) G

include hhf in
/-- **`PassRepG` at S's recording pass** (module header). -/
theorem passRep_S (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G)
    (j : ℕ) (hj : j < blocks) :
    PassRepG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (R := sRS cfg (icsDS hL20 cfg) (P.run G).1)
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1) (rtSJ Lq hL20 cfg hhf (P.run G).1) (fun _ => 23) T
      o0 ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G) j hj :=
  BatPo.passRep_ofG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (R := sRS cfg (icsDS hL20 cfg) (P.run G).1) (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (rtSJ Lq hL20 cfg hhf (P.run G).1) G (auLeaf (lrV2OC (L := Lq)).oc) rcCx0 (cfg.pubAt (P.run G).1)
    (decOS Lq cfg (P.run G).1) (decFrameOCA lrV2OC (cfg.pubAt (P.run G).1)) (decOut (P.run G).1) (nBS cfg sJ) d0
    (firstOCTA lrV2OC (cfg.pubAt (P.run G).1)) o0 rfl rfl rfl rfl rfl
    (funext fun t => iRL_pos (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G t)
    (funext fun r => funext fun b => funext fun x =>
      iRL_decodeIn lrV2OC (cfg.pubAt (P.run G).1) (icsDS hL20 cfg (P.run G).1) G r b x)
    (funext fun j => funext fun r => funext fun b => funext fun q =>
      (decFrameOCA_run lrV2OC G (cfg.pubAt (P.run G).1) j r b q).symm)
    (blkRepS Lq hL20 cfg sJ d0 (P.run G).1) T j hj

include hhf in
/-- **THE RUNG GATE AT S'S RECORDING PASS ON EVERY TRACE** (module header). -/
theorem gate_S (hL64 : Lq < 2 ^ 64) (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks) (Rk : List UInt8 → Bool) (hRk : ∀ l, Rk l = false)
    (kR : Option Dig) :
    GateR (L := Lq) Rk kR (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
      ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G) := by
  have h := gateR_of_traceG (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (R := sRS cfg (icsDS hL20 cfg) (P.run G).1) (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (P.run G).1)
    (rtSJ Lq hL20 cfg hhf (P.run G).1) jCntA jCntH (jpS_hdefA cfg sJ) (jpS_hdefH cfg sJ)
    (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (P.run G).1 G' k raw b p fr fin h)
    (by omega) hL64 T (fun j hj => sRS_hfitB cfg (icsDS hL20 cfg) hL20 sJ (P.run G).1 G _ _ _ _ _ (T.blk j hj))
    (nBS cfg sJ) (fun _ => le_rfl) Rk hRk kR o0 ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G) k hk
    (fun j hj _ => passRep_S Lq hL20 cfg hhf sJ decOut d0 o0 G P T j hj)
  have e1 : loJ (rtSJ Lq hL20 cfg hhf (P.run G).1) (jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH) = loGS cfg sJ :=
    funext fun j => rtSJ_hdrLen Lq hL20 cfg hhf sJ (P.run G).1 j
  have e2 : hiJ (rtSJ Lq hL20 cfg hhf (P.run G).1) (jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH) = hiGS cfg sJ :=
    funext fun j => rtSJ_hdrLen Lq hL20 cfg hhf sJ (P.run G).1 (j + 1)
  rw [e1, e2] at h
  exact h

include hhf in
/-- **THE RUNG GATE AT THE FINAL PASS `vOCSE2`** (module header). -/
theorem gate_SE2 (hL64 : Lq < 2 ^ 64) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (G : QB Lq → Dig)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ) (hk : k < blocks)
    (Rk : List UInt8 → Bool) (hRk : ∀ l, Rk l = false) (kR : Option Dig) :
    GateR (L := Lq) Rk kR (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G) := by
  rw [vOCSE2_run, vOCSE_run]
  exact gate_S Lq hL20 cfg hhf sJ decOut d0 o0 hL64 G P T k hk Rk hRk kR

/-- S's span start is positive. -/
theorem loGS_pos (k : ℕ) : 0 < loGS cfg sJ k := by
  unfold loGS hdrLenS
  omega

include hhf in
/-- **`hrec0` AT THE FINAL PASS ON EVERY TRACE** (module header): `BatPbS.rec0_SE2` with the gate discharged. -/
theorem rec0_SE2T (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = []) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (G : QB Lq → Dig) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (T : TrGS Lq hL20 cfg sJ P G) (k : ℕ)
    (hk : k < blocks) :
    ∃ (fr : Core × Option (List UInt8)) (sc : BlockSrc × List Fp2 × List Fp2) (tM : Tr) (opsK : List Op),
      ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.1.1.getD k o0
        = ((opsK ++ jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
            ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ((termPS Lq cfg sJ k fr sc tM).run G).1))
      ∧ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (P.run G)).run G).2.getD k []
        = ((termPS Lq cfg sJ k fr sc tM).run G).2
      ∧ Fa G cfg.domain cfg.key (vOCS Lq cfg sJ decOut d0 o0 (P.run G))
          (tM, opsK ++ (jStageOps k ((cfg.pubAt (P.run G).1).blockDigest k) ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr)) :=
  rec0_SE2 Lq hL20 cfg sJ decOut d0 o0 nE kO nT dT dA dP (P.run G) G k hk (fun _ => false) none (loGS cfg sJ)
    (hiGS cfg sJ) (loGS_pos cfg sJ k) h0
    (gate_SE2 Lq hL20 cfg hhf sJ decOut d0 o0 hL64 nE kO nT dT dA dP G P T k hk (fun _ => false) (fun _ => rfl) none)

/-! ## Non-vacuity -/

/-- `BatPb`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatPb.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatPb.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS
