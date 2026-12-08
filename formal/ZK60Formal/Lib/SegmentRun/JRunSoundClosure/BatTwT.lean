/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 10 (generic): **the terminal
part's tower decode and bind at an accepted block stage** (`BatTwW.towHd_termSW`'s `hd`, `hr`, and its tower
acceptance `hv`, at the stage's frame, source claims and transcript).

* **`tow_runG`**: a stage `Bk` accepted at the block tower `jBlockTowerG (liftH G) lc tags cfg (F.fH (liftH G))` has
  tower bytes `Bk.fr.2 = some Bk.proof`; its generic tower verifier accepts (`towerVerifyG … (F.fH (liftH G) Bk.sc.1)
  Bk.tM … Bk.proof = some tr'`, `SBVer.jBlockTowerG_verify`); the recording decode `jcDecTowerOC cfg.later (F.dec
  Bk.sc.1 aR hR) (Bk.fr.2.getD [])` returns the decoded first rung and tail (`BridgeH.Base.jcDecTowerOC_run`,
  `FirstOC.dec_fun`, `BatAccG.towerVerifyG_first`), and the recording bind `jcBindBlockOC cfg.kOpen Bk.tM …` returns
  (`TermPrim.jcBindBlockOC_run`);
* **`tM_traceG`** (on a trace): the stage's transcript after `M` is the fresh replay of the header operations
  `preOpsG k ++ (jStageOps k ++ jcPreOps J mS k fr)` (`SBTrace.jc_tMG`, `BatSrcT.stage_trG`), so `towHd_termSW`'s
  `htM` holds at the stage's own transcript.

Premises: the stage itself; for `tM_traceG` the trace layer's `MaskOps` / `hgeom` / `hdecS` (as `jst_opsG`); none
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBTrace`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSrcT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatAccG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwTerm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPrim
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwT

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role LaterTail decodeTower bindBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (JTraceG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcBindBlockOC_run)

section Blk

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The accepted stage's tower: bytes, generic verifier, recording decode and bind** (module header). -/
theorem tow_runG (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (F : FirstOCT L SrcC FP)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps (liftH G) J) (jBlockTowerG (liftH G) lc tags cfg (F.fH (liftH G))) segs binding k
      tr c tr' c') :
    Bk.fr.2 = some Bk.proof
      ∧ towerVerifyG (liftH G) lc tags cfg (F.fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
          Bk.sc.2.2 Bk.proof = some tr'
      ∧ (∃ (fp : FP) (tail : LaterTail),
          (jcDecTowerOC cfg.later (F.dec Bk.sc.1 Bk.fr.1.aRoot Bk.fr.1.hRoot) (Bk.fr.2.getD [])).run G
            = some (fp, tail)
          ∧ decodeTower cfg.later ((F.fH (liftH G) Bk.sc.1).decode Bk.fr.1.aRoot Bk.fr.1.hRoot) Bk.proof
            = some (fp, tail))
      ∧ ∃ r : Tr × Dig × List Fp2,
          (jcBindBlockOC cfg.kOpen Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 cfg.allowZero).run G
            = some r := by
  have hfr : Bk.fr.2 = some Bk.proof := Bk.htd
  have h1 : ZK60.B6b.towerVerify (jBlockTowerG (liftH G) lc tags cfg (F.fH (liftH G))) Bk.fr.1.aRoot Bk.fr.1.hRoot
      (Bk.sc.1, Bk.sc.2.1, Bk.sc.2.2) Bk.proof Bk.tM = some tr' := Bk.htower
  rw [jBlockTowerG_verify] at h1
  obtain ⟨fp, tail, trial, parent, ws, b2, hd, hb, -⟩ :=
    BatAccG.towerVerifyG_first (liftH G) lc tags cfg _ _ _ _ _ _ _ _ h1
  refine ⟨hfr, h1, ⟨fp, tail, ?_, hd⟩, ⟨(trial, parent, ws), ?_⟩⟩
  · rw [jcDecTowerOC_run, F.toFirstOC.dec_fun G, hfr, Option.getD_some]
    exact hd
  · rw [jcBindBlockOC_run]
    exact hb

end Blk

section Sched

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **The stage's transcript after `M` is the fresh replay of its header operations** (module header). -/
theorem tM_traceG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (hM : SBTrace.MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (SBTrace.preOpsG Rt mS T k ++ (jStageOps k (Rt.bdig G k) ++ BlkRep.jcPreOps J mS k (T.blk k hk).fr)) := by
  have hsl := (hdecS G k _ _ _ _ _ (T.blk k hk).hdec).1
  rw [SBTrace.jc_tMG (liftH G) J mS hM _ (R G) (segs G) _ k _ _ _ _ (T.blk k hk)
    (fun i hi => hgeom k i (by rw [← hsl]; exact hi)), ← BatSrcT.stage_trG Rt mS hM hgeom hdecS T k hk,
    ← runOps_append, List.append_assoc]

end Sched

/-! ## Non-vacuity -/

/-- `SBTrace`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBTrace.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBTrace.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwT
