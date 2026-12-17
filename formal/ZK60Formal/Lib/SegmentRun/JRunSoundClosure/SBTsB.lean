/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 1 (part c, the record): **an
accepting terminal twin's record at block `j` is its first rung's replay record followed by its later chain's
record**, and at the leaf authenticator the later chain's record is the three later rungs' operations at pinned values
(the block's recorded tower, read by the `.later` window).

* **`termT_split`** (generic in the authenticator `au` and the first rung `F`): once the tower bytes decode, the bind
  accepts and the first rung's recording replay returns `b2`, the terminal twin's record IS the replay's record, then
  the later chain's record from `b2` at the decoded W2 root and tail (`BatRecT.termT_pfx`'s equality form);
* **`termT_splitP`** (at the leaf authenticator `auLeaf lo.oc`): with the later chain accepting, the record is the
  replay's record, then W2's and W3's `lStps` operations and BASE's `bStps` operations at values satisfying the pure
  rung equations (`replayR`, `verifyBaseR`) and `PinR` at both later rungs (`SBBp.chainT_recP`).

Premises: the run's own equations and the authenticator's keys (`hau`, `hK`). None carries a conclusion. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBBp`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBTsB

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.Exec.Block (Core)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermOCHT jcTermTowerOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (wBind_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecT (wOBind_rec_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)

section Term

variable {L : ℕ} (Gr : QB L → Dig) {SrcC FP : Type}

/-- **THE TERMINAL TWIN'S RECORD SPLITS** (module header): first rung's replay record, then the later chain's. -/
theorem termT_split (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r)
    (b2 : Batch)
    (hb2 : ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run
      Gr).1 = some b2) :
    ((jcTermOCHT au tags cfg F nB j fr sc tM).run Gr).2
      = ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run Gr).2
        ++ ((jcLaterChainOCT au tags cfg.nttLog cfg.later (F.w2 sc.1 d.1) b2 d.2).run Gr).2 := by
  unfold jcTermOCHT
  rw [if_pos hcap, wBind_rec]
  refine (List.append_nil _).trans ?_
  unfold jcTermTowerOCHT
  have e1 : ((wLift (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD []))).run Gr).1 = some d := by
    rw [wLift_run]
    exact hd
  rw [wOBind_rec_some Gr _ _ d e1, wLift_run, List.nil_append]
  have e2 : ((wLift (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero)).run Gr).1
      = some r := by
    rw [wLift_run]
    exact hr
  rw [wOBind_rec_some Gr _ _ r e2, wLift_run, List.nil_append]
  rw [wBind_eq Gr _ _ _ _ (wLift_run Gr (jcContextOC cfg.kOpen cfg.later r.2.1)), List.nil_append]
  rw [wOBind_rec_some Gr _ _ b2 hb2]

/-- **AT THE LEAF AUTHENTICATOR, THE RECORD IS THE REPLAY'S, THEN THE THREE LATER RUNGS' OPERATIONS** at values
meeting the pure rung equations and `PinR` (module header). -/
theorem termT_splitP {lr : LeafRule} (lo : LeafOC lr L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP)
    (nB : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr)
    (hcap : sc.2.1.length + sc.2.2.length ≤ nB j) (d : FP × LaterTail)
    (hd : (jcDecTowerOC cfg.later (F.dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run Gr = some d)
    (r : Tr × Dig × List Fp2)
    (hr : (jcBindBlockOC cfg.kOpen tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 cfg.allowZero).run Gr = some r)
    (b2 : Batch)
    (hb2 : ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run
      Gr).1 = some b2) (t' : Tr)
    (hch : ((jcLaterChainOCT (auLeaf lo.oc) tags cfg.nttLog cfg.later (F.w2 sc.1 d.1) b2 d.2).run Gr).1 = some t')
    (Ks : Option Dig → Prop) [DecidablePred Ks] (hau : SBFa.AuK Ks (auLeaf lo.oc) tags) (hK : Ks b2.tr.key) :
    ∃ (b3 b4 : Batch) (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      b3.tr = runOps (liftH Gr) b2.tr (Link.stpsOps (lStps ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2
        d.2.second (idxCnt cfg.later.w2.checks cfg.later.w2.checks) pt2 gens2 (1 + 2 * cfg.later.w2.checks)))
      ∧ b4.tr = runOps (liftH Gr) b3.tr (Link.stpsOps (lStps ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3
        d.2.third (idxCnt cfg.later.w3.checks cfg.later.w3.checks) pt3 gens3 (1 + 2 * cfg.later.w3.checks)))
      ∧ replayR lr (liftH Gr) tags cfg.nttLog ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second = some b3
      ∧ replayR lr (liftH Gr) tags cfg.nttLog ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third
        = some b4
      ∧ verifyBaseR lr (liftH Gr) tags cfg.later.w4 d.2.third.nextRoot b4 d.2.base = some t'
      ∧ PinR lr (liftH Gr) tags ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second pt2 gens2
      ∧ PinR lr (liftH Gr) tags ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third pt3 gens3
      ∧ ((jcTermOCHT (auLeaf lo.oc) tags cfg F nB j fr sc tM).run Gr).2
        = ((F.repT sc.1 ((jcContextOC cfg.kOpen cfg.later r.2.1).run Gr) r.2.2 fr.1.aRoot fr.1.hRoot d.1).run Gr).2
          ++ (Link.stpsOps (lStps ⟨cfg.later.w2, cfg.later.w3⟩ (F.w2 sc.1 d.1) b2 d.2.second
                (idxCnt cfg.later.w2.checks cfg.later.w2.checks) pt2 gens2 (1 + 2 * cfg.later.w2.checks))
            ++ (Link.stpsOps (lStps ⟨cfg.later.w3, cfg.later.w4⟩ d.2.second.nextRoot b3 d.2.third
                (idxCnt cfg.later.w3.checks cfg.later.w3.checks) pt3 gens3 (1 + 2 * cfg.later.w3.checks))
              ++ Link.stpsOps (bStps cfg.later.w4 d.2.third.nextRoot b4 d.2.base
                (idxCnt cfg.later.w4.checks cfg.later.w4.checks)))) := by
  obtain ⟨b3, b4, pt2, pt3, gens2, gens3, h3, h4, hr2, hr3, hB, hp2, hp3, -, -, -, -, hrec⟩ :=
    SBBp.chainT_recP Gr lo tags cfg.nttLog cfg.later (F.w2 sc.1 d.1) b2 d.2 t' hch Ks hau hK
  refine ⟨b3, b4, pt2, pt3, gens2, gens3, h3, h4, hr2, hr3, hB, hp2, hp3, ?_⟩
  rw [termT_split Gr (auLeaf lo.oc) tags cfg F nB j fr sc tM hcap d hd r hr b2 hb2, hrec]

end Term

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBBp`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBBp.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBBp.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBTsB
