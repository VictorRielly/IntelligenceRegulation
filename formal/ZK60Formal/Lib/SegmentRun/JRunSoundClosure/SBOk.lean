/-
Profile J v2 (D109), lane J7b, the census data `co` at S, toward `hposE` / `hrep`: **the recording joint
verification's record has the census run shape on EVERY run** (accepted or refused), so the census operations parse
whole-stepped under the census rule on every run, not only on accepting ones.

* **`okR_fjT`**: the recording joint first rung `SBFjT.firstJointOCAT` records the run shape `SWTwB.rsRep sJ`, or a
  prefix of it (`SWTwA.OkR`), and an accepted rung returns a batch that allows zero draws (the twin of
  `SWTwB.okR_replay`);
* **`okR_jVerT`**: the recording joint verification `SBRb2.jVerT` records `SBZc.nsCen J.later` or a prefix of it
  (`okR_fjT`, then `SWTwB.okR_later`), at public geometry `LatOK J.later`.

Premises: `65536 ≤ L` and the public geometry `LatOK J.later` (at S `SWTwS.latOK_S`). No premise carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBOk

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsRep rsLat LatOK okR_later okR_wLift okR_wRetOpt shR_absAll)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcBatTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointT3Ops)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

section Rec

variable (L : ℕ) (hL : 65536 ≤ L)

include hL in
/-- **THE JOINT FIRST RUNG'S RECORD HAS THE RUN SHAPE `rsRep sJ`, OR A PREFIX OF IT**, on every run. -/
theorem okR_fjT (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) (hc : 0 < sJ.checks) :
    OkR L (firstJointOCAT au tags C sites child ws root fr) (rsRep sJ) (fun b2 => b2.allowZero = true) := by
  unfold firstJointOCAT rsRep
  refine okR_wOGuard L _ fun _ => okR_wOGuard L _ fun _ => ?_
  split
  · exact okR_wRetNone L _ _
  refine okR_wOGuard L _ fun hk => okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_absAll L hL _ fun op hop => ?_)) (fun t0 => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;>
      exact ⟨_, _, rfl, by decide +kernel, by simp [Fp2.toBytes_length]⟩
  refine okR_wOBind L (a := [1]) (okR_of_fullR L (fullR_drawField L hL t0 true) (fun _ _ _ => trivial))
    (fun r1 _ => ?_)
  refine okR_wOBind L (a := List.replicate sJ.rowVars 1)
    (okR_congr L (okR_fold L hL _ _ _ _ _) (by rw [hk])) (fun r2 _ => ?_)
  refine okR_wBindF L (a := []) (fullR_ab L _ _ _ (by
    rw [show (ascii "joint-classifier-w2-root-before-source-columns").length = 46 by decide +kernel,
      List.Vector.toList_length]
    omega)) (fun t3 => ?_)
  refine okR_wOBind L (a := [idxN sJ.checks sJ.checks]) (okR_chIdx L hL t3 _ _ hc) (fun r3 hr3 => ?_)
  refine okR_wOGuard L _ fun hcol => ?_
  refine okR_wOBind L (a := []) (okR_wLift L _ (fun gens => gens.length = (List.zip r3.1 fr.cols).length)
    (fun H a ha => SBRec.jcSrcColsOCA_len H au tags root r2.1 _ a ha)) (fun gens hg => ?_)
  refine okR_wOGuard L _ fun _ => ?_
  refine okR_wBindF L (a := []) (fullR_wOps L _ _ (shR_absAll L hL _ fun op hop => ?_)) (fun t4 => ?_)
  · simp only [jointT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | ⟨g, -, rfl | rfl⟩ <;>
      exact ⟨_, _, rfl, by decide +kernel, by simp [length_le64, Fp2.toBytes_length]⟩
  have hgl : gens.length = sJ.checks := by
    rw [hg, List.length_zip, ← hcol, Nat.min_self, hr3]
  refine okR_wOBind L (a := [1 + 2 * sJ.checks])
    (okR_congr L (okR_draws L hL _ _ _ _ (by
      rw [show (ascii "joint-classifier-w2-bat-weights").length = 31 by decide +kernel]
      omega)) (by rw [hgl])) (fun r5 _ => ?_)
  refine okR_wRetOpt L _ _ (fun b' hb => ?_)
  unfold jcBatTail at hb
  simp only [Option.map_eq_some_iff] at hb
  obtain ⟨w, -, rfl⟩ := hb
  rfl

include hL in
/-- **THE RECORDING JOINT VERIFICATION'S RECORD HAS THE CENSUS RUN SHAPE `nsCen J.later`, OR A PREFIX OF IT**, on
every run. -/
theorem okR_jVerT (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (J : JointGeo) (hG : LatOK J.later)
    (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tl : LaterTail)
    (hc : 0 < sJ.checks) :
    OkR L (jVerT au tags C nL J sites child ws root fr tl) (nsCen J.later) (fun _ => True) :=
  okR_wOBind L (okR_fjT L hL au tags C sites child ws root fr hc)
    (fun b2 hb2 => okR_later L hL au tags nL J.later hG fr.nextRoot b2 tl hb2)

end Rec

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBOk
