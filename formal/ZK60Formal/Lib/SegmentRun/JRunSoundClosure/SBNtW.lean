/-
Profile J v2 (D109), lane J7b, the census data `co` at S on the recording census replay (`SBCz2.J7CenOpZ2`): **the
replay's no-trace and root-reader fields at S's twin replay `P2S`**, transferred from the reduction lane's gated facts.

* **`hPreNT2S`** (`J7CenOpZ2.hPre_no_trace` at `P2S`): `RedDcI.noTraceC_S` (NoTraceC at the reduction lane's replay
  `PreOCS Lq cfg (kcS ..)`) through `SBCoT.preOf_P2S`.
* **`hPreW2S`** (`J7CenOpZ2.hPreW` at `P2S`, reader `rt := RootFS.rtRootS cfg.pubAt A`): `RootFS.preWCS` at
  `preOf (P2S ..)`. The field is guarded by `¬ PredWR qa rt`, the smaller event; `RootPw.preWCS'` is the same fact
  under `¬ PredWR' qa rt` (a stronger hypothesis), so the field is met by `preWCS` itself. The single prediction
  event charged by the census bound is `PredWR' qa rt` inside `SBUz2.XcZ2`, at this same `rt`.

Premises, all public or the adversary's budget: `Lq < 2^64`, `2^20 ≤ Lq`, the run domain pin
`cfg.domain = jRunDomainBytes`, the header pin `JHdrPinS cfg.hw`, and `A.Bounded qa`. No premise carries a conclusion.
No probability bound; the constant is untouched. Every object is S's (`cfg.pubAt`, `viDS`, `pDS`, `icsDS`, `P2S`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the reduction lane's (`RedDcI`: the `pcs-vec` absorb meets `LabOK`;
failure control: the `joint-classifier-final-part-count` absorb does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedDcI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCoT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RootFS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCzS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBNtW

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 preOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCoT (P2S preOf_P2S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fit2S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (kJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RootFS (rtRootS preWCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (s2J)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (forestJ1 noCollB traceBindAbs traceFirstFromSq)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **`hPre_no_trace` at S's twin replay** (`RedDcI.noTraceC_S` through `SBCoT.preOf_P2S`). -/
theorem hPreNT2S (hL64 : Lq < 2 ^ 64) (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw) :
    ∀ o G t (ht : t < ((preOf (P2S Lq hL20 cfg) o).runLog G).2.length) (P : List (QB Lq × Dig)),
      noCollB (P ++ ((preOf (P2S Lq hL20 cfg) o).runLog G).2.take t) = true →
      ((preOf (P2S Lq hL20 cfg) o).runLog G).2[t].1 ∉
        (P ++ ((preOf (P2S Lq hL20 cfg) o).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := Lq) (kJS cfg) (fitJS hL20))
        (P ++ ((preOf (P2S Lq hL20 cfg) o).runLog G).2.take t) ((preOf (P2S Lq hL20 cfg) o).runLog G).2[t].1
          = none ∧
      traceFirstFromSq (kJS cfg) (forestJ1 (L := Lq) (kJS cfg) (fitJS hL20))
        (P ++ ((preOf (P2S Lq hL20 cfg) o).runLog G).2.take t) ((preOf (P2S Lq hL20 cfg) o).runLog G).2[t].1
          = none := by
  rw [preOf_P2S]
  exact RedDcI.noTraceC_S Lq cfg hL64 hL20 hdom hp

/-- **`hPreW` at S's twin replay**, reader `rtRootS cfg.pubAt A` (`RootFS.preWCS` at `preOf (P2S ..)`). -/
theorem hPreW2S {K' : Type} [Field K'] [Algebra GF K'] (U : K')
    (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) :
    ∀ s G, (A.run G).1 = s →
      ∀ (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
        (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
        (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      ¬ PredWR qa (rtRootS cfg.pubAt A) (((advF A).bind (fun fs => preOf (P2S Lq hL20 cfg) (s, fs))).runLog G).2 →
      Vw2AS (cfg.pubAt s).tags Lq (fit64S hL20) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes (fit2S hL20)
          (((advF A).bind (fun fs => preOf (P2S Lq hL20 cfg) (s, fs))).runLog G).2 fr.nextRoot =
        Vw2AS (cfg.pubAt s).tags Lq (fit64S hL20) U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes
          (fit2S hL20) ((advF A).runLog G).2 fr.nextRoot :=
  preWCS U (fit2S hL20) (fit64S hL20) cfg.key cfg.domain cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg) A qa hA
    (preOf (P2S Lq hL20 cfg))

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedDcI.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedDcI.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBNtW
