/-
Profile J v2 (D109), the S bundle's OUT-C covers, part 42: **`hdecO` AT S, DISCHARGED** (the coordinator's ruling of
2026-12-08: the OUT-C decoder returns a canonical core with the stage's slot shape; it may not stay a final premise).

* **`decOutS_canon`**: on every oracle, a successful run of S's OUT-C decoder by queries `DecOutS.decOutS` returns a
  segment whose core is canonical (`Block.CoreCanon`) and has OUT-C's geometry shape (`Block.CoreShape` at
  `gOut (cfg.pubAt s)`); from the decoder's definition: `decOutS_run` (its run is `decodeJointOut`),
  `OutWire.decodeJointOut_spec` (an accepted decode is an accepted `decodeStage`), `RunPvO.jcspo_dec_shape`;
* **`sRS_decodeOut_canon`**: the same for the run record `FinASJ.sRS` read at any statement (its `decodeOut` field is
  `decodeJointOut`'s `toOption` with the attachment projected to its bytes);
* **`hdecO_S`**: `SWOutSdS.hcOutSd_S`'s input `hdecO` exactly as stated there (canonical core and
  `StageFS.SlotsShape (voS cfg s.verdict).bp.geom`), with no premise.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the decode-to-shape implication is not vacuous: at a concrete stage
geometry with no slots, a concrete segment with the empty canonical core meets the conclusion's shape (`CoreShape`'s
slot count `0`); failure control: a core with one slot does not meet the slot-count conjunct.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSdS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOutS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWDecO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (StageSeg StageGeom)
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.J ZK60.J.Run
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (icsDS viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS)

/-- **An accepted `decodeJointOut` returns a canonical core of the geometry's shape** (any geometry with as many slots
as terms, any expander). -/
theorem decodeJointOut_canon (g : StageGeom) (hgt : g.g.slots.length = g.g.terms.length) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8)) (binding start : Dig) (bytes : List UInt8)
    (y : StageSeg × OutWire.DecodedOutAttachment × Dig)
    (h : (OutWire.decodeJointOut g J expand binding start bytes).toOption = some y) :
    Block.CoreCanon y.1.core ∧ Block.CoreShape g.g y.1.core := by
  cases hx : OutWire.decodeJointOut g J expand binding start bytes with
  | error e =>
    rw [hx] at h
    simp [Except.toOption] at h
  | ok r =>
    rw [hx] at h
    simp only [Except.toOption, Option.some.injEq] at h
    subst h
    obtain ⟨plain, hplain, -, -⟩ := OutWire.decodeJointOut_spec _ _ _ _ _ _ r.1 r.2.1 r.2.2 hx
    exact jcspo_dec_shape hgt hplain

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- OUT-C's geometry at S has as many slots as terms. -/
theorem gOut_gt (s : ClsStmt Hdr) : (gOut (cfg.pubAt s)).g.slots.length = (gOut (cfg.pubAt s)).g.terms.length :=
  rfl

/-- **S's OUT-C decoder by queries returns a canonical core of OUT-C's shape** at every oracle. -/
theorem decOutS_canon (G : QB Lq → Dig) (s : ClsStmt Hdr) (raw : List UInt8) (a c : Dig)
    (y : StageSeg × OutWire.DecodedOutAttachment × Dig) (h : (decOutS Lq cfg s raw a c).run G = some y) :
    Block.CoreCanon y.1.core ∧ Block.CoreShape (gOut (cfg.pubAt s)).g y.1.core := by
  rw [decOutS_run] at h
  exact decodeJointOut_canon _ (gOut_gt cfg s) _ _ _ _ _ _ h

/-- **S's run record's OUT-C decoder returns a canonical core of OUT-C's shape** at every oracle and statement. -/
theorem sRS_decodeOut_canon (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig)
    (y : StageSeg × List UInt8 × Dig)
    (h : (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y) :
    Block.CoreCanon y.1.core ∧ Block.CoreShape (gOut (cfg.pubAt s)).g y.1.core := by
  have h0 : ((ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.runStepsR lrV2 (liftH G) (cfg.pubAt s)).decodeOut raw a c).map
      (fun r => (r.1, r.2.1.bytes, r.2.2)) = some y := h
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h0
  have hj : (OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag
        (gOut (cfg.pubAt s))) a c raw).toOption = some o := ho
  have hy : y.1 = o.1 := (congrArg Prod.fst hoe).symm
  rw [hy]
  exact decodeJointOut_canon _ (gOut_gt cfg s) _ _ _ _ _ _ hj

/-- **`hdecO` AT S, DISCHARGED**: `SWOutSdS.hcOutSd_S`'s input `hdecO`, exactly as stated there, with no premise. -/
theorem hdecO_S : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig)
    (y : StageSeg × List UInt8 × Dig),
    (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
      Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core := by
  intro s G raw a c y h
  have hcs := sRS_decodeOut_canon Lq hL20 cfg s G raw a c y h
  exact ⟨hcs.1, hcs.2.1, hcs.2.2.1⟩

end AtS

/-! ## Non-vacuity -/

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFix (fxGeom fxCore)

/-- Premises: the conclusion's slot shape at a concrete geometry (`SBFix.fxGeom`, no slot) holds of the concrete core
`SBFix.fxCore` (so `hdecO_S`'s conclusion is satisfiable, not `False`). Failure control: the same core with one slot
added does not meet it (the slot count is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Block.Core
  premises c := StageFS.SlotsShape fxGeom c
  honestAccepts c := ¬ StageFS.SlotsShape fxGeom { c with slots := [⟨Fp2.zero, [], []⟩] }

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxCore, ⟨rfl, fun i p s t _ h _ => ?_⟩, fun h => ?_⟩
  · simp [fxGeom] at h
  · have h1 := h.1
    simp [fxGeom] at h1

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWDecO
