/-
Profile J v2 (D109), the reduction lane, item 4: **`hcan` from `decOS`'s definition**: every segment S's IN-C decoder
by queries returns has a canonical core and canonical closes.

`FinalCSJ3` (and `FinalCSJ2`, `FinalCSJ`, `FarDepJ`) name
`hcan : ∀ s G r b x y, (decOS Lq cfg s r b x).run G = some y → Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes,
Block.HidingCanon z`. The decoder's run is the leaf-rule decoder `decodeInstalledJInR lrV2` shaped by `DecIO.shapeIn`
(`InNdSJ.decInJS_run`); an accepted joint IN-C segment is `decodeStage`'s output on some plain bytes
(`J.Run.decodeJointIn_stage`); `decodeStage`'s cores are canonical (`Stages.RunPvO.jcspo_dec_shape`, at a geometry with
as many slots as terms) and its closes are canonical (`StageOpen.CanX.jso_decodeStage_closes`).

* **`shapeIn_some_ok`**: a shaped answer comes from an accepted decode with that segment, root and end;
* **`gIn_gtS`**: S's IN-C geometry has as many slots as terms;
* **`hcanS`**: `hcan` at S, no premise.

No premise carries a conclusion. No probability bound; no constant moves.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's deployed configuration (`SWTr.fxCfgS`): an error answer shapes
to nothing, so `shapeIn_some_ok`'s premise is not met by every answer; honest: S's IN-C geometry's slot and term
counts agree at a fixture statement (`gIn_gtS`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecIO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HcanS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (shapeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (decInJS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (decOS viDS pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX (jso_decodeStage_closes)

/-- **A shaped answer comes from an accepted decode** with that segment, root and end. -/
theorem shapeIn_some_ok (Vi : IncV) (p : RtPart) (r : Except String (StageSeg × Dig × Dig))
    (y : JInSeg Vi p × Dig × Dig) (h : shapeIn Vi p r = some y) : r = .ok (y.1.1, y.2.1, y.2.2) := by
  cases r with
  | error e => simp [shapeIn] at h
  | ok v =>
    obtain ⟨seg, root, e⟩ := v
    simp only [shapeIn] at h
    split_ifs at h with hs
    cases h
    rfl

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's IN-C geometry has as many slots as terms. -/
theorem gIn_gtS (s : ClsStmt Hdr) : (gIn (cfg.pubAt s)).g.slots.length = (gIn (cfg.pubAt s)).g.terms.length :=
  rfl

/-- **`hcan` AT S**: every segment S's IN-C decoder by queries returns has a canonical core and canonical closes. -/
theorem hcanS : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
    Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z := by
  intro s G r b x y h
  unfold decOS at h
  rw [decInJS_run] at h
  have hok := shapeIn_some_ok _ _ _ y h
  unfold ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.decodeInstalledJInR at hok
  obtain ⟨plain, hp⟩ := decodeJointIn_stage _ _ _ _ _ _ _ _ _ _ _ _ _ hok
  exact ⟨(jcspo_dec_shape (gIn_gtS cfg s) hp).1, jso_decodeStage_closes hp⟩

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises (failure control): at S's deployed configuration an error answer shapes to nothing, so
`shapeIn_some_ok`'s premise is not met by every answer. Honest: S's IN-C geometry's slot and term counts agree at the
fixture statement (`gIn_gtS`, the count `hcanS` uses). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := shapeIn (viDS fxCfgS) (pDS fxCfgS) (.error "") = none
  honestAccepts s := (gIn (fxCfgS.pubAt s)).g.slots.length = (gIn (fxCfgS.pubAt s)).g.terms.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, rfl, gIn_gtS fxCfgS ⟨(), zeroDig, 0⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HcanS
