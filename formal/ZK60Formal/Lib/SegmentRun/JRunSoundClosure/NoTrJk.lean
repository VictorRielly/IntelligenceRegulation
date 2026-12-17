/-
Profile J v2 (D109), the reduction lane: **every key S's verifier hashes with is separated from the census (joint)
key** at the deployed configuration, from the pinned v2 keys (`JDeployedConfigS.hkeys`); no premise.

* **`keySepJS cfg`**: the stage tag (`KeySep … (some cfg.P₀.jointKey)`), every tower role tag (likewise), the run key
  and the block (tower transcript) key are all different from `some cfg.P₀.jointKey`;
* `tagK_ne_joint`, `roleK_ne_joint`: a key of the stage tag / of a role tag is not `some cfg.P₀.jointKey`.

Used for the census key clause (the census forest admits only `some kJ` links) and reusable by other lanes.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the separation holds at the pinned keys (`keySepJ_pins`); failure
control: the joint key is not separated from itself (`KeySep` at a tag whose leaf key IS the joint key fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeysQ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrJk

open ZK60 ZK60.Exec ZK60.ProtocolClassify ZK60.J
open ZK60.B6b.TowerExec (Role)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.HonestShield (KeySep)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (TagK)

/-- **The separation at the pinned keys** (closed, decided on the literals). -/
theorem keySepJ_pins : KeySep jV2StageTag (some jJointOpeningTranscript)
    ∧ (∀ r, KeySep (jV2TowerTags r) (some jJointOpeningTranscript))
    ∧ some jV2StageTranscript ≠ some jJointOpeningTranscript
    ∧ (some jV1OpeningTranscript : Option Dig) ≠ some jJointOpeningTranscript := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, fun r => ?_, by decide, by decide⟩
  cases r <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **THE KEY SEPARATION AT S FROM THE JOINT KEY.** -/
theorem keySepJS (cfg : JDeployedConfigS Hdr PB Θ R) : KeySep cfg.P₀.stageTag (some cfg.P₀.jointKey)
    ∧ (∀ r, KeySep (cfg.P₀.towerTags r) (some cfg.P₀.jointKey))
    ∧ cfg.key ≠ some cfg.P₀.jointKey
    ∧ (some cfg.P₀.blockKey : Option Dig) ≠ some cfg.P₀.jointKey := by
  rw [cfg.hkeys.stageTag, cfg.hkeys.towerTags, cfg.hkeys.key, cfg.hkeys.blockKey, cfg.hkeys.jointKey]
  exact keySepJ_pins

theorem tagK_ne_sep (tag : MTag) (k0 : Option Dig) (h : KeySep tag k0) : ∀ k, TagK tag k → k ≠ k0 := by
  rintro k (rfl | rfl | rfl)
  · exact h.col_ne_key
  · exact h.leaf_ne_key
  · exact h.node_ne_key

/-- A key of the stage tag is not the joint key. -/
theorem tagK_ne_joint (cfg : JDeployedConfigS Hdr PB Θ R) : ∀ k, TagK cfg.P₀.stageTag k → k ≠ some cfg.P₀.jointKey :=
  tagK_ne_sep _ _ (keySepJS cfg).1

/-- A key of a tower role tag is not the joint key. -/
theorem roleK_ne_joint (cfg : JDeployedConfigS Hdr PB Θ R) (r : Role) :
    ∀ k, TagK (cfg.P₀.towerTags r) k → k ≠ some cfg.P₀.jointKey :=
  tagK_ne_sep _ _ ((keySepJS cfg).2.1 r)

/-! ## Non-vacuity -/

/-- The control tag: every key the joint key. -/
def jTag : MTag := ⟨some jJointOpeningTranscript, some jJointOpeningTranscript, some jJointOpeningTranscript⟩

theorem jTag_fail : ¬ KeySep jTag (some jJointOpeningTranscript) := fun h => h.leaf_ne_key rfl

/-- Honest: the pinned keys are separated from the joint key; control: a tag keyed by the joint key is not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := KeySep jV2StageTag (some jJointOpeningTranscript) ∧ ¬ KeySep jTag (some jJointOpeningTranscript)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, keySepJ_pins.1, jTag_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrJk
