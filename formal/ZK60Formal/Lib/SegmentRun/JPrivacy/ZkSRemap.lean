/-
Route (b1), D110: **the remap step proved** and the D63 zero-knowledge theorem on admissible inputs with no remap
binder.

* `remapStepJ_holds : ZkSAWit.RemapStepJ`, from `AstAdmJoint.oneStep_of_admModelJ` (the refused-input lane's gated
  lemma). The two statements agree binder for binder (same `o₀`, `hun`, `hstd`, `FM` over the admissible subtype, `hP`,
  the same three counts `K` / `Kc` / `KUJ` and the error of `B1HidJoint.oneStep_of_fsModelJ`), except the form of the
  honest-verifier law: the lemma quantifies over every admissible pair `x, x'` with `x'.1` the stand-in of `x.1`, the
  named hypothesis names that pair directly; `Subtype.ext` bridges them.
* `jDeployedS_zkL_and_sem_d63_b1Adm geom W`: `ZkSAWit.jDeployedS_zkL_and_sem_d63_b1A` with `hRemap := remapStepJ_holds`,
  so its only binders are `geom` and the admissible-input witness `W`; the conclusion is
  `B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J`'s word for word.

No new premise, no new probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the refused-input lane's fixture for the lemma used here (two admitted
and two refused inputs, hidden hit of probability `1/8`, one-query error `1/4`; failure control: a refusal that reveals
the second input bit is not constant).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSAWit
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstAdmJoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSRemap

open ZK60 ZK60.HonestShield ZK60.ZKW16
open ZK60.Lib.SegmentRun.JHonest
open ZK60.J (blocks)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (JChunkGeom jPublishedLeak)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit (RemapStepJ JDeployedB1WitnessSA jDeployedS_zkL_and_sem_d63_b1A)

/-- **The remap step, proved** (module header): `AstAdmJoint.oneStep_of_admModelJ` with the honest-verifier law
adapted by `Subtype.ext`. -/
theorem remapStepJ_holds : RemapStepJ := by
  intro Q D Coins _ _ _ _ _ _ _ M P _ W adm o₀ hun hstd FM hP hHV K Kc KUJ hK hKc hUJ
  refine AstAdmJoint.oneStep_of_admModelJ (P := P) W adm o₀ hun hstd FM hP ?_ K Kc KUJ hK hKc hUJ
  intro x x' hx' v
  have e : x' = ⟨standin P W (M.publicPart (M.forward W x.1), P.leak x.1), (hstd x.1).mpr x.2⟩ := Subtype.ext hx'
  rw [e]
  exact hHV x v

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for `jDeployedShieldProtocolS` from the
admissible-input witness alone** (the conclusion of `B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J` word for word). -/
theorem jDeployedS_zkL_and_sem_d63_b1Adm {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfigS Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (geom : JChunkGeom)
    (W : JDeployedB1WitnessSA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) :=
  jDeployedS_zkL_and_sem_d63_b1A remapStepJ_holds geom W

/-! ## Non-vacuity -/

/-- The refused-input lane's fixture for the lemma used here (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := AstAdmJoint.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := AstAdmJoint.nonVacuity

end ZK60.Lib.SegmentRun.JPrivacy.ZkSRemap
