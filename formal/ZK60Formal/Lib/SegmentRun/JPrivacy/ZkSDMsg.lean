/-
Route (b1), piece [D], the joint census's message reader: the joint source message of an admissible input, as the
deployed run's prepared source holds it.

* **`jointMsgOf R hR hWeights hIn verdict d`**: the 27 planes of the input `d`'s trajectory (`ShieldSample.prepare`'s
  `message`, `planes * width` words, `msgOf_length`); it reads the input only, never the coins or the verdict's
  proof;
* `blkState_congr`: the trajectory is the same at two equal statements (any proofs);
* **`sample_message`**: at every admissible input `x` of verdict `verdict` and every coin tuple `cs`, the deployed
  sample's prepared source (`dSampleStatic .. x cs`, the run's sample) holds exactly `jointMsgOf .. verdict ⟨x.1, hx⟩`.

So the readers' `msg` / `hmsg` (`ZkSDSide.JointReaders`) are `jointMsgOf R hR hWeights hIn` / `msgOf_length`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the message of the zero trajectory has `planes * width` words, not one
more; failure control (`nonVacuity_discriminates`): a message one word longer fails the length clause.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1RunProg
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDJCen

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg

open ZK60 ZK60.Exec ZK60.J
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShieldU1 (shdU1_blkState)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (prepare planeWord)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)

/-- **The joint source message of an admissible input**: the 27 planes of its trajectory. -/
noncomputable def jointMsgOf (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (verdict : ℕ) (d : AdmissibleFor R verdict) : List Fp :=
  (prepare (shdU1_blkState R hR hWeights hIn d.1 ⟨verdict, d.2⟩) (fun _ => Fp2.zero)).message

theorem msgOf_length (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (verdict : ℕ) (d : AdmissibleFor R verdict) :
    (jointMsgOf R hR hWeights hIn verdict d).length = planes * width :=
  (prepare (shdU1_blkState R hR hWeights hIn d.1 ⟨verdict, d.2⟩) (fun _ => Fp2.zero)).messageLength

/-- The trajectory is the same at two equal statements, whatever the proofs. -/
theorem blkState_congr (S R : ClassifyRunPublicP shieldS0) (h : S = R) (hS : ShieldU1Run S) (hR : ShieldU1Run R)
    (hwS : ∀ b ∈ S.blks, b.pub.Valid) (hwR : ∀ b ∈ R.blks, b.pub.Valid) (hiS : S.inp.Valid) (hiR : R.inp.Valid)
    (tok : shieldS0.Tok → ℕ) (hxS : (classifyModelP S).admissible tok) (hxR : (classifyModelP R).admissible tok) :
    shdU1_blkState S hS hwS hiS tok hxS = shdU1_blkState R hR hwR hiR tok hxR := by
  subst h
  rfl

/-- The prepared message reads the trajectory only (not the pair draws). -/
theorem prepare_message (tr : Fin planes → shieldS0.Pos → ℤ) (p q : Fin sites → Fp2) :
    (prepare tr p).message = (prepare tr q).message := rfl

/-- **The deployed sample's prepared source holds `jointMsgOf`** at every admissible input and coin tuple. -/
theorem sample_message {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
    (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (verdict : ℕ) (hx : classifySpecP R x.1 = some verdict) :
    (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs).prepared.message =
      jointMsgOf R hR hWeights hIn verdict ⟨x.1, hx⟩ := by
  unfold dSampleStatic ShieldSample.fromAdmissible jointMsgOf
  dsimp only
  refine (prepare_message _ _ (fun _ => Fp2.zero)).trans ?_
  exact congrArg (fun t => (prepare t (fun _ => Fp2.zero)).message)
    (blkState_congr _ R cfg.hStmt₀ _ hR _ hWeights _ hIn x.1 _ ⟨verdict, hx⟩)

/-! ## Non-vacuity -/

/-- The zero trajectory. -/
def nvTraj : Fin planes → shieldS0.Pos → ℤ := fun _ _ => 0

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (prepare nvTraj (fun _ => Fp2.zero)).message.length = planes * width
  honestAccepts _ := (prepare nvTraj (fun _ => Fp2.zero)).message.length ≠ planes * width + 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), (prepare nvTraj (fun _ => Fp2.zero)).messageLength,
    show (prepare nvTraj (fun _ => Fp2.zero)).message.length ≠ planes * width + 1 by
      rw [(prepare nvTraj (fun _ => Fp2.zero)).messageLength]; omega⟩

/-- **Failure control**: a message one word longer fails the length clause. -/
theorem nonVacuity_discriminates :
    ((prepare nvTraj (fun _ => Fp2.zero)).message ++ [Fp.zero]).length ≠ planes * width := by
  rw [List.length_append, (prepare nvTraj (fun _ => Fp2.zero)).messageLength]
  simp

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg
