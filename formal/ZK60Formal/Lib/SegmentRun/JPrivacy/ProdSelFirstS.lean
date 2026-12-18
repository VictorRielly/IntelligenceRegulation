/-
Profile J v2 (D109), D114, limit 6: **the sealed prover marks the FIRST live maximum in every softmax row**, as the code
does (`witness_accuracy.rs:786`, `:873`).

The softmax constraints accept any column that attains the row maximum. The model's honest prover used to take any of them;
`HonestShieldU1.blkU1Witness_of_spec` now takes a solution with `Block.SelFirst`. Here that is carried to the prover:

* `runBlock_first`: the block witness of every run, admissible input and block has its selector plane at the first live
  maximum of its score plane;
* **`sampleBlock_first`**: every block of the sample that `ShieldSample.fromAdmissible` builds is the native block of such a
  witness. The sealed protocol's prover builds its receipt from that sample (`DeployedV2.jDeployedShieldProtocolS`,
  `LeafRuleRunC.receiptFromAdmissibleRC`).

Not shown: that the model's prover and the running code agree on every value. This removes one known place where they could
differ; the other chosen values are determined by the constraints by reading, with no uniqueness theorem.

No premise carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the production-shaped run and its input `prodTokA` every block has the
property; failure control: marking the second of two columns is a different selector from marking the first.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ShieldSample
import ZK60Formal.Lib.SegmentRun.JPrivacy.ProdWitS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.ProdSelFirstS

open ZK60
open ZK60.J (blocks)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0 ShieldLayer shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShieldU1 (BlkU1First BlkU1Witness blkU1Witness_of_spec_first shdU1_blkWitnessAt shdU1_layer)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.ProdShapeS (prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid)
open ZK60.Lib.SegmentRun.JPrivacy.ProdWitS (prodTokA prodTok_two)

/-- **Every block witness of a run marks the first live maximum**, for every admissible input. -/
theorem runBlock_first (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hAct0 : ∀ b ∈ R.blks, b.pub.act 0 2048 = 0) (x : shieldS0.Tok → ℕ)
    (hx : (classifyModelP R).admissible x) (k : ℕ) (hk : k < 26) :
    BlkU1First (shdU1_layer k hk) (shdU1_blkWitnessAt R hR hW hIn hAct0 x hx k hk).E :=
  blkU1Witness_of_spec_first _ _ _ _ _ _ _ _ _

/-- **Every block of the honest prover's sample comes from a witness that marks the first live maximum.** -/
theorem sampleBlock_first (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hW : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (k : Fin blocks) :
    ∃ (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)) (xIn xOut : shieldS0.Pos → ℤ)
      (w : BlkU1Witness Ly Pb xIn xOut), BlkU1First Ly w.E
        ∧ (ShieldSample.fromAdmissible P hR hW hIn hOut tok hv d).middle k
          = NativeWiring.blockOfWitness w (d.block k) (d.compact k) :=
  ⟨_, _, _, _, shdU1_blkWitnessAt P.statement hR hW hIn (fun b hb => (hW b hb).act0) tok ⟨P.verdict, hv⟩ k.val k.isLt,
    runBlock_first _ _ _ _ _ _ _ _ _, rfl⟩

/-! ## Non-vacuity -/

/-- Premise: the input is `prodTokA`. Honest: it is admissible at the production-shaped run, and every block witness there
marks the first live maximum; failure control: the selector of column `1` is not that of column `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shieldS0.Tok → ℕ
  premises x := x = prodTokA
  honestAccepts x := (∃ hx : (classifyModelP prodRunS).admissible x, ∀ (k : ℕ) (hk : k < 26),
      BlkU1First (shdU1_layer k hk) (shdU1_blkWitnessAt prodRunS prodRunS_shieldU1 prodRunS_weightsValid prodRunS_inValid
        (fun b hb => (prodRunS_weightsValid b hb).act0) x hx k hk).E)
    ∧ ZK60.Circuit.zselOf (1 : Fin 2) ≠ ZK60.Circuit.zselOf (0 : Fin 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨prodTokA, rfl, ⟨prodTok_two.1, fun k hk => runBlock_first _ _ _ _ _ _ _ _ _⟩, fun h => ?_⟩
  have h0 := congrFun h 0
  simp [ZK60.Circuit.zselOf] at h0

end ZK60.Lib.SegmentRun.JPrivacy.ProdSelFirstS
