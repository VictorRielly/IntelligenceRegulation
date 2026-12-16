/-
Route (b1), D110, piece [D], `D2`, item `T` / `hterm` (first lemma, blocks): J's block claim reader at an ACCEPTED
run's sample is the input half's block reader `blkRdJ (blkW ..) (drL1 ..).block k (drL1 ..).compact k` at the run's
Level-1 coins transported to the segment coin space (`jL1CoinsEquiv`, every rung pair with equal coin types).

A block sample's reader reads only its logical `A` / `H` source words: the table data (built from the block witness
and the `A` / `H` fields of the block randomness) and the compact coins' pair and unused words, which are Level-1 coins
in both draws. It reads none of the sample's pads (`aPads`, `hPads`: the source pads the v2 installer adds), salts
(`aSalt`, `hSalt`: the tower salts), tower coins or `M` table, and none of the block randomness's `M` coins (the
segment's Level-2 coins). So the run's draws (`jInstallFullSaltedDrawsS dBase cs`) and the input half's (`drL1`) give
the same reader. The witness at the instance's statement and at `R` give the same reader (`blkRd_stmt`, `subst` on a
generic equation).

* `blkRd_stmt` (generic); **`jBlkAssign_run`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a block index below `26` is a block; failure control
(`nonVacuity_discriminates`): `26` is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2RdO
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2RdB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Rand shdU1_blkWitnessAt)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.B6b (ChainAt)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic dSampleStatic JAdmInput verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (dInst_stmt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (drL1 blkW)

/-- The block reader at the extracted block witness depends on the statement only through its value. -/
theorem blkRd_stmt (Rp₁ Rp₂ : ClassifyRunPublicP shieldS0) (h : Rp₁ = Rp₂) (hR₁ : ShieldU1Run Rp₁)
    (hR₂ : ShieldU1Run Rp₂) (hW₁ : ∀ b ∈ Rp₁.blks, b.pub.Valid) (hW₂ : ∀ b ∈ Rp₂.blks, b.pub.Valid)
    (hI₁ : Rp₁.inp.Valid) (hI₂ : Rp₂.inp.Valid) (hA₁ : ∀ b ∈ Rp₁.blks, b.pub.act 0 2048 = 0)
    (hA₂ : ∀ b ∈ Rp₂.blks, b.pub.act 0 2048 = 0) (x : shieldS0.Tok → ℕ)
    (hx₁ : (classifyModelP Rp₁).admissible x) (hx₂ : (classifyModelP Rp₂).admissible x) (k : ℕ) (hk₁ hk₂ : k < 26)
    (rnd : BlkU1Rand) (c : NativeWiring.CompactBlockCoins) :
    blkRdJ (shdU1_blkWitnessAt Rp₁ hR₁ hW₁ hI₁ hA₁ x hx₁ k hk₁) rnd c =
      blkRdJ (shdU1_blkWitnessAt Rp₂ hR₂ hW₂ hI₂ hA₂ x hx₂ k hk₂) rnd c := by
  subst h
  rfl

section Run

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung}
  {tB' : Fin blocks → JBlkTailChain}

/-- **J's block reader at the run's sample is the input half's block reader** at the run's Level-1 coins
transported to the segment coin space, at every block, history, commitment and claim: it reads no `M` coin, tower
salt or source pad. -/
theorem jBlkAssign_run (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (k : Fin blocks) (hist : Hist) (c : Block.Cm) (z : Block.ZClaim) :
    jBlkAssign (dSampleStatic R hR hWeights hIn hOut cfg dBase x cs) k hist c z =
      blkRdJ (blkW hR hWeights hIn (verdictOf x) ⟨x.1, hvOf x⟩ k) ((drL1 dBase l2₀ (jL1CoinsEquiv hJ hB cs.1.1)).block k)
        ((drL1 dBase l2₀ (jL1CoinsEquiv hJ hB cs.1.1)).compact k) hist c z := by
  have hS : (dInstStatic cfg (verdictOf x)).statement = R := dInst_stmt cfg _
  have hR' : ShieldU1Run (dInstStatic cfg (verdictOf x)).statement := by rw [hS]; exact hR
  have hW' : ∀ b ∈ (dInstStatic cfg (verdictOf x)).statement.blks, b.pub.Valid := by rw [hS]; exact hWeights
  have hI' : (dInstStatic cfg (verdictOf x)).statement.inp.Valid := by rw [hS]; exact hIn
  have hx' : (classifyModelP (dInstStatic cfg (verdictOf x)).statement).admissible x.1 := by
    rw [hS]; exact ⟨_, hvOf x⟩
  show blkRdJ (shdU1_blkWitnessAt (dInstStatic cfg (verdictOf x)).statement hR' hW' hI'
      (fun b hb => (hW' b hb).act0) x.1 hx' k.val k.isLt) _ _ hist c z = _
  rw [blkRd_stmt _ R hS hR' hR hW' hWeights hI' hIn (fun b hb => (hW' b hb).act0)
    (fun b hb => (hWeights b hb).act0) x.1 hx' ⟨_, hvOf x⟩ k.val k.isLt (ZkSD2BlkF.blk_lt k)]
  rfl

end Run

/-- Premise: the index is `0`. Honest: it is below `26`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 0
  honestAccepts k := k < 26

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, show (0 : ℕ) < 26 by decide⟩

/-- **Failure control**: `26` is not a block index. -/
theorem nonVacuity_discriminates : ¬ (26 < 26) := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2RdB
