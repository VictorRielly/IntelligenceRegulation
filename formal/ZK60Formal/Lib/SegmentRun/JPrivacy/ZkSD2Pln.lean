/-
Route (b1), D110, piece [D], `D2`, the `T` / `hterm` decomposition: **the run's prepared source and pairs are the
input half's** (`ZkSD2IncF.srcL1`, `ZkSD2BlkG.pairAt`).

* `l1_pairs` (`rfl`): the Level-1 coin transport `jL1CoinsEquiv` keeps the joint pair coins;
* **`srcL1_eq_prepOf`**: the input half's prepared source at the input's honest trajectory and a Level-1 coin is the
  tower lane's `prepOf` of the input's joint message at the coin's pair vector (`ZkSDMsg.jointMsgOf`);
* **`dss_prepared_L1`**: the run's prepared source (`dSampleStatic .. (admOf y) cs`) is `srcL1` at the transported
  Level-1 coin `jL1CoinsEquiv hJ hB cs.1.1` (with `ZkSDWords.dss_prepared`);
* **`take_pairAt`**: every successful take of a cursor that agrees with `srcL1 traj ω₁` returns `pairAt ω₁ stage
  (some lane)`, at every stage and lane (blocks and OUT-C included; IN-C's first take is `ZkSD2IncF.incPair_take`);
  `incPairL1_eq`: IN-C's pair is `pairAt ω₁ .inC (some .output)`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the fresh cursor of a prepared source takes IN-C's output pair, which is
`pairAt` at that stage; failure control (`nonVacuity_discriminates`): the cursor's second take at the same lane
refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDWords
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkG
import ZK60Formal.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pln

open ZK60 ZK60.Exec ZK60.J
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg (jointMsgOf msgOf_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (prepOf jPairsOf)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDWords (dss_prepared)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 incPairL1 srcL1 incTraj)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)
open ZK60.B6b (ChainAt)

/-! ## 1. The transported coin keeps the pairs -/

/-- The Level-1 coin transport keeps the joint pair coins. -/
theorem l1_pairs {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (c : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) : (jL1CoinsEquiv hJ hB c).2.1.2.1 = c.2.1.2.1 := rfl

/-! ## 2. The run's prepared source -/

section Src

variable {Hdr PB Θ : Type} (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid)

/-- A prepared source's message does not read the pairs. -/
theorem prepare_msg (traj : Fin planes → shieldS0.Pos → ℤ) (pr pr' : Fin sites → Fp2) :
    (ShieldSample.prepare traj pr).message = (ShieldSample.prepare traj pr').message := rfl

/-- A prepared source's pairs at `pairToFp2` of a coin vector are `jPairsOf` of it. -/
theorem prepare_pairs (traj : Fin planes → shieldS0.Pos → ℤ) (m : Fin sites → GF × GF) :
    (ShieldSample.prepare traj (fun i => pairToFp2 (m i))).pairs = jPairsOf m := rfl

/-- **The input half's prepared source is the tower lane's `prepOf`** of the input's joint message. -/
theorem srcL1_eq_prepOf {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (vd : ℕ) (y : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    srcL1 (incTraj hR hWeights hIn vd y) ω₁ =
      prepOf (jointMsgOf R hR hWeights hIn vd y) (msgOf_length R hR hWeights hIn vd y) ω₁.2.1.2.1 := by
  apply ZkSDWords.prep_ext
  · rw [ZkSDWords.prepOf_message]
    exact prepare_msg _ _ _
  · rw [ZkSDWords.prepOf_pairs]
    exact prepare_pairs _ ω₁.2.1.2.1

variable (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)

/-- **The run's prepared source is `srcL1` at the transported Level-1 coin.** -/
theorem dss_prepared_L1 {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dSampleStatic R hR hWeights hIn hOut cfg dBase (admOf y) cs).prepared =
      srcL1 (incTraj hR hWeights hIn vd y) (jL1CoinsEquiv hJ hB cs.1.1) :=
  (dss_prepared R hR hWeights hIn hOut cfg dBase vd y cs).trans
    (srcL1_eq_prepOf R hR hWeights hIn vd y (jL1CoinsEquiv hJ hB cs.1.1)).symm

end Src

/-! ## 3. Takes return `pairAt` -/

section Take

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

private theorem fp2_eta (a : Fp2) : (⟨a.c0, a.c1⟩ : Fp2) = a := rfl

/-- **Every successful take of a cursor agreeing with `srcL1 traj ω₁` returns `pairAt ω₁ stage (some lane)`.** -/
theorem take_pairAt (traj : Fin planes → shieldS0.Pos → ℤ) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (p q : LivePairs) (stage : Stage) (lane : Lane) (x : Fp2)
    (ha : p.agrees (srcL1 traj ω₁)) (ht : p.take stage lane = some (x, q)) :
    x = pairAt ω₁ stage (some lane) := by
  obtain ⟨hs, -, -, -, -⟩ := LivePairs.take_from_source (srcL1 traj ω₁) p q stage lane x ha ht
  change p.unread = (srcL1 traj ω₁).pairs.drop p.next at ha
  have hp : (srcL1 traj ω₁).pairs = List.ofFn (fun i : Fin sites => ((pairsL1 ω₁ i).c0, (pairsL1 ω₁ i).c1)) := rfl
  unfold LivePairs.take at ht
  have hn : pairTake p.next stage lane = some (p.next + 1) := by
    simp [pairTake, hs]
  rw [hn, ha, hp] at ht
  by_cases hlt : p.next < sites
  · rw [List.drop_eq_getElem_cons (by simpa using hlt)] at ht
    simp only [Option.bind_eq_bind, Option.bind_some, List.getElem_ofFn, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨rfl, -⟩ := ht
    simp only [pairAt, hs, dif_pos hlt]
  · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hlt)] at ht
    simp at ht

/-- IN-C's pair is `pairAt` at IN-C's output lane. -/
theorem incPairL1_eq (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) :
    incPairL1 ω₁ = pairAt ω₁ .inC (some .output) := by
  have hs : Stage.site .inC .output = some 0 := by decide
  simp only [pairAt, hs, dif_pos (show 0 < sites by decide)]
  rfl

end Take

/-! ## Non-vacuity -/

/-- A fixture prepared source: zero trajectory, zero pairs except site `0`'s pair `1`. -/
def nvSrc : PreparedPairSource :=
  ShieldSample.prepare (fun _ _ => 0) (fun i => if i.val = 0 then Fp2.one else Fp2.zero)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Stage.site .inC .output = some 0
  honestAccepts _ := ((nvSrc.start.take .inC .output).map Prod.fst) = some Fp2.one

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show Stage.site .inC .output = some 0 by decide,
    show ((nvSrc.start.take .inC .output).map Prod.fst) = some Fp2.one by decide +kernel⟩

/-- **Failure control**: the second take at the same stage and lane refuses. -/
theorem nonVacuity_discriminates :
    ((nvSrc.start.take .inC .output).bind (fun r => r.2.take .inC .output)) = none := by
  decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pln
