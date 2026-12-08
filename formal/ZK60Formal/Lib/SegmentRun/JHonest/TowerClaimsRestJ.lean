/-
Item 5 of the J8 lane record, joint part (FINDING 11 ruling (a)), assembly: **the restated tower claim facts and their
satisfiability at the deployed honest sample**.

FINDING 11: `SealedFactsS.TowerClaimsJ` (and `HonestTowerFacts.TowerFactsJ`) has an unsatisfiable `jointClaims` field;
every statement taking it (`SealedFactsS.jDeployed_complete_S2`, `CursorPinsJ.jDeployed_complete_G4`, the v1 chain
through `TowerFactsJ`) has an unsatisfiable premise. `TowerClaimsTJ` replaces it: the joint field takes census truth
(`JointLoopTrueJ.JointClaimsJ`), the block field is unchanged (`BlkBalTrueJ.BlkClaimsJ`, the same text as
`TowerClaimsJ.blkClaims`), and the census truth it asks for holds at every reachable producer state
(`CensusReadyJ.censusTrue_reachable`).

* `TowerClaimsTJ`; **`towerClaimsTJ_dSample`**: it HOLDS at the deployed instance and sample, from the public base-pad
  fact `BasePadsOk dBase` and the run shape only;
* **`censusTrue_dSample`**: at the deployed sample, every reachable producer state (keyed entry transcript) has a true
  census.

Both are stated at the v1 deployed sample (`dInst` / `dSample`); the leaf-rule (S) instance follows once item 5's
restated chain fixes S's sample (the facts used are leaf-independent: `JointCoinsOk` and the run shape).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C selector selects exactly one of its first two slots; failure
control: it selects none of the first one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CensusReadyJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkBalTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.TowerClaimsRestJ

open ZK60 ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ (JointClaimsJ CensusTrueJ jointClaims_of selCount)
open ZK60.Lib.SegmentRun.JHonest.BlkBalTrueJ (BlkClaimsJ blkClaims_dSample)
open ZK60.Lib.SegmentRun.JHonest.CensusReadyJ (censusTrue_reachable)
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound (TraceReachable)
open ZK60.Lib.SegmentRun.JHonest.HonestSampleData
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- **The restated tower claim facts** (FINDING 11 ruling (a)): the joint field with census truth, the block field
unchanged. -/
structure TowerClaimsTJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointClaims : JointClaimsJ P t0 s
  blkClaims : BlkClaimsJ P t0 s

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The restated tower claim facts hold at the deployed instance and sample**, from the public base-pad fact and the
run shape only. -/
theorem towerClaimsTJ_dSample (hPads : BasePadsOk dBase) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr) :
    TowerClaimsTJ (dInst Lq hL20 cfg tok v G cs) t0 (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) :=
  ⟨jointClaims_of _ t0 _ (dSample_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs),
    blkClaims_dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs t0⟩

/-- **Every reachable producer state at the deployed sample has a true census.** -/
theorem censusTrue_dSample (hPads : BasePadsOk dBase) (tok : shieldS0.Tok → ℕ) (v : ℕ)
    (hv : classifySpecP R tok = some v) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr)
    (hkey : t0.key.isSome = true) (c : Cursor) (st : WireRun.RunState ProverTower.Committed)
    (htr : TraceReachable (dInst Lq hL20 cfg tok v G cs)
      (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) t0 c st) :
    CensusTrueJ (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) st.joint.census :=
  censusTrue_reachable _ _ t0 hkey (dSample_jointCoins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv hPads G cs)
    c st htr

end Deployed

/-! ## Non-vacuity -/

/-- Witness: the IN-C selector selects exactly one of its first two slots; failure control: none of the first one. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := selCount jIncSel 0 n = 1 ∧ selCount jIncSel 0 1 ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.TowerClaimsRestJ
