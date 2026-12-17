/-
Route (b1), D110, finding b1-inadm-2, option (b), twin framework step 4: **the twin witness `JDeployedB1WitnessSO` and
the D63 zero-knowledge theorem from it** (`jDeployedS_zkL_and_sem_d63_b1O`), with the conclusion of
`B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J` word for word: `ZeroKnowledgeL` and `SemanticHidingL` of
`jDeployedShieldProtocolS` at `jPublishedLeak R geom`, `εzkTarget` and `fun q => εzkTarget q 1`, through the same
`jZKShape` budgets (`a = 30, b = 29, c = 28, r = 64`).

The witness differs from `JDeployedB1WitnessSJ` only in `FM` (an `FSModelO`, whose visibility reads the published
output: the simulator holds that output, so it can evaluate the visibility) and in `expSpec`, given per input through
`ZkSOAtD.atD` with the per-input visibility `visA` (`hvisA`: the same at every output of the input). The fields
`pOC hrun hbd hk hP hnone_out rJv tJv rBv tBv hJc hBc ks qs hc D1 D2 build hdecomp_some` are those of the SJ witness.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the budget arithmetic the theorem uses (`jZKShape_fits_joint`) on the
deployed shape; failure control (`nonVacuity_discriminates`): a shape one point past the cap fails it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSOShape
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSOAtD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSOWit

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB jNativeTwoLevelSaltB_hHV)
open ZK60.Lib.SegmentRun.JPrivacy.B1Witness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity

open ZK60.Lib.SegmentRun.JPrivacy.ZkSOFS hiding nonVacuitySpec nonVacuity nonVacuity_discriminates
open ZK60.Lib.SegmentRun.JPrivacy.ZkSOShape hiding nonVacuitySpec nonVacuity nonVacuity_discriminates
open ZK60.Lib.SegmentRun.JPrivacy.ZkSOAtD hiding nonVacuitySpec nonVacuity nonVacuity_discriminates

section WitnessO

open Classical in
/-- **The (b1) zero-knowledge premise at J v2 with an output-reading receipt model** (twin of
`B1HidJoint.JDeployedB1WitnessSJ`: `FM` is an `FSModelO`; `visA W x` is its visibility at the input `x`, the same at
every output of `x`; `expSpec` is the joint exposure specification of `atD (FM W) x (visA W x) _` at every input). -/
structure JDeployedB1WitnessSO {Hdr PB Θ : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Θ R)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) where
  pOC : Unit → (shieldS0.Tok → ℕ) → JFullSaltedCoins rJ tJ rB tB →
    OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)
  hrun : ∀ W H x c, (pOC W x c).run H =
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c
  hbd : ∀ W x c, (pOC W x c).Bounded jZKShape.qp
  FM : Unit → FSModelO (QB Lq) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB)
    (Option (ClsStmt Hdr) × Except Unit JFrames)
  hk : ∀ W, (FM W).k = jZKShape.pts
  hP : ∀ W H x c,
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x c =
      (FM W).prove H x c
  hnone_out : ∀ W v x, classifySpecP R x = none → ∀ c, (FM W).out x c v = (none, Except.error ())
  rJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointFirstRung
  tJv : (W : Unit) → (Fin (FM W).k → Dig) → JJointTailChain
  rBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkFirstRung
  tBv : (W : Unit) → (Fin (FM W).k → Dig) → Fin blocks → JBlkTailChain
  hJc : ∀ W v, (ChainAt.cons rJ tJ).Coins = (ChainAt.cons (rJv W v) (tJv W v)).Coins
  hBc : ∀ W v k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rBv W v k) (tBv W v k)).Coins
  ks : JEndpointPcsOpenK
  qs : Fin 28 → ℕ
  hc : (W : Unit) → (Fin (FM W).k → Dig) → ShdHostCoeffs shdP_K
  D1 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1DataB (AdmissibleFor R verdict) jInstalledEpSpec ks (rJv W v) (tJv W v) (rBv W v) (tBv W v)
  D2 : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (rJv W v) (tJv W v) (rBv W v) (tBv W v))
      (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts (hc W v) s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s)
  build : (W : Unit) → (v : Fin (FM W).k → Dig) → (verdict : ℕ) →
    (JNativeL1View jInstalledEpSpec ks (rJv W v) (rBv W v) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (qs s))) × JTowerSaltCoins →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : shieldS0.Tok → ℕ) (hx : classifySpecP R x = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1),
          fun s => (D2 W v verdict s).view ⟨x, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1)
            (cs.1.2 s)),
         cs.2)
  visA : (W : Unit) → (shieldS0.Tok → ℕ) → (Fin (FM W).k → Dig) → Fin (FM W).k → Prop
  hvisA : ∀ W x c v, (FM W).vis ((FM W).out x c v) v = visA W x v
  expSpec : ∀ W x H, JB1SpecJ (atD (FM W) x (visA W x) (hvisA W x)) () H

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for `jDeployedShieldProtocolS`** from
`JDeployedB1WitnessSO` (identical conclusion to `B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J`). -/
theorem jDeployedS_zkL_and_sem_d63_b1O {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfigS Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (geom : JChunkGeom)
    (W : JDeployedB1WitnessSO Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) := by
  let P := jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  have hHV : ∀ wt x (v : Fin (W.FM wt).k → Dig),
      (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map
        (fun c => (W.FM wt).out
          (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)) c v) := by
    intro wt x v
    let x' := standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x), P.leak x)
    have hserved : ∀ a b, P.leak a = P.leak b → (classifySpecP R a).isSome = (classifySpecP R b).isSome :=
      fun _ _ hab => congrArg (fun t => t.2.2.2) hab
    have hst : classifySpecP R x' = classifySpecP R x := standin_classifySpecP_eq R P hserved wt x
    cases hx : classifySpecP R x with
    | none =>
      have hx' : classifySpecP R x' = none := hst.trans hx
      have hfun : (fun c => (W.FM wt).out x c v) = (fun c => (W.FM wt).out x' c v) :=
        funext fun c => by rw [W.hnone_out wt v x hx c, W.hnone_out wt v x' hx' c]
      exact congrArg (PMF.uniformOfFintype _).map hfun
    | some verdict =>
      have hx' : classifySpecP R x' = some verdict := hst.trans hx
      exact jNativeTwoLevelSaltB_hHV jInstalledEpSpec shdP_L2Spec (W.rJv wt v) (W.tJv wt v) (W.rBv wt v) (W.tBv wt v)
        (jSaltCoinsEquiv (W.hJc wt v) (W.hBc wt v))
        (ZK60.Hiding.map_uniform_equiv (jSaltCoinsEquiv (W.hJc wt v) (W.hBc wt v)))
        W.ks W.qs (W.hc wt v) (W.D1 wt v verdict) (W.D2 wt v verdict) (W.build wt v verdict)
        (fun y c => (W.FM wt).out y.1 c v) (fun y c => W.hdecomp_some wt v verdict y.1 y.2 c) ⟨x, hx⟩ ⟨x', hx'⟩
  obtain ⟨hbase, hle⟩ := ZK60.Lib.SegmentRun.JPrivacy.ZkSOShape.zk_within_target_of_shapeJ (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP hHV
    (fun wt => jProgBudgetK rJ tJ rB tB (W.FM wt).k)
    (fun wt => jCollBudgetKc rJ tJ rB tB (W.FM wt).k)
    (fun wt => jHidBudgetKUJ rJ tJ rB tB (W.FM wt).k)
    (fun wt x H z => hK_atD (W.FM wt) x (W.visA wt x) (W.hvisA wt x) H (W.expSpec wt x H) z)
    (fun wt x H => hKc_atD (W.FM wt) x (W.visA wt x) (W.hvisA wt x) H (W.expSpec wt x H) (le_of_eq (W.hk wt)))
    (fun wt q₂ x H Z' hZ => hUJ_atD (W.FM wt) x (W.visA wt x) (W.hvisA wt x) H (W.expSpec wt x H) q₂ Z' hZ)
    (fun wt => jPointCountSpec_hrK rJ tJ rB tB (W.FM wt).k)
    (fun wt => jPointCountSpec_hrKc rJ tJ rB tB (W.FM wt).k)
    (fun wt => jPointCountSpec_hrKUJ rJ tJ rB tB (W.FM wt).k)
    30 29 28 64
    jZKShape_fits_joint jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)
  let jointBudget : PrivacyBudget :=
    [⟨"j_w16b6j_joint_hid", fun θ =>
      ∑ j ∈ Finset.range θ.R, w16Step jZKShape.δprog (jZKShape.δhid + jZKShape.δprog) jZKShape.εcoll
        jZKShape.qp θ.q θ.R j⟩]
  have hbt : ∀ q R', Budget.total jointBudget ⟨q, R'⟩ =
      ∑ j ∈ Finset.range R', w16Step jZKShape.δprog (jZKShape.δhid + jZKShape.δprog) jZKShape.εcoll
        jZKShape.qp q R' j := fun q R' => by simp [jointBudget, Budget.total]
  have heq : (fun q R' => ∑ j ∈ Finset.range R', w16Step jZKShape.δprog (jZKShape.δhid + jZKShape.δprog)
      jZKShape.εcoll jZKShape.qp q R' j) = (fun q R' => Budget.total jointBudget ⟨q, R'⟩) := by
    funext q R'; exact (hbt q R').symm
  rw [heq] at hbase
  exact Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom)
    (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P
      (jDeployedS_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB))
    hbase (fun q R' _ hR' => by rw [hbt, d63Budget_total_eq]; exact hle q R' hR')

end WitnessO

/-! ## Non-vacuity -/

section NonVac

/-- Premise: a point budget `n`; honest: `2 * chain + 3 * leaves + 2 * n ≤ 2 ^ 30` (the joint fit). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n ≤ jZKShape.nodes
  honestAccepts n := 2 * jZKShape.chain + 3 * jZKShape.leaves + 2 * n ≤ 2 ^ 30

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨jZKShape.nodes, le_rfl, jZKShape_fits_joint⟩

/-- Failure control: a node budget of `2 ^ 29` breaks the fit. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts ((2 : ℕ) ^ 29) := by
  show ¬ 2 * jZKShape.chain + 3 * jZKShape.leaves + 2 * 2 ^ 29 ≤ 2 ^ 30
  obtain ⟨hl, -, hc, -⟩ := jZKShape_counts
  rw [hl, hc]; decide

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSOWit
