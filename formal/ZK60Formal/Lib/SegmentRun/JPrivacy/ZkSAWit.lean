/-
Route (b1), D110, finding b1-inadm-2, ruling on the refused-input route: **the witness-type twin on admissible inputs**
(`JDeployedB1WitnessSA`) and the D63 zero-knowledge theorem from it (`jDeployedS_zkL_and_sem_d63_b1A`), with the
conclusion of `B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J` word for word: `ZeroKnowledgeL` and `SemanticHidingL` of
`jDeployedShieldProtocolS` at `jPublishedLeak R geom`, `εzkTarget` and `fun q => εzkTarget q 1`, through the same
`jZKShape` budgets (`a = 30, b = 29, c = 28, r = 64`) and the same joint error.

The witness is the SJ witness with `FM` over `JAdmInput R` (so `hP`, `hdecomp_some` and `expSpec` range over admissible
inputs) and without `hnone_out`. Refused inputs go through the remap step `RemapStepJ`, a NAMED HYPOTHESIS here (the
remap of `ZKHonestStep.oneStepW_ref` over the unchanged `B1HidJoint.fs_stepJ`; its proof is gated in the refused-input
lane): the constant refusal is `(none, error ())` (`DeployedV2.jDeployedS_inadmissible_refuses`), and the stand-in keeps
admissibility because the published leak carries it (`ShieldProtocolBridge.standin_classifySpecP_eq`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint fit the budgets use, on the deployed shape; failure control
(`nonVacuity_discriminates`): a node budget of `2 ^ 29` breaks it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1RunProg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit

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
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)

/-! ## 1. The remap step (named hypothesis) and zero knowledge from an admissible-input model -/

section ShapeA

open Classical in
/-- **The remap step** (`ZKHonestStep.oneStepW_ref`'s remap over the unchanged `B1HidJoint.fs_stepJ`): a protocol that
answers a constant `o₀` on every inadmissible input, whose stand-in preserves admissibility, and that is on admissible
inputs the honest prover of a receipt model `FM` over the admissible subtype with the honest-verifier law and the three
counts of `oneStep_of_fsModelJ`, satisfies `OneStep` with the error of `oneStep_of_fsModelJ`. Taken as a named
hypothesis here; the refused-input lane writes and gates its proof. -/
def RemapStepJ : Prop :=
  ∀ {Q D Coins : Type} [DecidableEq Q] [Inhabited D] [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins]
    [Nonempty Coins] {M : IntModel} (P : Protocol Q D Coins M) [Inhabited M.Input] (W : M.Weights)
    {adm : M.Input → Prop} (o₀ : P.Stmt × P.Receipt) (_hun : ∀ H x c, ¬ adm x → P.prove H W x c = o₀)
    (hstd : ∀ x, adm (standin P W (M.publicPart (M.forward W x), P.leak x)) ↔ adm x)
    (FM : FSModelD Q D {x // adm x} Coins (P.Stmt × P.Receipt))
    (_hP : ∀ H (x : {x // adm x}) c, P.prove H W x.1 c = FM.prove H x c)
    (_hHV : ∀ (x : {x // adm x}) (v : Fin FM.k → D), (PMF.uniformOfFintype Coins).map (fun c => FM.out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => FM.out ⟨standin P W (M.publicPart (M.forward W x.1), P.leak x.1), (hstd x.1).mpr x.2⟩ c v))
    (K Kc KUJ : ℕ)
    (_hK : ∀ x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ K)
    (_hKc : ∀ x (H : Q → D), (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1 H)).card ≤ Kc)
    (_hUJ : ∀ (q₂ : ℕ) x (H : Q → D) (Z : (Q → D) → (P.Stmt × P.Receipt) → Finset Q),
      (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : Coins × (Fin FM.k → D) => ∃ i, ¬ FM.vis s.2 i
        ∧ FM.pts x s.1 H s.2 i ∈ Z (FM.progVis (FM.out x s.1 s.2) H s.2) (FM.out x s.1 s.2))).card
        ≤ q₂ * KUJ),
    OneStep P W (fun q₁ q₂ => (((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))
      + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D)))

variable {Q D Coins : Type} [DecidableEq Q] {M : IntModel} {P : Protocol Q D Coins M} [Inhabited M.Input]
  [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins] [Nonempty Coins]

open Classical in
/-- **Zero-knowledge from a receipt model on the ADMISSIBLE inputs only** (twin of `zk_within_target_of_shapeJ`):
the refused inputs go through the remap step `hRemap`; same budgets, same error. -/
theorem zk_within_target_of_shapeA [Inhabited D] [Inhabited Coins] (hRemap : RemapStepJ) (Z : ZKShape)
    (pOC : M.Weights → M.Input → Coins → OC Q D (P.Stmt × P.Receipt))
    (hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c) (hbd : ∀ W x c, (pOC W x c).Bounded Z.qp)
    (adm : M.Input → Prop) (o₀ : M.Weights → P.Stmt × P.Receipt)
    (hun : ∀ W H x c, ¬ adm x → P.prove H W x c = o₀ W)
    (hstd : ∀ W x, adm (standin P W (M.publicPart (M.forward W x), P.leak x)) ↔ adm x)
    (FM : M.Weights → FSModelD Q D {x // adm x} Coins (P.Stmt × P.Receipt))
    (hP : ∀ W H (x : {x // adm x}) c, P.prove H W x.1 c = (FM W).prove H x c)
    (hHV : ∀ W (x : {x // adm x}) (v : Fin (FM W).k → D), (PMF.uniformOfFintype Coins).map (fun c => (FM W).out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => (FM W).out ⟨standin P W (M.publicPart (M.forward W x.1), P.leak x.1), (hstd W x.1).mpr x.2⟩ c v))
    (K Kc KUJ : M.Weights → ℕ)
    (hK : ∀ W x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W)
    (hKc : ∀ W x (H : Q → D), (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2) ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1 H)).card
        ≤ Kc W)
    (hUJ : ∀ W (q₂ : ℕ) x (H : Q → D) (Z' : (Q → D) → (P.Stmt × P.Receipt) → Finset Q),
      (∀ H' o, (Z' H' o).card ≤ q₂) →
      (univ.filter (fun s : Coins × (Fin (FM W).k → D) => ∃ i, ¬ (FM W).vis s.2 i
        ∧ (FM W).pts x s.1 H s.2 i ∈ Z' ((FM W).progVis ((FM W).out x s.1 s.2) H s.2) ((FM W).out x s.1 s.2))).card
        ≤ q₂ * KUJ W)
    (hrK : ∀ W, (K W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ Z.δprog)
    (hrKc : ∀ W, (Kc W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ Z.εcoll)
    (hrKUJ : ∀ W, (KUJ W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ Z.δhid + Z.δprog)
    (a b c r : ℕ) (ha : 2 * Z.chain + 3 * Z.leaves + 2 * Z.nodes ≤ 2 ^ a) (hb : Z.qp ≤ 2 ^ b) (hb6 : 6 ≤ b)
    (hc : Z.pts ≤ 2 ^ c) (hc' : 2 * c ≤ 132) (hr : r + b + 123 + a ≤ 256) :
    ZeroKnowledge M P (fun q R => ∑ j ∈ range R, w16Step Z.δprog (Z.δhid + Z.δprog) Z.εcoll Z.qp q R j)
      ∧ ∀ q R, R ≤ 2 ^ r → ∑ j ∈ range R, w16Step Z.δprog (Z.δhid + Z.δprog) Z.εcoll Z.qp q R j ≤ εzkTarget q R := by
  constructor
  · exact zeroKnowledge_of_oneStep (M := M) (P := P) pOC Z.qp hrun hbd
      (fun q₁ q₂ => 2 * ((q₁ : ℝ≥0∞) * Z.δprog) + 4 * Z.εcoll + 2 * ((q₂ : ℝ≥0∞) * (Z.δhid + Z.δprog)))
      (fun W => oneStep_mono W
        (hRemap P W (adm := adm) (o₀ W) (hun W) (hstd W) (FM W) (hP W) (hHV W) (K W) (Kc W) (KUJ W) (hK W) (hKc W) (hUJ W))
        (fun q₁ q₂ => fsStep_err_le q₁ q₂ (K W) (Kc W) (KUJ W)
          (Fintype.card (Coins × (Fin (FM W).k → D))) (Fintype.card (Coins × (Fin (FM W).k → D)))
          Z.δprog (Z.δhid + Z.δprog) Z.εcoll (hrK W) (hrKc W) (hrKUJ W)))
  · intro q R hR
    have ha' : a ≤ 256 := by omega
    have h512 : (2⁻¹ : ℝ≥0∞) ^ 512 ≤ (2⁻¹ : ℝ≥0∞) ^ 256 := inv_pow_le_inv_pow (by norm_num)
    have hδ : Z.δprog + (Z.δhid + Z.δprog) ≤ (2⁻¹ : ℝ≥0∞) ^ (256 - a) := by
      have hsum : Z.δprog + (Z.δhid + Z.δprog)
          ≤ ((2 * Z.chain + 3 * Z.leaves + 2 * Z.nodes : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 := by
        unfold ZKShape.δprog ZKShape.δhid
        calc ((Z.chain + Z.leaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + (Z.nodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512
              + ((Z.leaves : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256
                + (((Z.chain + Z.leaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + (Z.nodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512))
            ≤ ((Z.chain + Z.leaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + (Z.nodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256
              + ((Z.leaves : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256
                + (((Z.chain + Z.leaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + (Z.nodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256)) := by
              gcongr
          _ = _ := by push_cast; ring
      exact hsum.trans (ZKShape.count_le ha ha')
    have hεc : Z.εcoll ≤ (2⁻¹ : ℝ≥0∞) ^ 124 := by
      have hp : Z.pts * Z.pts ≤ 2 ^ (2 * c) := by
        calc Z.pts * Z.pts ≤ 2 ^ c * 2 ^ c := Nat.mul_le_mul hc hc
          _ = 2 ^ (2 * c) := by rw [← pow_add, two_mul]
      exact (ZKShape.count_le hp (by omega)).trans (inv_pow_le_inv_pow (by omega))
    exact zkBudget_le q R Z.qp r b (256 - a) hR hb hb6 (by omega) Z.δprog (Z.δhid + Z.δprog) Z.εcoll hδ hεc

end ShapeA

section WitnessA

open Classical in
/-- **The (b1) zero-knowledge premise at J v2 on ADMISSIBLE inputs** (twin of `B1HidJoint.JDeployedB1WitnessSJ`):
`FM` is over `JAdmInput R`, `hP` / `hdecomp_some` / `expSpec` are over admissible inputs and there is no `hnone_out`;
every other field is the SJ witness's. -/
structure JDeployedB1WitnessSA {Hdr PB Θ : Type}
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
  FM : Unit → FSModelD (QB Lq) Dig (JAdmInput R) (JFullSaltedCoins rJ tJ rB tB)
    (Option (ClsStmt Hdr) × Except Unit JFrames)
  hk : ∀ W, (FM W).k = jZKShape.pts
  hP : ∀ W H (x : JAdmInput R) c,
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x.1 c =
      (FM W).prove H x c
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
  hdecomp_some : ∀ W v verdict (x : JAdmInput R) (hx : classifySpecP R x.1 = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x.1, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1),
          fun s => (D2 W v verdict s).view ⟨x.1, hx⟩ (jL1CoinsEquiv (hJc W v) (hBc W v) cs.1.1)
            (cs.1.2 s)),
         cs.2)
  expSpec : ∀ W x H, JB1SpecJ (FM W) x H

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for `jDeployedShieldProtocolS`** from
`JDeployedB1WitnessSA` and the remap step (identical conclusion to `B1HidJoint.jDeployedS_zkL_and_sem_d63_b1J`). -/
theorem jDeployedS_zkL_and_sem_d63_b1A {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfigS Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (hRemap : RemapStepJ) (geom : JChunkGeom)
    (W : JDeployedB1WitnessSA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
    ZeroKnowledgeL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) εzkTarget ∧
      SemanticHidingL (classifyModelP R)
        (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
        (jPublishedLeak R geom) (fun q => εzkTarget q 1) := by
  let P := jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
  have hserved : ∀ a b, P.leak a = P.leak b → (classifySpecP R a).isSome = (classifySpecP R b).isSome :=
    fun _ _ hab => congrArg (fun t => t.2.2.2) hab
  have hstd : ∀ (wt : Unit) (x : shieldS0.Tok → ℕ),
      (classifySpecP R (standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x),
        P.leak x))).isSome = true ↔ (classifySpecP R x).isSome = true := fun wt x => by
    rw [standin_classifySpecP_eq R P hserved wt x]
  have hun : ∀ (wt : Unit) H (x : shieldS0.Tok → ℕ) c, ¬ (classifySpecP R x).isSome = true →
      P.prove H wt x c = (none, Except.error ()) := fun _ H x c h =>
    (jDeployedS_inadmissible_refuses Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB H x c
      (Option.not_isSome_iff_eq_none.mp h)).1
  have hHV : ∀ (wt : Unit) (x : JAdmInput R) (v : Fin (W.FM wt).k → Dig),
      (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map (fun c => (W.FM wt).out x c v) =
      (PMF.uniformOfFintype (JFullSaltedCoins rJ tJ rB tB)).map
        (fun c => (W.FM wt).out ⟨standin P wt ((classifyModelP R).publicPart ((classifyModelP R).forward wt x.1),
          P.leak x.1), (hstd wt x.1).mpr x.2⟩ c v) := by
    intro wt x v
    have hst := standin_classifySpecP_eq R P hserved wt x.1
    obtain ⟨verdict, hx⟩ : ∃ verdict, classifySpecP R x.1 = some verdict := Option.isSome_iff_exists.mp x.2
    have hx' := hst.trans hx
    exact jNativeTwoLevelSaltB_hHV jInstalledEpSpec shdP_L2Spec (W.rJv wt v) (W.tJv wt v) (W.rBv wt v) (W.tBv wt v)
      (jSaltCoinsEquiv (W.hJc wt v) (W.hBc wt v))
      (ZK60.Hiding.map_uniform_equiv (jSaltCoinsEquiv (W.hJc wt v) (W.hBc wt v)))
      W.ks W.qs (W.hc wt v) (W.D1 wt v verdict) (W.D2 wt v verdict) (W.build wt v verdict)
      (fun y c => (W.FM wt).out ⟨y.1, by rw [y.2]; rfl⟩ c v)
      (fun y c => W.hdecomp_some wt v verdict ⟨y.1, by rw [y.2]; rfl⟩ y.2 c) ⟨x.1, hx⟩ ⟨_, hx'⟩
  obtain ⟨hbase, hle⟩ := zk_within_target_of_shapeA (M := classifyModelP R) (P := P) hRemap jZKShape
    W.pOC W.hrun W.hbd (fun x => (classifySpecP R x).isSome = true) (fun _ => (none, Except.error ())) hun hstd
    W.FM W.hP hHV
    (fun wt => jProgBudgetK rJ tJ rB tB (W.FM wt).k)
    (fun wt => jCollBudgetKc rJ tJ rB tB (W.FM wt).k)
    (fun wt => jHidBudgetKUJ rJ tJ rB tB (W.FM wt).k)
    (fun wt x H z => jB1J_hK (W.expSpec wt x H) z)
    (fun wt x H => jB1J_hKc (W.expSpec wt x H) (le_of_eq (W.hk wt)))
    (fun wt q₂ x H Z' hZ => jB1J_hUJ (W.expSpec wt x H) q₂ Z' hZ)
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

end WitnessA

/-! ## Non-vacuity -/

section NonVac

/-- Premise: a node budget `n`; honest: `2 * chain + 3 * leaves + 2 * n ≤ 2 ^ 30` (the joint fit). -/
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

end ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit
