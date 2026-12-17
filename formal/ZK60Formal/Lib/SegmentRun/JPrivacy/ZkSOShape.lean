/-
Route (b1), D110, finding b1-inadm-2, option (b), twin framework step 2: **zero-knowledge from an output-reading
receipt model** (`oneStep_of_fsModelO`, `zk_within_target_of_shapeO`), twins of `B1HidJoint.oneStep_of_fsModelJ` /
`zk_within_target_of_shapeJ` with the same budgets and the same conclusion; only the hidden-query premise reads the
visibility at the actual output.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the one-point model of `ZkSOFS` is honest-equal to its visibility-free
view; failure control (`nonVacuity_discriminates`): its point is visible at `true` and not at `false`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSOFS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSOShape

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

section ShapeO

variable {Q D Coins : Type} [DecidableEq Q] {M : IntModel} {P : Protocol Q D Coins M} [Inhabited M.Input]
  [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins] [Nonempty Coins]

open Classical in
theorem oneStep_of_fsModelO [Inhabited D] (W : M.Weights)
    (FM : FSModelO Q D M.Input Coins (P.Stmt × P.Receipt))
    (hP : ∀ H x c, P.prove H W x c = FM.prove H x c)
    (hHV : ∀ x (v : Fin FM.k → D), (PMF.uniformOfFintype Coins).map (fun c => FM.out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => FM.out (standin P W (M.publicPart (M.forward W x), P.leak x)) c v))
    (K Kc KUJ : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1 H)).card ≤ Kc)
    (hUJ : ∀ (q₂ : ℕ) x (H : Q → D) (Z : (Q → D) → (P.Stmt × P.Receipt) → Finset Q),
      (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : Coins × (Fin FM.k → D) => ∃ i, ¬ FM.vis (FM.out x s.1 s.2) s.2 i
        ∧ FM.pts x s.1 H s.2 i ∈ Z (FM.progVis (FM.out x s.1 s.2) H s.2) (FM.out x s.1 s.2))).card
        ≤ q₂ * KUJ) :
    OneStep P W (fun q₁ q₂ => (((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))
      + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))) := by
  intro α A₁ q₁ hA₁ x A₂ q₂ hA₂
  have hstd := fs_stepO FM A₁ q₁ hA₁ x
    (fun a => standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)))
    (fun a v => hHV (x a) v) K Kc KUJ q₂ hK hKc (hUJ q₂) A₂ hA₂ (fun _ => True)
  beta_reduce at hstd
  have hset : ∀ u : α → M.Input, {p : (Q → D) × Coins | FM.toD.realEv A₁ u A₂ (fun _ => True) p}
      = {p | (A₂ (A₁.run p.1) (P.prove p.1 W (u (A₁.run p.1)) p.2)).run p.1 = true} := by
    intro u
    ext p
    simp only [Set.mem_ofPred_eq, FSModelD.realEv, true_and, hP, FSModelO.prove_toD]
  have hone : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {_H : Q → D | True} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun _ _ => trivial)
  rw [hset, hset, hone] at hstd
  simp only [one_mul] at hstd
  exact hstd

open Classical in
/-- **Zero-knowledge from `FSModelO`** (twin of `B1HidJoint.zk_within_target_of_shapeJ`: same budgets, same error). -/
theorem zk_within_target_of_shapeJ [Inhabited D] [Inhabited Coins] (Z : ZKShape)
    (pOC : M.Weights → M.Input → Coins → OC Q D (P.Stmt × P.Receipt))
    (hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c) (hbd : ∀ W x c, (pOC W x c).Bounded Z.qp)
    (FM : M.Weights → FSModelO Q D M.Input Coins (P.Stmt × P.Receipt))
    (hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c)
    (hHV : ∀ W x (v : Fin (FM W).k → D), (PMF.uniformOfFintype Coins).map (fun c => (FM W).out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => (FM W).out (standin P W (M.publicPart (M.forward W x), P.leak x)) c v))
    (K Kc KUJ : M.Weights → ℕ)
    (hK : ∀ W x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W)
    (hKc : ∀ W x (H : Q → D), (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2) ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1 H)).card
        ≤ Kc W)
    (hUJ : ∀ W (q₂ : ℕ) x (H : Q → D) (Z' : (Q → D) → (P.Stmt × P.Receipt) → Finset Q),
      (∀ H' o, (Z' H' o).card ≤ q₂) →
      (univ.filter (fun s : Coins × (Fin (FM W).k → D) => ∃ i, ¬ (FM W).vis ((FM W).out x s.1 s.2) s.2 i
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
        (oneStep_of_fsModelO W (FM W) (hP W) (hHV W) (K W) (Kc W) (KUJ W) (hK W) (hKc W) (hUJ W))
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

end ShapeO

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JPrivacy.ZkSOFS (fxModelO)

/-- Premise: an output; honest: the honest provers of the model and of its visibility-free view agree, and the point
is visible at that output. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises o := o = true
  honestAccepts o := fxModelO.prove (fun _ => false) o () = fxModelO.toD.prove (fun _ => false) o () ∧
    fxModelO.vis o (fun _ => true) ⟨0, Nat.one_pos⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, rfl, rfl⟩

/-- Failure control: at the output `false` the point is not visible. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := fun h => Bool.false_ne_true h.2

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSOShape
