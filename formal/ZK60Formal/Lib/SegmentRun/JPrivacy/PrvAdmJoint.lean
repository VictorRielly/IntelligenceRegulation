/-
Admissible-input models for the joint hidden-query bound. The protocol, its stand-in simulator,
and the numerical privacy target are unchanged. A constant-refusal branch is handled directly
in the real experiment, so it needs no artificial model or exposure specification.

The concrete fixture has two admitted inputs and two refused inputs, a hidden uniform query,
and error 1/4 at one post-receipt query. Its hidden-hit event has probability 1/8.
Changing the refused branch to reveal the second input bit violates constant refusal.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1HidJoint
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.PrvAdmJoint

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

variable {Q D Coins : Type} [DecidableEq Q] {M : IntModel} {P : Protocol Q D Coins M} [Inhabited M.Input]
  [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins] [Nonempty Coins]

open Classical in
/-- A model is needed only on admissible inputs when the real protocol refuses elsewhere
and its stand-in preserves admissibility. The joint-exposure error is unchanged. -/
theorem oneStep_of_admModelJ [Inhabited D] (W : M.Weights)
    (adm : M.Input → Prop) (o₀ : P.Stmt × P.Receipt)
    (hun : ∀ H x c, ¬ adm x → P.prove H W x c = o₀)
    (hstd : ∀ x, adm (standin P W (M.publicPart (M.forward W x), P.leak x)) ↔ adm x)
    (FM : FSModelD Q D {x // adm x} Coins (P.Stmt × P.Receipt))
    (hP : ∀ H (x : {x // adm x}) c, P.prove H W x.1 c = FM.prove H x c)
    (hHV : ∀ x x' : {x // adm x},
      x'.1 = standin P W (M.publicPart (M.forward W x.1), P.leak x.1) →
      ∀ v : Fin FM.k → D, (PMF.uniformOfFintype Coins).map (fun c => FM.out x c v)
        = (PMF.uniformOfFintype Coins).map (fun c => FM.out x' c v))
    (K Kc KUJ : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1 H)).card ≤ Kc)
    (hUJ : ∀ (q₂ : ℕ) x (H : Q → D) (Z : (Q → D) → (P.Stmt × P.Receipt) → Finset Q),
      (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : Coins × (Fin FM.k → D) => ∃ i, ¬ FM.vis s.2 i
        ∧ FM.pts x s.1 H s.2 i ∈ Z (FM.progVis (FM.out x s.1 s.2) H s.2) (FM.out x s.1 s.2))).card
        ≤ q₂ * KUJ) :
    OneStep P W (fun q₁ q₂ => (((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))
      + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))) := by
  intro α A₁ q₁ hA₁ x A₂ q₂ hA₂
  by_cases hne : Nonempty {x // adm x}
  · obtain ⟨x₁⟩ := hne
    -- the inputs, made admissible (an inadmissible request is answered `o₀` in both worlds)
    obtain ⟨u, hu⟩ : ∃ u : α → {x // adm x}, ∀ a, u a = if h : adm (x a) then ⟨x a, h⟩ else x₁ :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu'⟩ : ∃ u' : α → {x // adm x}, ∀ a, u' a = if h : adm (x a) then
        ⟨standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)), (hstd (x a)).mpr h⟩ else x₁ :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨A₂', hA₂'⟩ : ∃ A₂' : α → P.Stmt × P.Receipt → OC Q D Bool,
        ∀ a o, A₂' a o = if adm (x a) then A₂ a o else A₂ a o₀ := ⟨_, fun _ _ => rfl⟩
    have hu_pos : ∀ a (h : adm (x a)), u a = ⟨x a, h⟩ := fun a h => (hu a).trans (dite_eq_left h)
    have hu_neg : ∀ a, ¬ adm (x a) → u a = x₁ := fun a h => (hu a).trans (dite_eq_right h)
    have hu'_pos : ∀ a (h : adm (x a)), u' a
        = ⟨standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)), (hstd (x a)).mpr h⟩ :=
      fun a h => (hu' a).trans (dite_eq_left h)
    have hu'_neg : ∀ a, ¬ adm (x a) → u' a = x₁ := fun a h => (hu' a).trans (dite_eq_right h)
    have hA₂W : ∀ a o, (A₂' a o).Bounded q₂ := by
      intro a o
      rw [hA₂']
      by_cases h : adm (x a)
      · rw [ite_eq_left h]
        exact hA₂ a o
      · rw [ite_eq_right h]
        exact hA₂ a o₀
    have hHV' : ∀ a (v : Fin FM.k → D), (PMF.uniformOfFintype Coins).map (fun c => FM.out (u a) c v)
        = (PMF.uniformOfFintype Coins).map (fun c => FM.out (u' a) c v) := by
      intro a v
      by_cases h : adm (x a)
      · have key : ∀ y y' : {x // adm x}, y = ⟨x a, h⟩ →
              y' = ⟨standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)), (hstd (x a)).mpr h⟩ →
              y'.1 = standin P W (M.publicPart (M.forward W y.1), P.leak y.1) := by
          intro y y' hy hy'
          subst hy
          subst hy'
          rfl
        exact hHV (u a) (u' a) (key _ _ (hu_pos a h) (hu'_pos a h)) v
      · have e : u a = u' a := (hu_neg a h).trans (hu'_neg a h).symm
        rw [e]
    have hstep := fs_stepJ FM A₁ q₁ hA₁ u u' hHV' K Kc KUJ q₂ hK hKc (hUJ q₂) A₂' hA₂W
      (fun _ => True)
    beta_reduce at hstep
    have hset : {p : (Q → D) × Coins | FM.realEv A₁ u A₂' (fun _ => True) p}
        = {p | (A₂ (A₁.run p.1) (P.prove p.1 W (x (A₁.run p.1)) p.2)).run p.1 = true} := by
      ext p
      show (True ∧ (A₂' (A₁.run p.1) (FM.prove p.1 (u (A₁.run p.1)) p.2)).run p.1 = true)
        ↔ (A₂ (A₁.run p.1) (P.prove p.1 W (x (A₁.run p.1)) p.2)).run p.1 = true
      rw [true_and]
      by_cases h : adm (x (A₁.run p.1))
      · have key : ∀ y : {x // adm x}, y = ⟨x (A₁.run p.1), h⟩ →
            FM.prove p.1 y p.2 = P.prove p.1 W (x (A₁.run p.1)) p.2 := by
          intro y hy
          subst hy
          exact (hP p.1 _ p.2).symm
        rw [hA₂', ite_eq_left h, key _ (hu_pos _ h)]
      · rw [hA₂', ite_eq_right h, hun p.1 (x (A₁.run p.1)) p.2 h]
    have hset' : {p : (Q → D) × Coins | FM.realEv A₁ u' A₂' (fun _ => True) p}
        = {p | (A₂ (A₁.run p.1) (P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))),
            P.leak (x (A₁.run p.1)))) p.2)).run p.1 = true} := by
      ext p
      show (True ∧ (A₂' (A₁.run p.1) (FM.prove p.1 (u' (A₁.run p.1)) p.2)).run p.1 = true)
        ↔ (A₂ (A₁.run p.1) (P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))),
            P.leak (x (A₁.run p.1)))) p.2)).run p.1 = true
      rw [true_and]
      by_cases h : adm (x (A₁.run p.1))
      · have key : ∀ y : {x // adm x},
            y = ⟨standin P W (M.publicPart (M.forward W (x (A₁.run p.1))), P.leak (x (A₁.run p.1))),
              (hstd (x (A₁.run p.1))).mpr h⟩ →
            FM.prove p.1 y p.2 = P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))),
              P.leak (x (A₁.run p.1)))) p.2 := by
          intro y hy
          subst hy
          exact (hP p.1 _ p.2).symm
        rw [hA₂', ite_eq_left h, key _ (hu'_pos _ h)]
      · have h' :¬ adm (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))), P.leak (x (A₁.run p.1)))) :=
          fun hs => h ((hstd (x (A₁.run p.1))).mp hs)
        rw [hA₂', ite_eq_right h, hun p.1 _ p.2 h']
    have hone : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {_H : Q → D | True} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun _ _ => trivial)
    rw [hset, hset', hone] at hstep
    simp only [one_mul] at hstep
    exact hstep
  · -- no admissible input at all: both worlds answer `o₀`
    have hall : ∀ y, ¬ adm y := fun y hy => hne ⟨⟨y, hy⟩⟩
    have e : ∀ p : (Q → D) × Coins, P.prove p.1 W (x (A₁.run p.1)) p.2
        = P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))), P.leak (x (A₁.run p.1)))) p.2 :=
      fun p => (hun p.1 _ p.2 (hall _)).trans (hun p.1 _ p.2 (hall _)).symm
    have eset : {p : (Q → D) × Coins | (A₂ (A₁.run p.1) (P.prove p.1 W (x (A₁.run p.1)) p.2)).run p.1 = true}
        = {p | (A₂ (A₁.run p.1) (P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))),
            P.leak (x (A₁.run p.1)))) p.2)).run p.1 = true} := by
      ext p
      show (A₂ (A₁.run p.1) (P.prove p.1 W (x (A₁.run p.1)) p.2)).run p.1 = true
        ↔ (A₂ (A₁.run p.1) (P.prove p.1 W (standin P W (M.publicPart (M.forward W (x (A₁.run p.1))),
            P.leak (x (A₁.run p.1)))) p.2)).run p.1 = true
      rw [e p]
    rw [eset]
    exact ⟨le_self_add, le_self_add⟩

open Classical in
/-- **Zero-knowledge from `FSModelD` with joint `(c, v)` hidden-query rate `δh` (`Z.δhid + Z.δprog`).** -/
theorem zk_within_target_of_admShapeJ [Inhabited D] [Inhabited Coins] (Z : ZKShape)
    (pOC : M.Weights → M.Input → Coins → OC Q D (P.Stmt × P.Receipt))
    (hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c) (hbd : ∀ W x c, (pOC W x c).Bounded Z.qp)
    (adm : M.Weights → M.Input → Prop) (o₀ : M.Weights → P.Stmt × P.Receipt)
    (hun : ∀ W H x c, ¬ adm W x → P.prove H W x c = o₀ W)
    (hstd : ∀ W x, adm W (standin P W (M.publicPart (M.forward W x), P.leak x)) ↔ adm W x)
    (FM : (W : M.Weights) → FSModelD Q D {x // adm W x} Coins (P.Stmt × P.Receipt))
    (hP : ∀ W H (x : {x // adm W x}) c, P.prove H W x.1 c = (FM W).prove H x c)
    (hHV : ∀ W (x x' : {x // adm W x}),
      x'.1 = standin P W (M.publicPart (M.forward W x.1), P.leak x.1) →
      ∀ v : Fin (FM W).k → D, (PMF.uniformOfFintype Coins).map (fun c => (FM W).out x c v)
        = (PMF.uniformOfFintype Coins).map (fun c => (FM W).out x' c v))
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
        (oneStep_of_admModelJ W (adm W) (o₀ W) (hun W) (hstd W) (FM W) (hP W) (hHV W) (K W) (Kc W) (KUJ W) (hK W) (hKc W) (hUJ W))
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

section NonVac

private abbrev refModel : IntModel where
  Weights := Unit
  Input := Bool × Bool
  Output := Unit
  PubOut := Unit
  HidOut := Unit
  admissible x := x.1 = true
  forward _ _ := ()
  publicPart _ := ()
  hiddenPart _ := ()

private abbrev refProtocol : Protocol (Fin 8) (Fin 8) (Fin 8) refModel where
  Stmt := Bool
  Receipt := Unit
  Salt := Unit
  Leak := Bool
  leak x := x.1
  ypub _ := ()
  opensIn _ _ _ _ := True
  opensOut _ _ _ _ := True
  prove _ _ x _ := (x.1, ())
  verify _ _ s _ := s

private abbrev refFM : FSModelD (Fin 8) (Fin 8) {x : Bool × Bool // x.1 = true}
    (Fin 8) (Bool × Unit) where
  k := 1
  dep _ _ _ := ∅
  pts _ c _ _ _ := c
  out _ _ _ := (true, ())
  vis _ _ := False
  vp _ _ _ _ := 0
  causal _ _ _ _ _ _ _ := rfl
  dep_sep _ _ _ _ _ := rfl
  sep _ _ _ _ _ _ := rfl
  vis_pts _ _ _ _ _ h := False.elim h

private theorem ref_hun (H : Fin 8 → Fin 8) (x : Bool × Bool) (c : Fin 8)
    (h : ¬ x.1 = true) : refProtocol.prove H () x c = (false, ()) := by
  change (x.1, ()) = (false, ())
  exact Prod.ext (Bool.eq_false_iff.mpr h) rfl

private theorem ref_hstd (x : Bool × Bool) :
    (standin refProtocol () ((), x.1)).1 = true ↔ x.1 = true := by
  have h := congrArg Prod.snd (standin_spec refProtocol () x)
  change (standin refProtocol () ((), x.1)).1 = x.1 at h
  rw [h]

private theorem ref_hP (H : Fin 8 → Fin 8) (x : {x : Bool × Bool // x.1 = true}) (c : Fin 8) :
    refProtocol.prove H () x.1 c = refFM.prove H x c := by
  change (x.1.1, ()) = (true, ())
  rw [x.2]

open Classical in
private theorem ref_filter_count (Z : Finset (Fin 8)) :
    (univ.filter (fun s : Fin 8 × (Fin 1 → Fin 8) => s.1 ∈ Z)).card = Z.card * 8 := by
  have he : univ.filter (fun s : Fin 8 × (Fin 1 → Fin 8) => s.1 ∈ Z) = Z ×ˢ univ := by
    ext s
    simp
  rw [he, card_product]
  simp

open Classical in
private theorem ref_hK (x : {x : Bool × Bool // x.1 = true}) (H : Fin 8 → Fin 8) (z : Fin 8) :
    (univ.filter (fun s : Fin 8 × (Fin refFM.k → Fin 8) =>
      ∃ i, refFM.pts x s.1 H s.2 i = z)).card ≤ 8 := by
  have h := ref_filter_count {z}
  simpa [refFM] using le_of_eq h

open Classical in
private theorem ref_hKc (x : {x : Bool × Bool // x.1 = true}) (H : Fin 8 → Fin 8) :
    (univ.filter (fun s : Fin 8 × (Fin refFM.k → Fin 8) =>
      ¬ Function.Injective (refFM.pts x s.1 H s.2) ∨
        ∃ i, refFM.pts x s.1 H s.2 i ∈ refFM.dep x s.1 H)).card ≤ 0 := by
  have hi : ∀ c : Fin 8, Function.Injective (fun _ : Fin 1 => c) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  simp only [refFM, Set.mem_empty_iff_false, exists_const, or_false]
  simp [hi]

open Classical in
private theorem ref_hUJ (q₂ : ℕ) (x : {x : Bool × Bool // x.1 = true}) (H : Fin 8 → Fin 8)
    (Z : (Fin 8 → Fin 8) → Bool × Unit → Finset (Fin 8))
    (hZ : ∀ H' o, (Z H' o).card ≤ q₂) :
    (univ.filter (fun s : Fin 8 × (Fin refFM.k → Fin 8) => ∃ i, ¬ refFM.vis s.2 i ∧
      refFM.pts x s.1 H s.2 i ∈ Z (refFM.progVis (refFM.out x s.1 s.2) H s.2)
        (refFM.out x s.1 s.2))).card ≤ q₂ * 8 := by
  have he := ref_filter_count (Z H (true, ()))
  have hb := (le_of_eq he).trans (Nat.mul_le_mul_right 8 (hZ H (true, ())))
  have hp : ∀ o v, refFM.progVis o H v = H := by
    intro o v
    funext z
    simp [B1DepFS.FSModelD.progVis, refFM]
  simpa only [hp, refFM, not_false_eq_true, true_and, exists_const] using hb

/-- Concrete use of the remap, including both admitted and refused requests. -/
theorem ref_oneStep :
    OneStep refProtocol () (fun q₁ q₂ =>
      (((2 * (q₁ * 8 + 2 * 0)) : ℕ) : ℝ≥0∞) / 64 + (((2 * (q₂ * 8)) : ℕ) : ℝ≥0∞) / 64) := by
  classical
  have h := oneStep_of_admModelJ (P := refProtocol) () (fun x => x.1 = true) (false, ())
    ref_hun ref_hstd refFM ref_hP (fun _ _ _ _ => rfl) 8 0 8 ref_hK
    (fun x H => by
      have hi : ∀ c : Fin 8, Function.Injective (fun _ : Fin 1 => c) :=
        fun _ _ _ _ => Subsingleton.elim _ _
      simp [refFM, hi])
    (fun q₂ x H Z hZ => by
      have he := ref_filter_count (Z H (true, ()))
      have hb := (le_of_eq he).trans (Nat.mul_le_mul_right 8 (hZ H (true, ())))
      have hp : ∀ o v, refFM.progVis o H v = H := by
        intro o v
        funext z
        simp [B1DepFS.FSModelD.progVis, refFM]
      simpa only [hp, refFM, not_false_eq_true, true_and, exists_const] using hb)
  simpa [refFM] using h

/-- The hidden singleton hit is positive, while its one-query hybrid error is below one. -/
theorem ref_positive_hit :
    (PMF.uniformOfFintype (Fin 8 × (Fin 1 → Fin 8))).toOuterMeasure {s | s.1 = 0}
      = (1 : ℝ≥0∞) / 8 := by
  have h := prob_filter (fun s : Fin 8 × (Fin 1 → Fin 8) => s.1 = 0)
  have hc : (univ.filter (fun s : Fin 8 × (Fin 1 → Fin 8) => s.1 = 0)).card = 8 := by
    simpa using ref_filter_count {0}
  rw [h, hc]
  norm_num only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, pow_one]
  simpa only [mul_one, show (8 : ℝ≥0∞) * 8 = 64 by norm_num] using
    (ENNReal.mul_div_mul_left (c := (8 : ℝ≥0∞)) 1 8 (by norm_num) (by norm_num))

private def refBadProtocol : Protocol (Fin 8) (Fin 8) (Fin 8) refModel :=
  { refProtocol with prove := fun _ _ x _ => (x.2, ()) }

/-- Failure control: exposing the second bit on refused requests breaks constant refusal. -/
theorem ref_bad_refusal : ¬ (∀ (H : Fin 8 → Fin 8) (x : Bool × Bool) (c : Fin 8),
    ¬ x.1 = true → refBadProtocol.prove H () x c = (false, ())) := by
  intro h
  have he := h (fun _ => 0) (false, true) 0 (by decide)
  exact Bool.noConfusion (congrArg Prod.fst he)

open Classical in
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 8 → Fin 8
  premises H := H 0 = 0
  honestAccepts H :=
    refProtocol.verify H () (refProtocol.prove H () (true, false) 0).1 () = true ∧
    refProtocol.prove H () (false, true) 0 = (false, ()) ∧
    OneStep refProtocol () (fun q₁ q₂ =>
      (((2 * (q₁ * 8 + 2 * 0)) : ℕ) : ℝ≥0∞) / 64 + (((2 * (q₂ * 8)) : ℕ) : ℝ≥0∞) / 64) ∧
    (PMF.uniformOfFintype (Fin 8 × (Fin 1 → Fin 8))).toOuterMeasure {s | s.1 = 0} = (1 : ℝ≥0∞) / 8 ∧
    (0 : ℝ≥0∞) < 1 / 8 ∧ (0 : ℝ≥0∞) + (2 * (1 * 8)) / 64 < 1 ∧
    ¬ (∀ (G : Fin 8 → Fin 8) (x : Bool × Bool) (c : Fin 8),
      ¬ x.1 = true → refBadProtocol.prove G () x c = (false, ()))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ => 0, rfl, rfl, rfl, ref_oneStep, ref_positive_hit, ?_, ?_, ref_bad_refusal⟩
  · norm_num
  · norm_num only [zero_add, one_mul, Nat.cast_ofNat]
    exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.PrvAdmJoint



