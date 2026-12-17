/-
Route (b1), D110, joint hidden-query counting (`B1HidJoint`): resolves the refusing-`v` visibility obstruction
(`b1-refuse-vis`) in `ZKW16Step.hid_card` / `B1DepFS.FSModelD.hid_card` / `B1ExposureSpecD.hexposes` without
modifying `B1DepFS.lean` or any existing file.

On a refusing answer vector `v_ref` that agrees with an accepting prefix through an early transcript absorb whose
payload varies over a small coin field (such as `pb-scalar` over Goldilocks `Fp2`, `|Fp2| ≤ 2^128 < 2^256`) and refuses at a
later challenge, `out x c v_ref` omits the transcript body (so `vis v_ref i_sc` cannot be `True`), while fixing
`v_ref` before counting over `c` leaves at most `|Fp2|` distinct values for `pts x c H v_ref i_sc` (violating both
`B1ExposureSpecD.hexposes` by pigeonhole and `hid_card`'s per-`v` `hU` bound `KU = leaves · |C| / 2^256`).

Here we bound `FSModelD.hidEv` **jointly over `C × (Fin M.k → D)` at fixed `H`** (`hid_cardJ`, `fs_stepJ`,
`oneStep_of_fsModelJ`, `zk_within_target_of_shapeJ`):
* on `accepts v`, hidden queries are bounded fibre-by-fibre over `c` via `c`-lenses `hsel` (`≤ nH · |C| / 2^256`);
* on `¬ accepts v`, `out` and `progVis` depend only on a fixed refusal-visible coordinate subset `refDep : Finset (Fin M.k)`
  (for J v2, `{i_tokRoot} ∪ VisRefuse`, 10 indices), and every hidden index `i` already exposes a 256-bit (or 512-bit)
  coordinate disjoint from `refDep` via `sel` / `sel₂` (`b1_mem_card_on`), giving `≤ q₂ · (Z.δhid + Z.δprog)`.

With `jZKShape` unchanged, `δprog + (δhid + δprog) ≤ 2^30 · 2^-256` (`a = 30, b = 29, c = 28, r = 64`,
`r + b + 123 + a = 246 ≤ 256`, 10 bits of headroom), yielding the **identical** D63 `ZeroKnowledgeL` and
`SemanticHidingL` conclusions at `εzkTarget` and `jPublishedLeak R geom` (`jDeployedS_zkL_and_sem_d63_b1J`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete causal 2-point refusing model with `|D| = 4` and a 1-bit
refusal-era coin payload (`|Fin 2| < |D|`) admits an explicit `B1ExposureSpecJ` (`fxSpecJ`), while its failure
control proves `IsEmpty (B1ExposureSpecD fxModelJ () H)` by pigeonhole (`4 ≤ 2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1DepFS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint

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

/-! ## 1. Line-invariant set-hit counting on a class `A` -/

section ExposureOn

variable {Ω E Q Y : Type}

/-- **A query set depending on a line-invariant value, inside a line-invariant class `A`**: if `q` is injective along
the selected lines through `A` and `f` is constant along those lines, then `#{q ω ∈ Z (f ω) ∧ A ω} · |E| ≤ #A · m`. -/
theorem b1_mem_card_on [Fintype Ω] [Fintype E] [DecidableEq Q] {σ : Ω → B1Lens Ω E} (hσ : LineInv σ)
    (q : Ω → Q) (A : Ω → Prop) [DecidablePred A] (hA : ∀ ω e, A ((σ ω).set ω e) ↔ A ω)
    (hq : ∀ ω, A ω → ∀ e e', q ((σ ω).set ω e) = q ((σ ω).set ω e') → e = e')
    (f : Ω → Y) (hf : ∀ ω e, A ω → f ((σ ω).set ω e) = f ω)
    (Z : Y → Finset Q) (m : ℕ) (hZ : ∀ y, (Z y).card ≤ m) :
    (univ.filter (fun ω => q ω ∈ Z (f ω) ∧ A ω)).card * Fintype.card E ≤ (univ.filter A).card * m := by
  have h := b1_line_card hσ (fun ω => q ω ∈ Z (f ω) ∧ A ω) (fun ω => if A ω then m else 0) (fun ω => by
    by_cases hω : A ω
    · rw [ite_eq_left hω]
      have hinj : Set.InjOn (fun e => q ((σ ω).set ω e))
          ↑(univ.filter (fun e => q ((σ ω).set ω e) ∈ Z (f ((σ ω).set ω e)) ∧ A ((σ ω).set ω e))) :=
        fun a _ b _ hab => hq ω hω a b hab
      have hmaps : Set.MapsTo (fun e => q ((σ ω).set ω e))
          ↑(univ.filter (fun e => q ((σ ω).set ω e) ∈ Z (f ((σ ω).set ω e)) ∧ A ((σ ω).set ω e)))
          ↑(Z (f ω)) := by
        intro e he
        simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
        rw [hf ω e hω] at he
        exact he.1
      exact (card_le_card_of_injOn _ hmaps hinj).trans (hZ (f ω))
    · rw [ite_eq_right hω]
      refine Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun e _ he => ?_)))
      exact hω ((hA ω e).mp he.2))
  have hsum : ∑ ω : Ω, (if A ω then m else 0) = (univ.filter A).card * m := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  rw [← hsum]
  exact h

end ExposureOn

/-! ## 2. Joint `(c, v)` hidden-query bound and one-step hybrid for `FSModelD` -/

section JointStep

variable {Q D X C Out α : Type} [DecidableEq Q] [Inhabited D] [Fintype Q] [Fintype D] [Fintype C]

omit [Inhabited D] in
open Classical in
/-- **Joint hidden-query count at fixed `H`**: bounds `FSModelD.hidEv` directly over `C × (Fin M.k → D)` without
fixing `v` first. -/
theorem hid_cardJ (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool)
    (F : α → Prop) (q₂ : ℕ) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (KUJ : ℕ)
    (hUJ : ∀ x (H : Q → D) (Z : (Q → D) → Out → Finset Q), (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis s.2 i
        ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2))).card ≤ q₂ * KUJ) :
    (univ.filter (M.hidEv A₁ x A₂ F)).card ≤ (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₂ * KUJ) := by
  classical
  rw [card_filter_prod]
  calc ∑ H : Q → D, (univ.filter (fun s : C × (Fin M.k → D) => M.hidEv A₁ x A₂ F (H, s))).card
      ≤ ∑ H : Q → D, (if F (A₁.run H) then q₂ * KUJ else 0) := by
        refine sum_le_sum fun H _ => ?_
        by_cases hF : F (A₁.run H)
        · rw [ite_eq_left hF]
          let Z : (Q → D) → Out → Finset Q := fun H' o => (OC.queries H' (A₂ (A₁.run H) o)).toFinset
          have hZ : ∀ H' o, (Z H' o).card ≤ q₂ := fun H' o =>
            (List.toFinset_card_le _).trans (OC.length_queries_le _ _ q₂ (hA₂ _ o))
          have hsub : univ.filter (fun s : C × (Fin M.k → D) => M.hidEv A₁ x A₂ F (H, s))
              ⊆ univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis s.2 i
                ∧ M.pts (x (A₁.run H)) s.1 H s.2 i
                    ∈ Z (M.progVis (M.out (x (A₁.run H)) s.1 s.2) H s.2) (M.out (x (A₁.run H)) s.1 s.2)) := by
            intro s hs
            obtain ⟨-, z, hz, i, hi, hpi⟩ := (mem_filter.mp hs).2
            exact mem_filter.mpr ⟨mem_univ _, i, hi, by rw [hpi]; exact List.mem_toFinset.mpr hz⟩
          exact (card_le_card hsub).trans (hUJ (x (A₁.run H)) H Z hZ)
        · rw [ite_eq_right hF]
          exact Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s _ h => hF h.1))
    _ = (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₂ * KUJ) := by
        rw [← sum_filter, sum_const, smul_eq_mul]

open Classical in
/-- **One receipt, honest on `x` versus honest on `x'`** for `FSModelD` with joint `(c, v)` hidden-query bound `KUJ`. -/
theorem fs_stepJ [Nonempty D] [Nonempty C] (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (q₁ : ℕ)
    (hA₁ : A₁.Bounded q₁) (x x' : α → X)
    (hHV : ∀ a (v : Fin M.k → D), (PMF.uniformOfFintype C).map (fun c => M.out (x a) c v)
      = (PMF.uniformOfFintype C).map (fun c => M.out (x' a) c v))
    (K Kc KUJ q₂ : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card ≤ Kc)
    (hUJ : ∀ x (H : Q → D) (Z : (Q → D) → Out → Finset Q), (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis s.2 i
        ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2))).card ≤ q₂ * KUJ)
    (A₂ : α → Out → OC Q D Bool) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (F : α → Prop) :
    (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x' A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D)))
      ∧ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x' A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))) := by
  classical
  have hprogStep : ∀ u : α → X,
      (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
          (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card
        ≤ (univ.filter (M.progEv A₁ u A₂ F)).card
          + (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₁ * K + Kc)
      ∧ (univ.filter (M.progEv A₁ u A₂ F)).card
        ≤ (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
            (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card
          + (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₁ * K + Kc) := by
    intro u
    obtain ⟨c1, c2⟩ := apCountD (y := fun a c H v => M.pts (u a) c H v) (A₁ := A₁)
      (dep := fun a c H => M.dep (u a) c H)
      (fun a c H => M.causal (u a) c H) (fun a c H H' h => M.dep_sep (u a) c H H' h)
      (fun a c H H' v h => M.sep (u a) c H H' v h) (fun a c v => A₂ a (M.out (u a) c v)) F
    have hb := apBad_cardD (y := fun a c H v => M.pts (u a) c H v) (dep := fun a c H => M.dep (u a) c H)
      A₁ q₁ hA₁ K Kc (fun a H z => hK (u a) H z) (fun a H => hKc (u a) H) F
    have e : univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apIdeal
        (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)
        = univ.filter (M.progEv A₁ u A₂ F) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and]
      rfl
    rw [e] at c1 c2
    exact ⟨c1.trans (Nat.add_le_add_left hb _), c2.trans (Nat.add_le_add_left hb _)⟩
  obtain ⟨px1, px2⟩ := hprogStep x
  obtain ⟨py1, py2⟩ := hprogStep x'
  obtain ⟨ux1, ux2⟩ := FSModelD.unprog_count M A₁ x A₂ F
  obtain ⟨uy1, uy2⟩ := FSModelD.unprog_count M A₁ x' A₂ F
  have hW := FSModelD.unprog_law_eq M A₁ x x' hHV A₂ F
  have cx := FSModelD.coll_card M A₁ x F Kc hKc
  have cy := FSModelD.coll_card M A₁ x' F Kc hKc
  have hx := hid_cardJ M A₁ x A₂ F q₂ hA₂ KUJ hUJ
  have hy' := hid_cardJ M A₁ x' A₂ F q₂ hA₂ KUJ hUJ
  set NF := (univ.filter (fun H : Q → D => F (A₁.run H))).card
  set Rx := (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
      (fun a c H v => M.pts (x a) c H v) A₁ (fun a c v => A₂ a (M.out (x a) c v)) ω)).card
  set Ry := (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
      (fun a c H v => M.pts (x' a) c H v) A₁ (fun a c v => A₂ a (M.out (x' a) c v)) ω)).card
  have hB : NF * (q₁ * K + Kc) + (NF * Kc + NF * (q₂ * KUJ))
      + (NF * Kc + NF * (q₂ * KUJ)) + NF * (q₁ * K + Kc)
      = NF * (2 * (q₁ * K + 2 * Kc) + 2 * (q₂ * KUJ)) := by ring
  have hxy : Rx ≤ Ry + NF * (2 * (q₁ * K + 2 * Kc) + 2 * (q₂ * KUJ)) := by rw [← hB]; omega
  have hyx : Ry ≤ Rx + NF * (2 * (q₁ * K + 2 * Kc) + 2 * (q₂ * KUJ)) := by rw [← hB]; omega
  have hΩ : Fintype.card ((Q → D) × (C × (Fin M.k → D))) =
      Fintype.card (Q → D) * Fintype.card (C × (Fin M.k → D)) := Fintype.card_prod _ _
  have hNH0 : (Fintype.card (Q → D) : ℝ≥0∞) ≠ 0 := by simp
  have hNHt : (Fintype.card (Q → D) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hconv : ∀ R R' : ℕ, R ≤ R' + NF * (2 * (q₁ * K + 2 * Kc) + 2 * (q₂ * KUJ)) →
      (R : ℝ≥0∞) / Fintype.card ((Q → D) × (C × (Fin M.k → D)))
        ≤ (R' : ℝ≥0∞) / Fintype.card ((Q → D) × (C × (Fin M.k → D)))
          + (NF : ℝ≥0∞) / Fintype.card (Q → D)
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))) := by
    intro R R' h
    rw [hΩ]
    calc (R : ℝ≥0∞) / ((Fintype.card (Q → D) * Fintype.card (C × (Fin M.k → D)) : ℕ) : ℝ≥0∞)
        ≤ ((R' + NF * (2 * (q₁ * K + 2 * Kc) + 2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞)
            / ((Fintype.card (Q → D) * Fintype.card (C × (Fin M.k → D)) : ℕ) : ℝ≥0∞) := by gcongr
      _ = _ := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hNH0) (Or.inl hNHt)]
          ring
  have hreal : ∀ u : α → X,
      (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ u A₂ F p}
        = ((univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
            (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card : ℝ≥0∞)
          / Fintype.card ((Q → D) × (C × (Fin M.k → D))) := by
    intro u
    rw [FSModelD.real_count_eq M A₁ u A₂ F]
    exact prob_filter _
  have hF : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
      = (NF : ℝ≥0∞) / Fintype.card (Q → D) := prob_filter _
  rw [hreal x, hreal x', hF]
  exact ⟨hconv Rx Ry hxy, hconv Ry Rx hyx⟩

end JointStep

section ShapeJ

variable {Q D Coins : Type} [DecidableEq Q] {M : IntModel} {P : Protocol Q D Coins M} [Inhabited M.Input]
  [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins] [Nonempty Coins]

open Classical in
theorem oneStep_of_fsModelJ [Inhabited D] (W : M.Weights)
    (FM : FSModelD Q D M.Input Coins (P.Stmt × P.Receipt))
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
      (univ.filter (fun s : Coins × (Fin FM.k → D) => ∃ i, ¬ FM.vis s.2 i
        ∧ FM.pts x s.1 H s.2 i ∈ Z (FM.progVis (FM.out x s.1 s.2) H s.2) (FM.out x s.1 s.2))).card
        ≤ q₂ * KUJ) :
    OneStep P W (fun q₁ q₂ => (((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))
      + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))) := by
  intro α A₁ q₁ hA₁ x A₂ q₂ hA₂
  have hstd := fs_stepJ FM A₁ q₁ hA₁ x
    (fun a => standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)))
    (fun a v => hHV (x a) v) K Kc KUJ q₂ hK hKc (hUJ q₂) A₂ hA₂ (fun _ => True)
  beta_reduce at hstd
  have hset : ∀ u : α → M.Input, {p : (Q → D) × Coins | FM.realEv A₁ u A₂ (fun _ => True) p}
      = {p | (A₂ (A₁.run p.1) (P.prove p.1 W (u (A₁.run p.1)) p.2)).run p.1 = true} := by
    intro u
    ext p
    simp only [Set.mem_ofPred_eq, FSModelD.realEv, true_and, hP]
  have hone : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {_H : Q → D | True} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun _ _ => trivial)
  rw [hset, hset, hone] at hstd
  simp only [one_mul] at hstd
  exact hstd

open Classical in
/-- **Zero-knowledge from `FSModelD` with joint `(c, v)` hidden-query rate `δh` (`Z.δhid + Z.δprog`).** -/
theorem zk_within_target_of_shapeJ [Inhabited D] [Inhabited Coins] (Z : ZKShape)
    (pOC : M.Weights → M.Input → Coins → OC Q D (P.Stmt × P.Receipt))
    (hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c) (hbd : ∀ W x c, (pOC W x c).Bounded Z.qp)
    (FM : M.Weights → FSModelD Q D M.Input Coins (P.Stmt × P.Receipt))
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
        (oneStep_of_fsModelJ W (FM W) (hP W) (hHV W) (K W) (Kc W) (KUJ W) (hK W) (hKc W) (hUJ W))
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

end ShapeJ

/-! ## 3. Joint exposure specification `B1ExposureSpecJ` -/

section SpecJ

variable {Q D X C Out : Type} [DecidableEq Q]

open Classical in
/-- **Joint (b1) exposure specification for `FSModelD` at `(x, H)`**: splits `v` into `accepts v` (unopened salted
leaves hidden, exposed by `c`-lenses `hsel`) and `¬ accepts v` (`out` and `progVis` determined by `v|_{refDep}`,
and every refusal-hidden point's `sel`/`sel₂` leaves `v|_{refDep}` fixed). -/
structure B1ExposureSpecJ (M : FSModelD Q D X C Out) (x : X) (H : Q → D) where
  sel : Fin M.k → C × (Fin M.k → D) → B1Lens (C × (Fin M.k → D)) D
  sel_line : ∀ i, LineInv (sel i)
  exposes : ∀ i, Exposes (sel i) (ptAtD M x H i)
  pair : ∀ i' i : Fin M.k, i'.val < i.val → ∀ ω,
    (∀ e, ptAtD M x H i' ((sel i ω).set ω e) = ptAtD M x H i' ω) ∨
      (∀ e, ptAtD M x H i' ((sel i ω).set ω e) ≠ ptAtD M x H i ((sel i ω).set ω e))
  depF : Finset Q
  dep_sub : ∀ c, M.dep x c H ⊆ ↑depF
  dbl : Fin M.k → C × (Fin M.k → D) → Prop
  sel₂ : Fin M.k → C × (Fin M.k → D) → B1Lens (C × (Fin M.k → D)) (D × D)
  sel₂_line : ∀ i, LineInv (sel₂ i)
  exposes₂ : ∀ i ω, dbl i ω → ∀ e e',
    ptAtD M x H i ((sel₂ i ω).set ω e) = ptAtD M x H i ((sel₂ i ω).set ω e') → e = e'
  dbl_line : ∀ i ω e, dbl i ((sel i ω).set ω e) ↔ dbl i ω
  dbl_line₂ : ∀ i ω e, dbl i ((sel₂ i ω).set ω e) ↔ dbl i ω
  nS : ℕ
  nD : ℕ
  cntS : ∀ ω, (univ.filter (fun i => ¬ dbl i ω)).card ≤ nS
  cntD : ∀ ω, (univ.filter (fun i => dbl i ω)).card ≤ nD
  /-- Accepting answer vectors (where every transcript point and opened leaf is visible). -/
  accepts : (Fin M.k → D) → Prop
  hsel : Fin M.k → (Fin M.k → D) → C → B1Lens C D
  hsel_line : ∀ i v, LineInv (hsel i v)
  hexposes : ∀ i v, accepts v → ¬ M.vis v i → Exposes (hsel i v) (fun c => M.pts x c H v i)
  hout : ∀ i v, accepts v → ¬ M.vis v i → ∀ c e, M.out x ((hsel i v c).set c e) v = M.out x c v
  nH : ℕ
  cntH : ∀ v, accepts v → (univ.filter (fun i => ¬ M.vis v i)).card ≤ nH
  /-- Refusal-visible coordinate support (for J v2, `{i_tokRoot} ∪ VisRefuse`). -/
  refDep : Finset (Fin M.k)
  oR : ({j : Fin M.k // j ∈ refDep} → D) → Out
  pR : ({j : Fin M.k // j ∈ refDep} → D) → (Q → D)
  href : ∀ c v, ¬ accepts v →
    M.out x c v = oR (fun j => v j.1) ∧ M.progVis (M.out x c v) H v = pR (fun j => v j.1)
  hsel_ref : ∀ i ω (e : D), (∃ v, ¬ accepts v ∧ ¬ M.vis v i) → ∀ j ∈ refDep,
    ¬ dbl i ω → ((sel i ω).set ω e).2 j = ω.2 j
  hsel₂_ref : ∀ i ω (e : D × D), (∃ v, ¬ accepts v ∧ ¬ M.vis v i) → ∀ j ∈ refDep,
    dbl i ω → ((sel₂ i ω).set ω e).2 j = ω.2 j

namespace B1ExposureSpecJ

variable {M : FSModelD Q D X C Out} {x : X} {H : Q → D}

open Classical in
theorem hK [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecJ M x H) (z : Q) :
    (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card
      ≤ Fintype.card (C × (Fin M.k → D)) * S.nS / Fintype.card D
        + Fintype.card (C × (Fin M.k → D)) * S.nD / Fintype.card (D × D) := by
  set N := Fintype.card (C × (Fin M.k → D))
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  have hDD0 : 0 < Fintype.card (D × D) := Fintype.card_pos
  have hS : ∀ i, (univ.filter (fun ω : C × (Fin M.k → D) => ptAtD M x H i ω = z ∧ ¬ S.dbl i ω)).card
      * Fintype.card D ≤ (univ.filter (fun ω => ¬ S.dbl i ω)).card := fun i =>
    b1_hit_card_on (S.sel_line i) (ptAtD M x H i) (fun ω => ¬ S.dbl i ω)
      (fun ω e => not_congr (S.dbl_line i ω e)) (fun ω _ => S.exposes i ω) z
  have hDb : ∀ i, (univ.filter (fun ω : C × (Fin M.k → D) => ptAtD M x H i ω = z ∧ S.dbl i ω)).card
      * Fintype.card (D × D) ≤ (univ.filter (fun ω => S.dbl i ω)).card := fun i =>
    b1_hit_card_on (S.sel₂_line i) (ptAtD M x H i) (fun ω => S.dbl i ω)
      (fun ω e => S.dbl_line₂ i ω e) (fun ω h => S.exposes₂ i ω h) z
  have sS : (∑ i : Fin M.k, (univ.filter (fun ω : C × (Fin M.k → D) =>
      ptAtD M x H i ω = z ∧ ¬ S.dbl i ω)).card) ≤ N * S.nS / Fintype.card D := by
    rw [Nat.le_div_iff_mul_le hD0, sum_mul]
    exact (sum_le_sum fun i _ => hS i).trans (B1ExposureSpec.sum_card_le (fun i ω => ¬ S.dbl i ω) S.nS S.cntS)
  have sD : (∑ i : Fin M.k, (univ.filter (fun ω : C × (Fin M.k → D) =>
      ptAtD M x H i ω = z ∧ S.dbl i ω)).card) ≤ N * S.nD / Fintype.card (D × D) := by
    rw [Nat.le_div_iff_mul_le hDD0, sum_mul]
    exact (sum_le_sum fun i _ => hDb i).trans (B1ExposureSpec.sum_card_le (fun i ω => S.dbl i ω) S.nD S.cntD)
  have hsub : univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)
      ⊆ (univ : Finset (Fin M.k)).biUnion (fun i => univ.filter (fun ω => ptAtD M x H i ω = z)) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hs ⊢
    exact hs
  calc (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card
      ≤ ∑ i : Fin M.k, (univ.filter (fun ω => ptAtD M x H i ω = z)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ = ∑ i : Fin M.k, ((univ.filter (fun ω => ptAtD M x H i ω = z ∧ ¬ S.dbl i ω)).card
          + (univ.filter (fun ω => ptAtD M x H i ω = z ∧ S.dbl i ω)).card) :=
        sum_congr rfl fun i _ => B1ExposureSpec.card_split (fun ω => ptAtD M x H i ω = z) (fun ω => S.dbl i ω)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add sS sD

open Classical in
theorem hKc [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecJ M x H) :
    (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card
      ≤ (univ.filter (fun p : Fin M.k × Fin M.k => p.1.val < p.2.val)).card
          * (Fintype.card (C × (Fin M.k → D)) / Fintype.card D)
        + M.k * (Fintype.card (C × (Fin M.k → D)) * S.depF.card / Fintype.card D) := by
  set N := Fintype.card (C × (Fin M.k → D))
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  let Ω := C × (Fin M.k → D)
  let pairs : Finset (Fin M.k × Fin M.k) := univ.filter (fun p => p.1.val < p.2.val)
  let badPairs : Finset Ω := pairs.biUnion (fun p => univ.filter (fun ω => ptAtD M x H p.1 ω = ptAtD M x H p.2 ω))
  let badDep : Finset Ω := (univ : Finset (Fin M.k)).biUnion (fun i => univ.filter (fun ω => ptAtD M x H i ω ∈ S.depF))
  have hsub : univ.filter (fun s : Ω =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H) ⊆ badPairs ∪ badDep := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [mem_union]
    rcases hs with hni | ⟨i, hi⟩
    · left
      simp only [Function.Injective, not_forall] at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      have hneVal : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      simp only [badPairs, mem_biUnion, pairs, mem_filter, mem_univ, true_and]
      rcases Nat.lt_or_gt_of_ne hneVal with hlt | hgt
      · exact ⟨(i, j), hlt, hij⟩
      · exact ⟨(j, i), hgt, hij.symm⟩
    · right
      simp only [badDep, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨i, S.dep_sub s.1 hi⟩
  have hpCard : badPairs.card ≤ pairs.card * (N / Fintype.card D) := by
    calc badPairs.card
        ≤ ∑ p ∈ pairs, (univ.filter (fun ω => ptAtD M x H p.1 ω = ptAtD M x H p.2 ω)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (N / Fintype.card D) := by
          refine sum_le_sum fun p hp => ?_
          have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
          rw [Nat.le_div_iff_mul_le hD0]
          exact b1_pair_card (S.sel_line p.2) (S.exposes p.2) (ptAtD M x H p.1) (S.pair p.1 p.2 hlt)
      _ = pairs.card * (N / Fintype.card D) := by rw [sum_const, smul_eq_mul]
  have hdCard : badDep.card ≤ M.k * (N * S.depF.card / Fintype.card D) := by
    calc badDep.card
        ≤ ∑ i : Fin M.k, (univ.filter (fun ω => ptAtD M x H i ω ∈ S.depF)).card := card_biUnion_le
      _ ≤ ∑ _i : Fin M.k, (N * S.depF.card / Fintype.card D) := by
          refine sum_le_sum fun i _ => ?_
          rw [Nat.le_div_iff_mul_le hD0]
          exact b1_mem_card (S.sel_line i) (S.exposes i) (fun _ => ()) (fun _ _ => rfl) (fun _ => S.depF)
            S.depF.card (fun _ => le_rfl)
      _ = M.k * (N * S.depF.card / Fintype.card D) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hpCard hdCard))

open Classical in
/-- **Joint hidden-query bound**: accepting `v` hits unopened leaves via `hsel`; refusing `v` hits refusal-hidden
queries via `sel` / `sel₂` leaving `v|_{refDep}` fixed. -/
theorem hUJ [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecJ M x H) (q₂ : ℕ)
    (Z : (Q → D) → Out → Finset Q) (hZ : ∀ H' o, (Z H' o).card ≤ q₂) :
    (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis s.2 i
      ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2))).card
      ≤ Fintype.card (Fin M.k → D) * (S.nH * (Fintype.card C * q₂ / Fintype.card D))
        + (Fintype.card (C × (Fin M.k → D)) * S.nS * q₂ / Fintype.card D
          + Fintype.card (C × (Fin M.k → D)) * S.nD * q₂ / Fintype.card (D × D)) := by
  set N := Fintype.card (C × (Fin M.k → D))
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  have hDD0 : 0 < Fintype.card (D × D) := Fintype.card_pos
  let P : C × (Fin M.k → D) → Prop := fun s => ∃ i, ¬ M.vis s.2 i
    ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2)
  have hsplit : (univ.filter P).card
      = (univ.filter (fun s => P s ∧ S.accepts s.2)).card
        + (univ.filter (fun s => P s ∧ ¬ S.accepts s.2)).card := by
    have h := B1ExposureSpec.card_split P (fun s : C × (Fin M.k → D) => S.accepts s.2)
    omega
  -- Part 1: accepting `v`
  have hAcc : (univ.filter (fun s => P s ∧ S.accepts s.2)).card
      ≤ Fintype.card (Fin M.k → D) * (S.nH * (Fintype.card C * q₂ / Fintype.card D)) := by
    rw [card_filter_prod_right]
    calc ∑ v : Fin M.k → D, (univ.filter (fun c : C => P (c, v) ∧ S.accepts v)).card
        ≤ ∑ _v : Fin M.k → D, S.nH * (Fintype.card C * q₂ / Fintype.card D) := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : S.accepts v
          · let hid : Finset (Fin M.k) := univ.filter (fun i => ¬ M.vis v i)
            let Zv : Out → Finset Q := fun o => Z (M.progVis o H v) o
            have hZv : ∀ o, (Zv o).card ≤ q₂ := fun o => hZ _ o
            have hsub : univ.filter (fun c : C => P (c, v) ∧ S.accepts v)
                ⊆ hid.biUnion (fun i => univ.filter (fun c => M.pts x c H v i ∈ Zv (M.out x c v))) := by
              intro c hc
              obtain ⟨⟨i, hi, hm⟩, -⟩ := (mem_filter.mp hc).2
              exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_filter.mpr ⟨mem_univ _, hm⟩⟩
            calc (univ.filter (fun c : C => P (c, v) ∧ S.accepts v)).card
                ≤ ∑ i ∈ hid, (univ.filter (fun c => M.pts x c H v i ∈ Zv (M.out x c v))).card :=
                  (card_le_card hsub).trans card_biUnion_le
              _ ≤ ∑ _i ∈ hid, (Fintype.card C * q₂ / Fintype.card D) := by
                  refine sum_le_sum fun i hi => ?_
                  have hnv : ¬ M.vis v i := (mem_filter.mp hi).2
                  rw [Nat.le_div_iff_mul_le hD0]
                  exact b1_mem_card (S.hsel_line i v) (S.hexposes i v hv hnv) (fun c => M.out x c v)
                    (S.hout i v hv hnv) Zv q₂ hZv
              _ = hid.card * (Fintype.card C * q₂ / Fintype.card D) := by rw [sum_const, smul_eq_mul]
              _ ≤ S.nH * (Fintype.card C * q₂ / Fintype.card D) := Nat.mul_le_mul_right _ (S.cntH v hv)
          · exact Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ h => hv h.2)) |>.trans (Nat.zero_le _)
      _ = Fintype.card (Fin M.k → D) * (S.nH * (Fintype.card C * q₂ / Fintype.card D)) := by
          rw [sum_const, card_univ, smul_eq_mul]
  -- Part 2: refusing `v`
  let fR : C × (Fin M.k → D) → ({j : Fin M.k // j ∈ S.refDep} → D) := fun ω j => ω.2 j.1
  let ZR : ({j : Fin M.k // j ∈ S.refDep} → D) → Finset Q := fun w => Z (S.pR w) (S.oR w)
  have hZR : ∀ w, (ZR w).card ≤ q₂ := fun w => hZ _ _
  let refHid : Finset (Fin M.k) := univ.filter (fun i => ∃ v, ¬ S.accepts v ∧ ¬ M.vis v i)
  have hRef : (univ.filter (fun s => P s ∧ ¬ S.accepts s.2)).card
      ≤ N * S.nS * q₂ / Fintype.card D + N * S.nD * q₂ / Fintype.card (D × D) := by
    have hsub : univ.filter (fun s => P s ∧ ¬ S.accepts s.2)
        ⊆ refHid.biUnion (fun i => univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω))) := by
      intro ω hω
      obtain ⟨⟨i, hi, hm⟩, hna⟩ := (mem_filter.mp hω).2
      obtain ⟨ho, hp⟩ := S.href ω.1 ω.2 hna
      rw [hp, ho] at hm
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ω.2, hna, hi⟩, mem_filter.mpr ⟨mem_univ _, hm⟩⟩
    have hS : ∀ i ∈ refHid, (univ.filter (fun ω : C × (Fin M.k → D) =>
        ptAtD M x H i ω ∈ ZR (fR ω) ∧ ¬ S.dbl i ω)).card * Fintype.card D
        ≤ (univ.filter (fun ω => ¬ S.dbl i ω)).card * q₂ := by
      intro i hi
      have hri : ∃ v, ¬ S.accepts v ∧ ¬ M.vis v i := (mem_filter.mp hi).2
      exact b1_mem_card_on (S.sel_line i) (ptAtD M x H i) (fun ω => ¬ S.dbl i ω)
        (fun ω e => not_congr (S.dbl_line i ω e)) (fun ω _ => S.exposes i ω)
        fR (fun ω e hnd => funext fun j => S.hsel_ref i ω e hri j.1 j.2 hnd) ZR q₂ hZR
    have hDb : ∀ i ∈ refHid, (univ.filter (fun ω : C × (Fin M.k → D) =>
        ptAtD M x H i ω ∈ ZR (fR ω) ∧ S.dbl i ω)).card * Fintype.card (D × D)
        ≤ (univ.filter (fun ω => S.dbl i ω)).card * q₂ := by
      intro i hi
      have hri : ∃ v, ¬ S.accepts v ∧ ¬ M.vis v i := (mem_filter.mp hi).2
      exact b1_mem_card_on (S.sel₂_line i) (ptAtD M x H i) (fun ω => S.dbl i ω)
        (fun ω e => S.dbl_line₂ i ω e) (fun ω h => S.exposes₂ i ω h)
        fR (fun ω e hd => funext fun j => S.hsel₂_ref i ω e hri j.1 j.2 hd) ZR q₂ hZR
    have sS : (∑ i ∈ refHid, (univ.filter (fun ω : C × (Fin M.k → D) =>
        ptAtD M x H i ω ∈ ZR (fR ω) ∧ ¬ S.dbl i ω)).card) ≤ N * S.nS * q₂ / Fintype.card D := by
      rw [Nat.le_div_iff_mul_le hD0, sum_mul]
      calc ∑ i ∈ refHid, (univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω) ∧ ¬ S.dbl i ω)).card * Fintype.card D
          ≤ ∑ i ∈ refHid, (univ.filter (fun ω => ¬ S.dbl i ω)).card * q₂ := sum_le_sum hS
        _ ≤ ∑ i : Fin M.k, (univ.filter (fun ω => ¬ S.dbl i ω)).card * q₂ :=
            sum_le_sum_of_subset (subset_univ _)
        _ = (∑ i : Fin M.k, (univ.filter (fun ω => ¬ S.dbl i ω)).card) * q₂ := (sum_mul _ _ _).symm
        _ ≤ (N * S.nS) * q₂ := Nat.mul_le_mul_right q₂
            (B1ExposureSpec.sum_card_le (fun i ω => ¬ S.dbl i ω) S.nS S.cntS)
    have sD : (∑ i ∈ refHid, (univ.filter (fun ω : C × (Fin M.k → D) =>
        ptAtD M x H i ω ∈ ZR (fR ω) ∧ S.dbl i ω)).card) ≤ N * S.nD * q₂ / Fintype.card (D × D) := by
      rw [Nat.le_div_iff_mul_le hDD0, sum_mul]
      calc ∑ i ∈ refHid, (univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω) ∧ S.dbl i ω)).card * Fintype.card (D × D)
          ≤ ∑ i ∈ refHid, (univ.filter (fun ω => S.dbl i ω)).card * q₂ := sum_le_sum hDb
        _ ≤ ∑ i : Fin M.k, (univ.filter (fun ω => S.dbl i ω)).card * q₂ :=
            sum_le_sum_of_subset (subset_univ _)
        _ = (∑ i : Fin M.k, (univ.filter (fun ω => S.dbl i ω)).card) * q₂ := (sum_mul _ _ _).symm
        _ ≤ (N * S.nD) * q₂ := Nat.mul_le_mul_right q₂
            (B1ExposureSpec.sum_card_le (fun i ω => S.dbl i ω) S.nD S.cntD)
    calc (univ.filter (fun s => P s ∧ ¬ S.accepts s.2)).card
        ≤ ∑ i ∈ refHid, (univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω))).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ = ∑ i ∈ refHid, ((univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω) ∧ ¬ S.dbl i ω)).card
            + (univ.filter (fun ω => ptAtD M x H i ω ∈ ZR (fR ω) ∧ S.dbl i ω)).card) :=
          sum_congr rfl fun i _ => B1ExposureSpec.card_split (fun ω => ptAtD M x H i ω ∈ ZR (fR ω)) (fun ω => S.dbl i ω)
      _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add sS sD
  rw [hsplit]
  exact Nat.add_le_add hAcc hRef

end B1ExposureSpecJ

end SpecJ

/-! ## 4. Deployed (b1) witness `JDeployedB1WitnessSJ` and D63 zero-knowledge theorem -/

section WitnessJ

open Classical in
structure JB1SpecJ {Q X Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModelD Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X) (H : Q → Dig) where
  S : B1ExposureSpecJ FM x H
  hS : S.nS ≤ jZKShape.chain + jZKShape.leaves
  hD : S.nD ≤ jZKShape.nodes
  hH : S.nH ≤ jZKShape.leaves
  hdep : 2 * S.depF.card ≤ jZKShape.pts

/-- Joint hidden-query budget over `JFullSaltedCoins × (Fin k → Dig)`. -/
noncomputable def jHidBudgetKUJ (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (k : ℕ) : ℕ :=
  Fintype.card (Fin k → Dig) * jHidBudgetKU rJ tJ rB tB + jProgBudgetK rJ tJ rB tB k

theorem jPointCountSpec_hrKUJ (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (k : ℕ) :
    (jHidBudgetKUJ rJ tJ rB tB k : ℝ≥0∞) / Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin k → Dig))
      ≤ jZKShape.δhid + jZKShape.δprog := by
  unfold jHidBudgetKUJ
  rw [Nat.cast_add, ENNReal.add_div]
  refine add_le_add ?_ (jPointCountSpec_hrK rJ tJ rB tB k)
  rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hNV0 : (Fintype.card (Fin k → Dig) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNVt : (Fintype.card (Fin k → Dig) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hC0 : (Fintype.card (JFullSaltedCoins rJ tJ rB tB) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCt : (Fintype.card (JFullSaltedCoins rJ tJ rB tB) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc (Fintype.card (Fin k → Dig) : ℝ≥0∞) * (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞)
        / ((Fintype.card (JFullSaltedCoins rJ tJ rB tB) : ℝ≥0∞) * (Fintype.card (Fin k → Dig) : ℝ≥0∞))
      = (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞) / Fintype.card (JFullSaltedCoins rJ tJ rB tB) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt)]
        have hvv : (Fintype.card (Fin k → Dig) : ℝ≥0∞) * (Fintype.card (Fin k → Dig) : ℝ≥0∞)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hNV0 hNVt
        calc (Fintype.card (Fin k → Dig) : ℝ≥0∞) * (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞)
              * ((Fintype.card (JFullSaltedCoins rJ tJ rB tB) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k → Dig) : ℝ≥0∞)⁻¹)
            = (jHidBudgetKU rJ tJ rB tB : ℝ≥0∞) * (Fintype.card (JFullSaltedCoins rJ tJ rB tB) : ℝ≥0∞)⁻¹
              * ((Fintype.card (Fin k → Dig) : ℝ≥0∞) * (Fintype.card (Fin k → Dig) : ℝ≥0∞)⁻¹) := by ring
          _ = _ := by rw [hvv, mul_one]
    _ ≤ jZKShape.δhid := jPointCountSpec_hrKU rJ tJ rB tB

section JBudgetsJ

variable {Q X Out : Type} [DecidableEq Q]
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {FM : FSModelD Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out} {x : X} {H : Q → Dig}

open Classical in
theorem jB1J_hK (E : JB1SpecJ FM x H) (z : Q) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB FM.k := by
  unfold jProgBudgetK
  dsimp only
  have h := E.S.hK z
  rw [card_dig_eq, card_dig_pair, mul_div_of_dvd' (by positivity) (jB1_h256 rJ tJ rB tB FM.k),
    mul_div_of_dvd' (by positivity) (jB1_h512 rJ tJ rB tB FM.k)] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ E.hS) (Nat.mul_le_mul_right _ E.hD))

open Classical in
theorem jB1J_hKc (E : JB1SpecJ FM x H) (hk : FM.k ≤ jZKShape.pts) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1 H)).card
      ≤ jCollBudgetKc rJ tJ rB tB FM.k := by
  unfold jCollBudgetKc
  dsimp only
  have h := E.S.hKc
  rw [card_dig_eq, mul_div_of_dvd' (by positivity) (jB1_h256 rJ tJ rB tB FM.k)] at h
  refine h.trans ?_
  have h2pairs := two_mul_pairs_le FM.k
  generalize (univ.filter (fun p : Fin FM.k × Fin FM.k => p.1.val < p.2.val)).card = np at h2pairs ⊢
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) / 2 ^ 256 = M
  have htot : np + FM.k * E.S.depF.card ≤ jZKShape.pts * jZKShape.pts := by
    have h1 : 2 * (np + FM.k * E.S.depF.card) ≤ 2 * (jZKShape.pts * jZKShape.pts) := by
      calc 2 * (np + FM.k * E.S.depF.card)
          = 2 * np + FM.k * (2 * E.S.depF.card) := by ring
        _ ≤ FM.k * FM.k + FM.k * jZKShape.pts := Nat.add_le_add h2pairs (Nat.mul_le_mul_left _ E.hdep)
        _ ≤ jZKShape.pts * jZKShape.pts + jZKShape.pts * jZKShape.pts :=
            Nat.add_le_add (Nat.mul_le_mul hk hk) (Nat.mul_le_mul_right _ hk)
        _ = 2 * (jZKShape.pts * jZKShape.pts) := by ring
    omega
  calc np * M + FM.k * (E.S.depF.card * M)
      = (np + FM.k * E.S.depF.card) * M := by ring
    _ ≤ (jZKShape.pts * jZKShape.pts) * M := Nat.mul_le_mul_right _ htot

open Classical in
theorem jB1J_hUJ (E : JB1SpecJ FM x H) (q₂ : ℕ) (Z : (Q → Dig) → Out → Finset Q)
    (hZ : ∀ H' o, (Z H' o).card ≤ q₂) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) => ∃ i, ¬ FM.vis s.2 i
      ∧ FM.pts x s.1 H s.2 i ∈ Z (FM.progVis (FM.out x s.1 s.2) H s.2) (FM.out x s.1 s.2))).card
      ≤ q₂ * jHidBudgetKUJ rJ tJ rB tB FM.k := by
  unfold jHidBudgetKUJ jHidBudgetKU jProgBudgetK
  dsimp only
  have h := E.S.hUJ q₂ Z hZ
  have hC256 : 2 ^ 256 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
    dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jFullSalted_h512 rJ tJ rB tB)
  have hN256 : 2 ^ 256 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) :=
    jB1_h256 rJ tJ rB tB FM.k
  have hN512 : 2 ^ 512 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) :=
    jB1_h512 rJ tJ rB tB FM.k
  rw [card_dig_eq, card_dig_pair,
    mul_div_of_dvd' (by positivity) hC256,
    mul_assoc (Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig))) E.S.nS q₂,
    mul_div_of_dvd' (by positivity) hN256,
    mul_assoc (Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig))) E.S.nD q₂,
    mul_div_of_dvd' (by positivity) hN512] at h
  refine h.trans ?_
  generalize Fintype.card (Fin FM.k → Dig) = NV
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB) / 2 ^ 256 = MC
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) / 2 ^ 256 = M1
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig)) / 2 ^ 512 = M2
  calc NV * (E.S.nH * (q₂ * MC)) + (E.S.nS * q₂ * M1 + E.S.nD * q₂ * M2)
      = q₂ * (NV * (E.S.nH * MC) + (E.S.nS * M1 + E.S.nD * M2)) := by ring
    _ ≤ q₂ * (NV * (jZKShape.leaves * MC) + ((jZKShape.chain + jZKShape.leaves) * M1 + jZKShape.nodes * M2)) :=
        Nat.mul_le_mul_left q₂ (Nat.add_le_add (Nat.mul_le_mul_left NV (Nat.mul_le_mul_right MC E.hH))
          (Nat.add_le_add (Nat.mul_le_mul_right M1 E.hS) (Nat.mul_le_mul_right M2 E.hD)))

end JBudgetsJ

theorem jZKShape_fits_joint : 2 * jZKShape.chain + 3 * jZKShape.leaves + 2 * jZKShape.nodes ≤ 2 ^ 30 := by
  obtain ⟨hl, hn, hc, -, -⟩ := jZKShape_counts
  rw [hl, hn, hc]
  decide

open Classical in
/-- **The (b1) zero-knowledge premise at J v2 with oracle-dependent `dep` and joint `(c, v)` hidden-query exposure.** -/
structure JDeployedB1WitnessSJ {Hdr PB Θ : Type}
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
  FM : Unit → FSModelD (QB Lq) Dig (shieldS0.Tok → ℕ) (JFullSaltedCoins rJ tJ rB tB)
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
  expSpec : ∀ W x H, JB1SpecJ (FM W) x H

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for `jDeployedShieldProtocolS`** from
`JDeployedB1WitnessSJ` (identical conclusion to `B1DepFS.jDeployedS_zkL_and_sem_d63_b1D`). -/
theorem jDeployedS_zkL_and_sem_d63_b1J {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfigS Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (geom : JChunkGeom)
    (W : JDeployedB1WitnessSJ Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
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
  obtain ⟨hbase, hle⟩ := zk_within_target_of_shapeJ (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP hHV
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

end WitnessJ

/-! ## 5. Concrete refusing-`v` `pb-scalar` fixture and `B1ExposureSpecD` failure control -/

section NonVac

/-- Causal 2-point refusing model: point 0 is a salted leaf exposing `c.1 : Fin 4`; point 1 is a refusal-era absorb
exposing `v 0 : Fin 4` alongside a 1-bit mask payload `c.2 : Fin 2` (`|Fin 2| < |Fin 4|`), visible iff `v 1 ≠ 0`. -/
def fxModelJ : FSModelD (Bool × Fin 4 × Fin 2) (Fin 4) Unit (Fin 4 × Fin 2) (Option (Fin 4 × Fin 2)) where
  k := 2
  dep _ _ _ := ∅
  pts _ c _ v i := if i.val = 0 then (false, c.1, 0) else (true, v 0, c.2)
  out _ c v := if v 1 ≠ 0 then some (v 0, c.2) else none
  vis v i := v 1 ≠ 0 ∧ i.val = 1
  vp o _ _ _ := match o with | some (d, m) => (true, d, m) | none => (true, 0, 0)
  causal _ _ _ v v' i h := by
    fin_cases i
    · rfl
    · have h0 : v 0 = v' 0 := h 0 (by decide)
      simp [h0]
  dep_sep _ _ _ _ _ := rfl
  sep _ _ _ _ _ _ := rfl
  vis_pts _ c _ v i hi := by
    obtain ⟨hv1, hi1⟩ := hi
    have hne : i.val ≠ 0 := by omega
    simp [hv1, hne]

def fxSaltLens : B1Lens (Fin 4 × Fin 2) (Fin 4) where
  get c := c.1
  set c e := (e, c.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def fxJointSaltLens : B1Lens ((Fin 4 × Fin 2) × (Fin 2 → Fin 4)) (Fin 4) where
  get ω := ω.1.1
  set ω e := ((e, ω.1.2), ω.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def fxJointV0Lens : B1Lens ((Fin 4 × Fin 2) × (Fin 2 → Fin 4)) (Fin 4) where
  get ω := ω.2 0
  set ω e := (ω.1, fun j => if j = 0 then e else ω.2 j)
  get_set _ _ := by simp
  set_get ω := by ext <;> simp; rename_i j; split_ifs with h <;> simp [h]
  set_set ω e e' := by ext <;> simp; rename_i j; split_ifs <;> rfl

def fxDummyPairLens : B1Lens ((Fin 4 × Fin 2) × (Fin 2 → Fin 4)) (Fin 4 × Fin 4) where
  get ω := (ω.1.1, ω.2 0)
  set ω e := ((e.1, ω.1.2), fun j => if j = 0 then e.2 else ω.2 j)
  get_set _ _ := by simp
  set_get ω := by ext <;> simp; rename_i j; split_ifs with h <;> simp [h]
  set_set ω e e' := by ext <;> simp; rename_i j; split_ifs <;> rfl

open Classical in
/-- Explicit `B1ExposureSpecJ` witnessing satisfiability on the refusing-`v` `pb-scalar` model. -/
noncomputable def fxSpecJ (H : (Bool × Fin 4 × Fin 2) → Fin 4) : B1ExposureSpecJ fxModelJ () H where
  sel i _ := if i.val = 0 then fxJointSaltLens else fxJointV0Lens
  sel_line i ω e := by
    change (if i.val = 0 then fxJointSaltLens else fxJointV0Lens) = _
    rfl
  exposes i ω e e' h := by
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
    rcases hi with h0 | h1
    · simpa [ptAtD, fxModelJ, fxJointSaltLens, h0] using h
    · simpa [ptAtD, fxModelJ, fxJointV0Lens, h1] using h
  pair i' i hlt ω := by
    have h0 : i'.val = 0 := by have := i.isLt; change i.val < 2 at this; omega
    have h1 : i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
    left
    intro e
    simp [ptAtD, fxModelJ, fxJointV0Lens, h0, h1]
  depF := ∅
  dep_sub _ := by simp [fxModelJ]
  dbl _ _ := False
  sel₂ _ _ := fxDummyPairLens
  sel₂_line _ _ _ := rfl
  exposes₂ _ _ h := h.elim
  dbl_line _ _ _ := Iff.rfl
  dbl_line₂ _ _ _ := Iff.rfl
  nS := 2
  nD := 0
  cntS _ := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]; exact le_rfl)
  cntD _ := by simp
  accepts v := v ⟨1, by decide⟩ ≠ 0
  hsel _ _ _ := fxSaltLens
  hsel_line _ _ _ _ := rfl
  hexposes i v hv hnv c e e' h := by
    have hi0 : i.val = 0 := by
      have := i.isLt; change i.val < 2 at this
      by_contra h0
      exact hnv ⟨hv, by omega⟩
    simpa [fxModelJ, fxSaltLens, hi0] using h
  hout _ _ _ _ _ _ := rfl
  nH := 1
  cntH v hv := by
    have hsub : univ.filter (fun i : Fin fxModelJ.k => ¬ fxModelJ.vis v i) ⊆ {(⟨0, by decide⟩ : Fin fxModelJ.k)} := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at hi ⊢
      refine Fin.ext ?_
      change i.val = 0
      have := i.isLt; change i.val < 2 at this
      by_contra h0
      exact hi ⟨hv, by omega⟩
    exact (card_le_card hsub).trans (by rw [card_singleton])
  refDep := ∅
  oR _ := none
  pR _ := H
  href c v hna := by
    have hv1 : v ⟨1, by decide⟩ = 0 := Classical.not_not.mp hna
    refine ⟨?_, ?_⟩
    · change (if v ⟨1, by decide⟩ ≠ 0 then some (v ⟨0, by decide⟩, c.2) else none) = none
      exact ite_eq_right hna
    · funext z
      have hnv : ¬ ∃ i, fxModelJ.vis v i ∧ fxModelJ.vp (fxModelJ.out () c v) H v i = z := by
        rintro ⟨i, hi, -⟩
        exact hi.1 hv1
      simp [FSModelD.progVis, hnv]
  hsel_ref _ _ _ _ _ hj _ := (notMem_empty _ hj).elim
  hsel₂_ref _ _ _ _ _ hj _ := (notMem_empty _ hj).elim

/-- Concrete singleton query `Z₀ _ _ := {(false, 0, 0)}` (`q₂ = 1`): has a positive-probability hidden-query hit on
`fxModelJ` (`(0, 0), fun _ => 0`) and `fxSpecJ.hUJ` gives an evaluated upper bound `96 < 128 = |C × (Fin 2 → D)|`
(probability bound `3/4 < 1`). -/
def fxZ0 : ((Bool × Fin 4 × Fin 2) → Fin 4) → Option (Fin 4 × Fin 2) → Finset (Bool × Fin 4 × Fin 2) :=
  fun _ _ => {(false, 0, 0)}

open Classical in
theorem fx_hit_pos_and_lt_one (H : (Bool × Fin 4 × Fin 2) → Fin 4) :
    0 < (univ.filter (fun s : (Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4) => ∃ i, ¬ fxModelJ.vis s.2 i
      ∧ fxModelJ.pts () s.1 H s.2 i ∈ fxZ0 (fxModelJ.progVis (fxModelJ.out () s.1 s.2) H s.2)
          (fxModelJ.out () s.1 s.2))).card
    ∧ (univ.filter (fun s : (Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4) => ∃ i, ¬ fxModelJ.vis s.2 i
      ∧ fxModelJ.pts () s.1 H s.2 i ∈ fxZ0 (fxModelJ.progVis (fxModelJ.out () s.1 s.2) H s.2)
          (fxModelJ.out () s.1 s.2))).card
      ≤ 96
    ∧ (96 : ℕ) < Fintype.card ((Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.card_pos.mpr ⟨((0, 0), fun _ => 0), ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨⟨0, by decide⟩, fun h => by simp [fxModelJ] at h, ?_⟩
    simp [fxModelJ, fxZ0]
  · have h := (fxSpecJ H).hUJ 1 fxZ0 (fun _ _ => by simp [fxZ0])
    have h96 : Fintype.card (Fin fxModelJ.k → Fin 4) * ((fxSpecJ H).nH * (Fintype.card (Fin 4 × Fin 2) * 1 / Fintype.card (Fin 4)))
        + (Fintype.card ((Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4)) * (fxSpecJ H).nS * 1 / Fintype.card (Fin 4)
          + Fintype.card ((Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4)) * (fxSpecJ H).nD * 1 / Fintype.card (Fin 4 × Fin 4))
        = 96 := by
      simp [fxModelJ, fxSpecJ]
    omega
  · simp [fxModelJ]

/-- **Failure control**: `B1ExposureSpecD` is UNSATISFIABLE on `fxModelJ` (pigeonhole `|Fin 4| > |Fin 2|` at refusing
`v_ref = 0`, index `1`). -/
theorem fx_no_B1ExposureSpecD (H : (Bool × Fin 4 × Fin 2) → Fin 4) :
    IsEmpty (B1ExposureSpecD fxModelJ () H) := by
  refine ⟨fun S => ?_⟩
  let v0 : Fin fxModelJ.k → Fin 4 := fun _ => 0
  let i1 : Fin fxModelJ.k := ⟨1, by decide⟩
  have hnv : ¬ fxModelJ.vis v0 i1 := fun h => h.1 rfl
  have hex := S.hexposes i1 v0 hnv (0, 0)
  have hinj : Function.Injective (fun e : Fin 4 => ((S.hsel i1 v0 (0, 0)).set (0, 0) e).2) := by
    intro e e' he
    apply hex e e'
    show (if i1.val = 0 then (false, ((S.hsel i1 v0 (0, 0)).set (0, 0) e).1, 0)
          else (true, v0 ⟨0, by decide⟩, ((S.hsel i1 v0 (0, 0)).set (0, 0) e).2)) =
         (if i1.val = 0 then (false, ((S.hsel i1 v0 (0, 0)).set (0, 0) e').1, 0)
          else (true, v0 ⟨0, by decide⟩, ((S.hsel i1 v0 (0, 0)).set (0, 0) e').2))
    simp only [i1, Nat.one_ne_zero, ↓reduceIte]
    exact congrArg (fun b => (true, v0 ⟨0, by decide⟩, b)) he
  have hle := Fintype.card_le_of_injective _ hinj
  norm_num at hle

open Classical in
/-- Standard non-vacuity: `fxSpecJ` satisfies `B1ExposureSpecJ` with a positive-probability hidden-query hit and
evaluated joint upper bound `96/128 = 3/4 < 1`, while `B1ExposureSpecD` is provably empty on the same causal refusing
model. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (Bool × Fin 4 × Fin 2) → Fin 4
  premises H := H (false, 0, 0) = 0
  honestAccepts H :=
    Nonempty (B1ExposureSpecJ fxModelJ () H)
      ∧ 0 < (univ.filter (fun s : (Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4) => ∃ i, ¬ fxModelJ.vis s.2 i
          ∧ fxModelJ.pts () s.1 H s.2 i ∈ fxZ0 (fxModelJ.progVis (fxModelJ.out () s.1 s.2) H s.2)
              (fxModelJ.out () s.1 s.2))).card
      ∧ (univ.filter (fun s : (Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4) => ∃ i, ¬ fxModelJ.vis s.2 i
          ∧ fxModelJ.pts () s.1 H s.2 i ∈ fxZ0 (fxModelJ.progVis (fxModelJ.out () s.1 s.2) H s.2)
              (fxModelJ.out () s.1 s.2))).card ≤ 96
      ∧ (96 : ℕ) < Fintype.card ((Fin 4 × Fin 2) × (Fin fxModelJ.k → Fin 4))
      ∧ IsEmpty (B1ExposureSpecD fxModelJ () H)
      ∧ 2 * jZKShape.chain + 3 * jZKShape.leaves + 2 * jZKShape.nodes ≤ 2 ^ 30

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  let H0 : (Bool × Fin 4 × Fin 2) → Fin 4 := fun _ => 0
  have h := fx_hit_pos_and_lt_one H0
  exact ⟨H0, rfl, ⟨fxSpecJ H0⟩, h.1, h.2.1, h.2.2, fx_no_B1ExposureSpecD H0, jZKShape_fits_joint⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint
