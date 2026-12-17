/-
Route (b1), D110, finding b1-inadm-2, option (b), twin framework step 1: **receipt models whose visibility reads the
published output** (`FSModelO`) and the one-receipt hybrid step for them (`fs_stepO`).

`FSModelO` is `B1DepFS.FSModelD` with one change: `vis : Out → (Fin k → D) → Fin k → Prop` reads the output, the same
information `vp` already reads, and `vis_pts` is stated at the actual output (`vis (out x c v) v i`). The simulator of the
zero-knowledge proof holds the published output, so it can evaluate `vis`. Everything that does not read `vis` is reused
from `B1DepFS` through the visibility-free view `toD` (`vis := False`): `progEv`, `collEv`, `realEv`, `coll_card`,
`real_count_eq`, `apCountD`, `apBad_cardD`. The twins here are `progVis`, `progVis_agree`, `unprogEv`, `hidEv`,
`unprog_count`, `unprog_law_eq` (verbatim: its event is a function of the output), `hid_cardJO` and `fs_stepO`, with the
same statements and error terms as `B1HidJoint.hid_cardJ` / `fs_stepJ`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-point model whose point is visible exactly when the output is
`true`; at the output `true` the programmed oracle answers the value at the point; failure control
(`nonVacuity_discriminates`): at the output `false` it answers the oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1HidJoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSOFS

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

/-! ## 1. The model -/

/-- **A receipt model whose visibility reads the published output** (`B1DepFS.FSModelD` with `vis` reading `Out`). -/
structure FSModelO (Q D X C Out : Type) where
  k : ℕ
  dep : X → C → (Q → D) → Set Q
  pts : X → C → (Q → D) → (Fin k → D) → Fin k → Q
  out : X → C → (Fin k → D) → Out
  vis : Out → (Fin k → D) → Fin k → Prop
  vp : Out → (Q → D) → (Fin k → D) → Fin k → Q
  causal : ∀ x c H, Causal (pts x c H)
  dep_sep : ∀ x c (H H' : Q → D), (∀ z ∈ dep x c H, H z = H' z) → dep x c H' = dep x c H
  sep : ∀ x c (H H' : Q → D) v, (∀ z ∈ dep x c H, H z = H' z) → pts x c H v = pts x c H' v
  vis_pts : ∀ x c H v i, vis (out x c v) v i → pts x c H v i = vp (out x c v) H v i

namespace FSModelO

variable {Q D X C Out : Type}

/-- The visibility-free view: same points, output and dependency set, nothing visible. -/
abbrev toD (M : FSModelO Q D X C Out) : FSModelD Q D X C Out where
  k := M.k
  dep := M.dep
  pts := M.pts
  out := M.out
  vis _ _ := False
  vp := M.vp
  causal := M.causal
  dep_sep := M.dep_sep
  sep := M.sep
  vis_pts _ _ _ _ _ h := h.elim

variable [DecidableEq Q] [Inhabited D]

/-- The honest prover of the model: ask the oracle at every point in order. -/
def prove (M : FSModelO Q D X C Out) (H : Q → D) (x : X) (c : C) : Out :=
  M.out x c (chainVals (M.pts x c H) H)

theorem prove_toD (M : FSModelO Q D X C Out) (H : Q → D) (x : X) (c : C) : M.prove H x c = M.toD.prove H x c := rfl

open Classical in
/-- The oracle programmed at the points visible at the output `o`. -/
noncomputable def progVis (M : FSModelO Q D X C Out) (o : Out) (H : Q → D) (v : Fin M.k → D) (z : Q) : D :=
  if h : ∃ i, M.vis o v i ∧ M.vp o H v i = z then v h.choose else H z

omit [Inhabited D] in
theorem progVis_agree (M : FSModelO Q D X C Out) (x : X) (c : C) (H : Q → D) (v : Fin M.k → D)
    (hinj : Function.Injective (M.pts x c H v)) (z : Q)
    (hz : ∀ i, ¬ M.vis (M.out x c v) v i → M.pts x c H v i ≠ z) :
    M.progVis (M.out x c v) H v z = ZKHybrid.program (M.pts x c H v) v H z := by
  classical
  unfold progVis
  by_cases hr : ∃ i, M.pts x c H v i = z
  · obtain ⟨i, rfl⟩ := hr
    have hvi : M.vis (M.out x c v) v i := by
      by_contra hn
      exact hz i hn rfl
    have hex : ∃ i', M.vis (M.out x c v) v i' ∧ M.vp (M.out x c v) H v i' = M.pts x c H v i :=
      ⟨i, hvi, (M.vis_pts x c H v i hvi).symm⟩
    rw [dite_eq_left hex, ZKHybrid.program_at hinj]
    have hs := hex.choose_spec
    congr 1
    apply hinj
    rw [M.vis_pts x c H v _ hs.1]
    exact hs.2
  · have hr' : ∀ i, M.pts x c H v i ≠ z := fun i hi => hr ⟨i, hi⟩
    have hex : ¬ ∃ i', M.vis (M.out x c v) v i' ∧ M.vp (M.out x c v) H v i' = z := by
      rintro ⟨i', hv', he⟩
      exact hr' i' ((M.vis_pts x c H v i' hv').trans he)
    rw [dite_eq_right hex, ZKHybrid.program_off _ _ _ z hr']

variable {α : Type}

def unprogEv (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)).run
    (M.progVis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.1 ω.2.2) = true

def hidEv (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ ∃ z ∈ OC.queries (M.progVis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.1 ω.2.2)
      (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)),
    ∃ i, ¬ M.vis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.2.2 i ∧ M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2 i = z

variable [Fintype Q] [Fintype D] [Fintype C]

omit [Inhabited D] in
open Classical in
theorem unprog_count (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool)
    (F : α → Prop) :
    (univ.filter (M.toD.progEv A₁ x A₂ F)).card
        ≤ (univ.filter (M.unprogEv A₁ x A₂ F)).card + (univ.filter (M.toD.collEv A₁ x F)).card
          + (univ.filter (M.hidEv A₁ x A₂ F)).card
      ∧ (univ.filter (M.unprogEv A₁ x A₂ F)).card
        ≤ (univ.filter (M.toD.progEv A₁ x A₂ F)).card + (univ.filter (M.toD.collEv A₁ x F)).card
          + (univ.filter (M.hidEv A₁ x A₂ F)).card := by
  classical
  have hrun : ∀ ω : (Q → D) × (C × (Fin M.k → D)), F (A₁.run ω.1) → ¬ M.toD.collEv A₁ x F ω →
      ¬ M.hidEv A₁ x A₂ F ω →
      (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)).run
          (M.progVis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.1 ω.2.2)
        = (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)).run
          (ZKHybrid.program (M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2) ω.2.2 ω.1) := by
    intro ω hF hc hh
    have hinj : Function.Injective (M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2) := by
      by_contra hn
      exact hc ⟨hF, Or.inl hn⟩
    refine OC.run_eq_of_agree _ (fun z hz => M.progVis_agree _ _ _ _ hinj z (fun i hi hpi => hh ⟨hF, z, hz, i, hi, hpi⟩))
  constructor
  · have hsub : univ.filter (M.toD.progEv A₁ x A₂ F) ⊆
        (univ.filter (M.unprogEv A₁ x A₂ F) ∪ univ.filter (M.toD.collEv A₁ x F)) ∪ univ.filter (M.hidEv A₁ x A₂ F) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
      by_cases hc : M.toD.collEv A₁ x F ω
      · exact Or.inl (Or.inr hc)
      · by_cases hh : M.hidEv A₁ x A₂ F ω
        · exact Or.inr hh
        · refine Or.inl (Or.inl ⟨hω.1, ?_⟩)
          exact (hrun ω hω.1 hc hh).trans hω.2
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  · have hsub : univ.filter (M.unprogEv A₁ x A₂ F) ⊆
        (univ.filter (M.toD.progEv A₁ x A₂ F) ∪ univ.filter (M.toD.collEv A₁ x F)) ∪ univ.filter (M.hidEv A₁ x A₂ F) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
      by_cases hc : M.toD.collEv A₁ x F ω
      · exact Or.inl (Or.inr hc)
      · by_cases hh : M.hidEv A₁ x A₂ F ω
        · exact Or.inr hh
        · refine Or.inl (Or.inl ⟨hω.1, ?_⟩)
          exact (hrun ω hω.1 hc hh).symm.trans hω.2
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

omit [Inhabited D] in
open Classical in
theorem unprog_law_eq [Nonempty C] (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (x x' : α → X)
    (hHV : ∀ a (v : Fin M.k → D), (PMF.uniformOfFintype C).map (fun c => M.out (x a) c v)
      = (PMF.uniformOfFintype C).map (fun c => M.out (x' a) c v))
    (A₂ : α → Out → OC Q D Bool) (F : α → Prop) :
    (univ.filter (M.unprogEv A₁ x A₂ F)).card = (univ.filter (M.unprogEv A₁ x' A₂ F)).card := by
  classical
  rw [card_filter_prod, card_filter_prod]
  refine sum_congr rfl (fun H _ => ?_)
  rw [card_filter_prod_right, card_filter_prod_right]
  refine sum_congr rfl (fun v _ => ?_)
  exact card_eq_of_map_eq (hHV (A₁.run H) v)
    (fun o => F (A₁.run H) ∧ (A₂ (A₁.run H) o).run (M.progVis o H v) = true) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

end FSModelO

/-! ## 2. Joint hidden-query bound and the one-receipt step -/

section JointStep

variable {Q D X C Out α : Type} [DecidableEq Q] [Inhabited D] [Fintype Q] [Fintype D] [Fintype C]

omit [Inhabited D] in
open Classical in
/-- **Joint hidden-query count at fixed `H`** for `FSModelO` (twin of `B1HidJoint.hid_cardJ`). -/
theorem hid_cardJO (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool)
    (F : α → Prop) (q₂ : ℕ) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (KUJ : ℕ)
    (hUJ : ∀ x (H : Q → D) (Z : (Q → D) → Out → Finset Q), (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis (M.out x s.1 s.2) s.2 i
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
              ⊆ univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis (M.out (x (A₁.run H)) s.1 s.2) s.2 i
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
/-- **One receipt, honest on `x` versus honest on `x'`** for `FSModelO` (twin of `B1HidJoint.fs_stepJ`, same error). -/
theorem fs_stepO [Nonempty D] [Nonempty C] (M : FSModelO Q D X C Out) (A₁ : OC Q D α) (q₁ : ℕ)
    (hA₁ : A₁.Bounded q₁) (x x' : α → X)
    (hHV : ∀ a (v : Fin M.k → D), (PMF.uniformOfFintype C).map (fun c => M.out (x a) c v)
      = (PMF.uniformOfFintype C).map (fun c => M.out (x' a) c v))
    (K Kc KUJ q₂ : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card ≤ Kc)
    (hUJ : ∀ x (H : Q → D) (Z : (Q → D) → Out → Finset Q), (∀ H' o, (Z H' o).card ≤ q₂) →
      (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, ¬ M.vis (M.out x s.1 s.2) s.2 i
        ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2))).card ≤ q₂ * KUJ)
    (A₂ : α → Out → OC Q D Bool) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (F : α → Prop) :
    (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.toD.realEv A₁ x A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.toD.realEv A₁ x' A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D)))
      ∧ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.toD.realEv A₁ x' A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.toD.realEv A₁ x A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KUJ)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))) := by
  classical
  have hprogStep : ∀ u : α → X,
      (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
          (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card
        ≤ (univ.filter (M.toD.progEv A₁ u A₂ F)).card
          + (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₁ * K + Kc)
      ∧ (univ.filter (M.toD.progEv A₁ u A₂ F)).card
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
        = univ.filter (M.toD.progEv A₁ u A₂ F) :=
      Finset.filter_congr (fun ω _ => Iff.rfl)
    rw [e] at c1 c2
    exact ⟨c1.trans (Nat.add_le_add_left hb _), c2.trans (Nat.add_le_add_left hb _)⟩
  obtain ⟨px1, px2⟩ := hprogStep x
  obtain ⟨py1, py2⟩ := hprogStep x'
  obtain ⟨ux1, ux2⟩ := FSModelO.unprog_count M A₁ x A₂ F
  obtain ⟨uy1, uy2⟩ := FSModelO.unprog_count M A₁ x' A₂ F
  have hW := FSModelO.unprog_law_eq M A₁ x x' hHV A₂ F
  have cx := FSModelD.coll_card M.toD A₁ x F Kc hKc
  have cy := FSModelD.coll_card M.toD A₁ x' F Kc hKc
  have hx := hid_cardJO M A₁ x A₂ F q₂ hA₂ KUJ hUJ
  have hy' := hid_cardJO M A₁ x' A₂ F q₂ hA₂ KUJ hUJ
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
      (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.toD.realEv A₁ u A₂ F p}
        = ((univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
            (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card : ℝ≥0∞)
          / Fintype.card ((Q → D) × (C × (Fin M.k → D))) := by
    intro u
    rw [FSModelD.real_count_eq M.toD A₁ u A₂ F]
    exact prob_filter _
  have hF : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
      = (NF : ℝ≥0∞) / Fintype.card (Q → D) := prob_filter _
  rw [hreal x, hreal x', hF]
  exact ⟨hconv Rx Ry hxy, hconv Ry Rx hyx⟩


end JointStep

/-! ## 3. Non-vacuity -/

section NonVac

/-- One point (query `0`), visible exactly when the output is `true`. -/
def fxModelO : FSModelO ℕ Bool Bool Unit Bool where
  k := 1
  dep _ _ _ := ∅
  pts _ _ _ _ _ := 0
  out x _ _ := x
  vis o _ _ := o = true
  vp _ _ _ _ := 0
  causal _ _ _ _ _ _ _ := rfl
  dep_sep _ _ _ _ _ := rfl
  sep _ _ _ _ _ _ := rfl
  vis_pts _ _ _ _ _ _ := rfl

/-- Premise: the output `o`; honest: the programmed oracle answers the value `true` at query `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises o := o = true
  honestAccepts o := fxModelO.progVis o (fun _ => false) (fun _ => true) 0 = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨true, rfl, ?_⟩
  show fxModelO.progVis true (fun _ => false) (fun _ => true) 0 = true
  unfold FSModelO.progVis
  have hex : ∃ i, fxModelO.vis true (fun _ => true) i ∧ fxModelO.vp true (fun _ => false) (fun _ => true) i = 0 :=
    ⟨⟨0, Nat.one_pos⟩, rfl, rfl⟩
  rw [dite_eq_left hex]

/-- Failure control: at the output `false` nothing is visible and the oracle (`false`) answers. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := by
  show ¬ fxModelO.progVis false (fun _ => false) (fun _ => true) 0 = true
  unfold FSModelO.progVis
  have hex : ¬ ∃ i, fxModelO.vis false (fun _ => true) i ∧ fxModelO.vp false (fun _ => false) (fun _ => true) i = 0 :=
    fun ⟨_, h, _⟩ => Bool.false_ne_true h
  rw [dite_eq_right hex]
  exact Bool.false_ne_true

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSOFS
