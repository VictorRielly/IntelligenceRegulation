/-
Route (b1), D110, oracle-dependent public dependency sets (`FSModelD`, `B1ExposureSpecD`, `JDeployedB1WitnessSD`).

`ZKW16.FSModel` types `dep : X → C → Set Q` independently of the oracle `H`. That accommodates length-1 public reads,
but Profile J v2 has three length-2 constant public hash chains (`clsStart`: `Tr.newKeyed` → `abLabShape`,
`jcBindBlockOC`: `jcNewOC` → `b6b-outer-profile-key`, `bindJOC`: `jcNewOC` → `joint-classifier-outer-key`): the second
query contains `H d₀` in its 32-byte transcript state, so an `H`-independent `dep` satisfying `sep` must contain all
`2^256` possible second-step queries, violating `2 · |depF| ≤ jZKShape.pts`.

Here `FSModelD` allows `dep : X → C → (Q → D) → Set Q` subject to self-separation
`dep_sep : ∀ x c H H', (∀ z ∈ dep x c H, H z = H' z) → dep x c H' = dep x c H`
(which holds immediately for any prefix-closed public hash chain). The coupling (`apPsi_specD`, `apPhi_specD`) stays
an exact mutual inverse bijection on the good sets because programming outside `dep x c H` preserves `dep x c H`; all
counting lemmas (`apBad_cardD`, `coll_cardD`, `hid_cardD`, `B1ExposureSpecD.hK`/`hKc`/`hU`) already work fibre by
fibre at fixed `H`. Plugging `oneStep_of_fsModelD` into `ZKW16.zeroKnowledge_of_oneStep` yields the EXACT same D63
`ZeroKnowledgeL` and `SemanticHidingL` conclusions at `εzkTarget` and `jPublishedLeak R geom` (`jDeployedS_zkL_and_sem_d63_b1D`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete length-2 public hash chain (`d0 → d1(H) → pts(H(d1 H), c)`)
meets `FSModelD` (`dep_sep`, `sep`) and `B1ExposureSpecD` with `|depF H| ≤ 2` at every oracle, while the failure
control shows `d1 H₀ ≠ d1 H₁` at two oracles differing on `d0` (so no single `H`-independent query covers `d1 H`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Witness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1DepFS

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

/-! ## 1. Chain programming with oracle-dependent, self-separated dependency sets -/

section ProgD

variable {Q D S α : Type} [DecidableEq Q] [Inhabited D] {k : ℕ}

/-- The programmed world's good set with an oracle-dependent dependency set `dep a σ H`. -/
def apGoodID (y : α → S → (Q → D) → (Fin k → D) → Fin k → Q) (A₁ : OC Q D α)
    (dep : α → S → (Q → D) → Set Q) (ω : (Q → D) × (S × (Fin k → D))) : Prop :=
  Function.Injective (y (A₁.run ω.1) ω.2.1 ω.1 ω.2.2)
    ∧ (∀ i, y (A₁.run ω.1) ω.2.1 ω.1 ω.2.2 i ∉ OC.queries ω.1 A₁)
    ∧ ∀ i, y (A₁.run ω.1) ω.2.1 ω.1 ω.2.2 i ∉ dep (A₁.run ω.1) ω.2.1 ω.1

/-- The honest world's good set with an oracle-dependent dependency set `dep a σ H`. -/
def apGoodRD (y : α → S → (Q → D) → (Fin k → D) → Fin k → Q) (A₁ : OC Q D α)
    (dep : α → S → (Q → D) → Set Q) (ω : (Q → D) × (S × (Fin k → D))) : Prop :=
  Function.Injective (y (A₁.run ω.1) ω.2.1 ω.1 (chainVals (y (A₁.run ω.1) ω.2.1 ω.1) ω.1))
    ∧ (∀ i, y (A₁.run ω.1) ω.2.1 ω.1 (chainVals (y (A₁.run ω.1) ω.2.1 ω.1) ω.1) i ∉ OC.queries ω.1 A₁)
    ∧ ∀ i, y (A₁.run ω.1) ω.2.1 ω.1 (chainVals (y (A₁.run ω.1) ω.2.1 ω.1) ω.1) i ∉ dep (A₁.run ω.1) ω.2.1 ω.1

variable {y : α → S → (Q → D) → (Fin k → D) → Fin k → Q} {A₁ : OC Q D α} {dep : α → S → (Q → D) → Set Q}

omit [Inhabited D] in
/-- Programming outside `dep a σ H` leaves `H` unchanged on `dep a σ H`. -/
theorem program_agreeD (a : α) (σ : S) (H : Q → D) (u v : Fin k → D) (hd : ∀ i, y a σ H u i ∉ dep a σ H) :
    ∀ z ∈ dep a σ H, H z = ZKHybrid.program (y a σ H u) v H z :=
  fun z hz => (ZKHybrid.program_off _ _ _ z (fun i hi => hd i (by rw [hi]; exact hz))).symm

/-- **The coupling on the honest good set** with self-separated `dep a σ H`. -/
theorem apPsi_specD (hy : ∀ a σ H, Causal (y a σ H))
    (hdep_sep : ∀ a σ (H H' : Q → D), (∀ z ∈ dep a σ H, H z = H' z) → dep a σ H' = dep a σ H)
    (hsep : ∀ a σ (H H' : Q → D) v, (∀ z ∈ dep a σ H, H z = H' z) → y a σ H v = y a σ H' v)
    (A₂ : α → S → (Fin k → D) → OC Q D Bool) (ω : (Q → D) × (S × (Fin k → D))) (hG : apGoodRD y A₁ dep ω) :
    apGoodID y A₁ dep (apPsi y A₁ ω) ∧ apPhi y A₁ (apPsi y A₁ ω) = ω
      ∧ (apIdeal y A₁ A₂ (apPsi y A₁ ω) ↔ apReal y A₁ A₂ ω) ∧ A₁.run (apPsi y A₁ ω).1 = A₁.run ω.1 := by
  obtain ⟨H, σ, v⟩ := ω
  obtain ⟨hinj, hq, hd⟩ := hG
  simp only at hinj hq hd
  have hw : ∀ i, chainVals (y (A₁.run H) σ H) H i
      = H (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H) i) := chainVals_fix (hy _ σ H) H
  obtain ⟨hrun, hqs⟩ := run_queries_program A₁ (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H)) v H hq
  have hag := program_agreeD (y := y) (dep := dep) (A₁.run H) σ H _ v hd
  have hdepH : dep (A₁.run H) σ (ZKHybrid.program (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H)) v H)
      = dep (A₁.run H) σ H := hdep_sep _ σ H _ hag
  have hyH : ∀ u, y (A₁.run H) σ (ZKHybrid.program (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H)) v H) u
      = y (A₁.run H) σ H u := fun u => (hsep _ σ H _ u hag).symm
  have hback : ZKHybrid.program (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H))
      (chainVals (y (A₁.run H) σ H) H)
      (ZKHybrid.program (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H)) v H) = H := by
    funext z
    by_cases hz : ∃ i, y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H) i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [ZKHybrid.program_at hinj, hw i]
    · have hz' : ∀ i, y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H) i ≠ z := fun i hi => hz ⟨i, hi⟩
      rw [ZKHybrid.program_off _ _ _ z hz', ZKHybrid.program_off _ _ _ z hz']
  have hval : (fun i => ZKHybrid.program (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H)) v H
      (y (A₁.run H) σ H (chainVals (y (A₁.run H) σ H) H) i)) = v := by
    funext i
    exact ZKHybrid.program_at hinj v H i
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hrun⟩
  · show Function.Injective (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
      (chainVals (y (A₁.run H) σ H) H))
    rw [hrun, hyH]
    exact hinj
  · intro i
    show y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H) (chainVals (y (A₁.run H) σ H) H) i
      ∉ OC.queries (ZKHybrid.program _ v H) A₁
    rw [hrun, hyH, hqs]
    exact hq i
  · intro i
    show y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H) (chainVals (y (A₁.run H) σ H) H) i
      ∉ dep (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
    rw [hrun, hyH, hdepH]
    exact hd i
  · show (ZKHybrid.program (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
        (chainVals (y (A₁.run H) σ H) H)) (chainVals (y (A₁.run H) σ H) H) (ZKHybrid.program _ v H),
      (σ, fun i => ZKHybrid.program _ v H (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
        (chainVals (y (A₁.run H) σ H) H) i))) = (H, (σ, v))
    rw [hrun, hyH, hback, hval]
  · show (A₂ (A₁.run (ZKHybrid.program _ v H)) σ (chainVals (y (A₁.run H) σ H) H)).run
        (ZKHybrid.program (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
          (chainVals (y (A₁.run H) σ H) H)) (chainVals (y (A₁.run H) σ H) H) (ZKHybrid.program _ v H)) = true
      ↔ (A₂ (A₁.run H) σ (chainVals (y (A₁.run H) σ H) H)).run H = true
    rw [hrun, hyH, hback]

/-- **The inverse on the programmed good set** with self-separated `dep a σ H`. -/
theorem apPhi_specD (hy : ∀ a σ H, Causal (y a σ H))
    (hdep_sep : ∀ a σ (H H' : Q → D), (∀ z ∈ dep a σ H, H z = H' z) → dep a σ H' = dep a σ H)
    (hsep : ∀ a σ (H H' : Q → D) v, (∀ z ∈ dep a σ H, H z = H' z) → y a σ H v = y a σ H' v)
    (ω : (Q → D) × (S × (Fin k → D))) (hG : apGoodID y A₁ dep ω) :
    apGoodRD y A₁ dep (apPhi y A₁ ω) ∧ apPsi y A₁ (apPhi y A₁ ω) = ω ∧ A₁.run (apPhi y A₁ ω).1 = A₁.run ω.1 := by
  obtain ⟨H, σ, v⟩ := ω
  obtain ⟨hinj, hq, hd⟩ := hG
  simp only at hinj hq hd
  obtain ⟨hrun, hqs⟩ := run_queries_program A₁ (y (A₁.run H) σ H v) v H hq
  have hag := program_agreeD (y := y) (dep := dep) (A₁.run H) σ H v v hd
  have hdepH : dep (A₁.run H) σ (ZKHybrid.program (y (A₁.run H) σ H v) v H) = dep (A₁.run H) σ H :=
    hdep_sep _ σ H _ hag
  have hyH : ∀ u, y (A₁.run H) σ (ZKHybrid.program (y (A₁.run H) σ H v) v H) u = y (A₁.run H) σ H u :=
    fun u => (hsep _ σ H _ u hag).symm
  have hch : chainVals (y (A₁.run H) σ (ZKHybrid.program (y (A₁.run H) σ H v) v H))
      (ZKHybrid.program (y (A₁.run H) σ H v) v H) = v := by
    refine (chainVals_unique (hy _ σ _) _ v (fun i => ?_)).symm
    rw [hyH, ZKHybrid.program_at hinj]
  have hback : ZKHybrid.program (y (A₁.run H) σ H v) (fun i => H (y (A₁.run H) σ H v i))
      (ZKHybrid.program (y (A₁.run H) σ H v) v H) = H := by
    funext z
    by_cases hz : ∃ i, y (A₁.run H) σ H v i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [ZKHybrid.program_at hinj]
    · have hz' : ∀ i, y (A₁.run H) σ H v i ≠ z := fun i hi => hz ⟨i, hi⟩
      rw [ZKHybrid.program_off _ _ _ z hz', ZKHybrid.program_off _ _ _ z hz']
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hrun⟩
  · show Function.Injective (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
      (chainVals (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)) (ZKHybrid.program _ v H)))
    rw [hrun, hch, hyH]
    exact hinj
  · intro i
    show y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
      (chainVals (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)) (ZKHybrid.program _ v H)) i
        ∉ OC.queries (ZKHybrid.program _ v H) A₁
    rw [hrun, hch, hyH, hqs]
    exact hq i
  · intro i
    show y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
      (chainVals (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)) (ZKHybrid.program _ v H)) i
        ∉ dep (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
    rw [hrun, hch, hyH, hdepH]
    exact hd i
  · show (ZKHybrid.program (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)
        (chainVals (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)) (ZKHybrid.program _ v H)))
        (fun i => H (y (A₁.run H) σ H v i)) (ZKHybrid.program _ v H),
      (σ, chainVals (y (A₁.run (ZKHybrid.program _ v H)) σ (ZKHybrid.program _ v H)) (ZKHybrid.program _ v H)))
      = (H, (σ, v))
    rw [hrun, hch, hyH, hback]

open Classical in
/-- **The two worlds' counts** with oracle-dependent, self-separated `dep`. -/
theorem apCountD [Fintype Q] [Fintype D] [Fintype S] (hy : ∀ a σ H, Causal (y a σ H))
    (hdep_sep : ∀ a σ (H H' : Q → D), (∀ z ∈ dep a σ H, H z = H' z) → dep a σ H' = dep a σ H)
    (hsep : ∀ a σ (H H' : Q → D) v, (∀ z ∈ dep a σ H, H z = H' z) → y a σ H v = y a σ H' v)
    (A₂ : α → S → (Fin k → D) → OC Q D Bool) (F : α → Prop) :
    (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apReal y A₁ A₂ ω)).card
        ≤ (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apIdeal y A₁ A₂ ω)).card
          + (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ apGoodID y A₁ dep ω)).card
      ∧ (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apIdeal y A₁ A₂ ω)).card
        ≤ (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apReal y A₁ A₂ ω)).card
          + (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ apGoodID y A₁ dep ω)).card := by
  classical
  have hsr : (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) =>
        (F (A₁.run ω.1) ∧ apReal y A₁ A₂ ω) ∧ apGoodRD y A₁ dep ω)).card
      = (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) =>
        (F (A₁.run ω.1) ∧ apIdeal y A₁ A₂ ω) ∧ apGoodID y A₁ dep ω)).card := by
    refine card_nbij' (apPsi y A₁) (apPhi y A₁) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
      obtain ⟨hG', -, hid, hrun⟩ := apPsi_specD hy hdep_sep hsep A₂ ω hω.2
      exact ⟨⟨by rw [hrun]; exact hω.1.1, hid.mpr hω.1.2⟩, hG'⟩
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
      obtain ⟨hG', hpp, hrun⟩ := apPhi_specD hy hdep_sep hsep ω hω.2
      obtain ⟨-, -, hid, -⟩ := apPsi_specD hy hdep_sep hsep A₂ (apPhi y A₁ ω) hG'
      rw [hpp] at hid
      exact ⟨⟨by rw [hrun]; exact hω.1.1, hid.mp hω.1.2⟩, hG'⟩
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω
      exact (apPsi_specD hy hdep_sep hsep A₂ ω hω.2).2.1
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω
      exact (apPhi_specD hy hdep_sep hsep ω hω.2).2.1
  have hsg : (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apGoodRD y A₁ dep ω)).card
      = (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ apGoodID y A₁ dep ω)).card := by
    refine card_nbij' (apPsi y A₁) (apPhi y A₁) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
      obtain ⟨hG', -, -, hrun⟩ := apPsi_specD hy hdep_sep hsep A₂ ω hω.2
      exact ⟨by rw [hrun]; exact hω.1, hG'⟩
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
      obtain ⟨hG', -, hrun⟩ := apPhi_specD hy hdep_sep hsep ω hω.2
      exact ⟨by rw [hrun]; exact hω.1, hG'⟩
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω
      exact (apPsi_specD hy hdep_sep hsep A₂ ω hω.2).2.1
    · intro ω hω
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hω
      exact (apPhi_specD hy hdep_sep hsep ω hω.2).2.1
  have hsplit : ∀ G : (Q → D) × (S × (Fin k → D)) → Prop,
      (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ G ω)).card
        + (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ G ω)).card
        = (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1))).card := by
    intro G
    rw [← card_filter_add_card_filter_not
      (s := univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1))) G, filter_filter, filter_filter]
  have hbad : (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ apGoodRD y A₁ dep ω)).card
      = (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ apGoodID y A₁ dep ω)).card := by
    have h1 := hsplit (apGoodRD y A₁ dep)
    have h2 := hsplit (apGoodID y A₁ dep)
    omega
  have hcover : ∀ (E G : (Q → D) × (S × (Fin k → D)) → Prop),
      (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ E ω)).card
        ≤ (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => (F (A₁.run ω.1) ∧ E ω) ∧ G ω)).card
          + (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ G ω)).card := by
    intro E G
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    by_cases hg : G ω
    · exact Or.inl ⟨hω, hg⟩
    · exact Or.inr ⟨hω.1, hg⟩
  have hsub : ∀ (E G : (Q → D) × (S × (Fin k → D)) → Prop),
      (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => (F (A₁.run ω.1) ∧ E ω) ∧ G ω)).card
        ≤ (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ E ω)).card := by
    intro E G
    refine card_le_card (fun ω hω => ?_)
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact hω.1
  constructor
  · have a1 := hcover (apReal y A₁ A₂) (apGoodRD y A₁ dep)
    have a2 := hsub (apIdeal y A₁ A₂) (apGoodID y A₁ dep)
    omega
  · have a1 := hcover (apIdeal y A₁ A₂) (apGoodID y A₁ dep)
    have a2 := hsub (apReal y A₁ A₂) (apGoodRD y A₁ dep)
    omega

omit [Inhabited D] in
open Classical in
/-- **The bad set is small, fibre by fibre** at fixed `H`. -/
theorem apBad_cardD [Fintype Q] [Fintype D] [Fintype S] (A₁ : OC Q D α) (q₁ : ℕ) (hA₁ : A₁.Bounded q₁) (K Kc : ℕ)
    (hK : ∀ a (H : Q → D) z, (univ.filter (fun s : S × (Fin k → D) => ∃ i, y a s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ a (H : Q → D), (univ.filter (fun s : S × (Fin k → D) =>
      ¬ Function.Injective (y a s.1 H s.2) ∨ ∃ i, y a s.1 H s.2 i ∈ dep a s.1 H)).card ≤ Kc)
    (F : α → Prop) :
    (univ.filter (fun ω : (Q → D) × (S × (Fin k → D)) => F (A₁.run ω.1) ∧ ¬ apGoodID y A₁ dep ω)).card
      ≤ (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₁ * K + Kc) := by
  classical
  rw [card_filter_prod]
  have hfib : ∀ H : Q → D,
      (univ.filter (fun s : S × (Fin k → D) => F (A₁.run (H, s).1) ∧ ¬ apGoodID y A₁ dep (H, s))).card
      ≤ if F (A₁.run H) then q₁ * K + Kc else 0 := by
    intro H
    by_cases hF : F (A₁.run H)
    · rw [ite_eq_left hF]
      set L := OC.queries H A₁
      have hLlen : L.toFinset.card ≤ q₁ := (List.toFinset_card_le _).trans (OC.length_queries_le H A₁ q₁ hA₁)
      have hsub : univ.filter (fun s : S × (Fin k → D) => F (A₁.run (H, s).1) ∧ ¬ apGoodID y A₁ dep (H, s))
          ⊆ L.toFinset.biUnion (fun z => univ.filter (fun s : S × (Fin k → D) => ∃ i, y (A₁.run H) s.1 H s.2 i = z))
            ∪ univ.filter (fun s : S × (Fin k → D) => ¬ Function.Injective (y (A₁.run H) s.1 H s.2)
              ∨ ∃ i, y (A₁.run H) s.1 H s.2 i ∈ dep (A₁.run H) s.1 H) := by
        intro s hs
        simp only [mem_filter, mem_univ, true_and, apGoodID, not_and_or, not_forall, not_not] at hs
        simp only [mem_union, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
        rcases hs.2 with h | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨_, hi, i, rfl⟩
        · exact Or.inr (Or.inr ⟨i, hi⟩)
      calc (univ.filter (fun s : S × (Fin k → D) => F (A₁.run (H, s).1) ∧ ¬ apGoodID y A₁ dep (H, s))).card
          ≤ (L.toFinset.biUnion (fun z => univ.filter (fun s : S × (Fin k → D) =>
                ∃ i, y (A₁.run H) s.1 H s.2 i = z))).card
              + (univ.filter (fun s : S × (Fin k → D) => ¬ Function.Injective (y (A₁.run H) s.1 H s.2)
                ∨ ∃ i, y (A₁.run H) s.1 H s.2 i ∈ dep (A₁.run H) s.1 H)).card :=
            (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ (∑ _z ∈ L.toFinset, K) + Kc :=
            Nat.add_le_add (card_biUnion_le.trans (sum_le_sum (fun z _ => hK _ H z))) (hKc _ H)
        _ = L.toFinset.card * K + Kc := by rw [sum_const, smul_eq_mul]
        _ ≤ q₁ * K + Kc := Nat.add_le_add_right (Nat.mul_le_mul_right _ hLlen) _
    · rw [ite_eq_right hF]
      refine Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun s _ h => hF h.1)))
  calc ∑ H : Q → D, (univ.filter (fun s : S × (Fin k → D) => F (A₁.run (H, s).1) ∧ ¬ apGoodID y A₁ dep (H, s))).card
      ≤ ∑ H : Q → D, (if F (A₁.run H) then q₁ * K + Kc else 0) := sum_le_sum (fun H _ => hfib H)
    _ = (univ.filter (fun H : Q → D => F (A₁.run H))).card * (q₁ * K + Kc) := by
        rw [← sum_filter, sum_const, smul_eq_mul]

end ProgD

/-! ## 2. Receipt model `FSModelD` and `fs_stepD` -/

/-- **A Fiat–Shamir receipt model with an oracle-dependent, self-separated dependency set `dep x c H`.** -/
structure FSModelD (Q D X C Out : Type) where
  k : ℕ
  dep : X → C → (Q → D) → Set Q
  pts : X → C → (Q → D) → (Fin k → D) → Fin k → Q
  out : X → C → (Fin k → D) → Out
  vis : (Fin k → D) → Fin k → Prop
  vp : Out → (Q → D) → (Fin k → D) → Fin k → Q
  causal : ∀ x c H, Causal (pts x c H)
  dep_sep : ∀ x c (H H' : Q → D), (∀ z ∈ dep x c H, H z = H' z) → dep x c H' = dep x c H
  sep : ∀ x c (H H' : Q → D) v, (∀ z ∈ dep x c H, H z = H' z) → pts x c H v = pts x c H' v
  vis_pts : ∀ x c H v i, vis v i → pts x c H v i = vp (out x c v) H v i

namespace FSModelD

variable {Q D X C Out : Type} [DecidableEq Q] [Inhabited D]

/-- The honest prover of the model: ask the oracle at every point in order. -/
def prove (M : FSModelD Q D X C Out) (H : Q → D) (x : X) (c : C) : Out :=
  M.out x c (chainVals (M.pts x c H) H)

open Classical in
/-- The oracle programmed at the VISIBLE points only. -/
noncomputable def progVis (M : FSModelD Q D X C Out) (o : Out) (H : Q → D) (v : Fin M.k → D) (z : Q) : D :=
  if h : ∃ i, M.vis v i ∧ M.vp o H v i = z then v h.choose else H z

omit [Inhabited D] in
theorem progVis_agree (M : FSModelD Q D X C Out) (x : X) (c : C) (H : Q → D) (v : Fin M.k → D)
    (hinj : Function.Injective (M.pts x c H v)) (z : Q) (hz : ∀ i, ¬ M.vis v i → M.pts x c H v i ≠ z) :
    M.progVis (M.out x c v) H v z = ZKHybrid.program (M.pts x c H v) v H z := by
  classical
  unfold progVis
  by_cases hr : ∃ i, M.pts x c H v i = z
  · obtain ⟨i, rfl⟩ := hr
    have hvi : M.vis v i := by
      by_contra hn
      exact hz i hn rfl
    have hex : ∃ i', M.vis v i' ∧ M.vp (M.out x c v) H v i' = M.pts x c H v i :=
      ⟨i, hvi, (M.vis_pts x c H v i hvi).symm⟩
    rw [dite_eq_left hex, ZKHybrid.program_at hinj]
    have hs := hex.choose_spec
    congr 1
    apply hinj
    rw [M.vis_pts x c H v _ hs.1]
    exact hs.2
  · have hr' : ∀ i, M.pts x c H v i ≠ z := fun i hi => hr ⟨i, hi⟩
    have hex : ¬ ∃ i', M.vis v i' ∧ M.vp (M.out x c v) H v i' = z := by
      rintro ⟨i', hv', he⟩
      exact hr' i' ((M.vis_pts x c H v i' hv').trans he)
    rw [dite_eq_right hex, ZKHybrid.program_off _ _ _ z hr']

variable {α : Type}

def progEv (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)).run
    (ZKHybrid.program (M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2) ω.2.2 ω.1) = true

def unprogEv (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)).run
    (M.progVis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.1 ω.2.2) = true

def collEv (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ (¬ Function.Injective (M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2)
    ∨ ∃ i, M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2 i ∈ M.dep (x (A₁.run ω.1)) ω.2.1 ω.1)

def hidEv (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (ω : (Q → D) × (C × (Fin M.k → D))) : Prop :=
  F (A₁.run ω.1) ∧ ∃ z ∈ OC.queries (M.progVis (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2) ω.1 ω.2.2)
      (A₂ (A₁.run ω.1) (M.out (x (A₁.run ω.1)) ω.2.1 ω.2.2)),
    ∃ i, ¬ M.vis ω.2.2 i ∧ M.pts (x (A₁.run ω.1)) ω.2.1 ω.1 ω.2.2 i = z

def realEv (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool) (F : α → Prop)
    (p : (Q → D) × C) : Prop :=
  F (A₁.run p.1) ∧ (A₂ (A₁.run p.1) (M.prove p.1 (x (A₁.run p.1)) p.2)).run p.1 = true

variable [Fintype Q] [Fintype D] [Fintype C]

omit [Inhabited D] in
open Classical in
theorem unprog_count (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool)
    (F : α → Prop) :
    (univ.filter (M.progEv A₁ x A₂ F)).card
        ≤ (univ.filter (M.unprogEv A₁ x A₂ F)).card + (univ.filter (M.collEv A₁ x F)).card
          + (univ.filter (M.hidEv A₁ x A₂ F)).card
      ∧ (univ.filter (M.unprogEv A₁ x A₂ F)).card
        ≤ (univ.filter (M.progEv A₁ x A₂ F)).card + (univ.filter (M.collEv A₁ x F)).card
          + (univ.filter (M.hidEv A₁ x A₂ F)).card := by
  classical
  have hrun : ∀ ω : (Q → D) × (C × (Fin M.k → D)), F (A₁.run ω.1) → ¬ M.collEv A₁ x F ω →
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
  · refine (card_le_card (s := univ.filter (M.progEv A₁ x A₂ F))
      (t := (univ.filter (M.unprogEv A₁ x A₂ F) ∪ univ.filter (M.collEv A₁ x F)) ∪ univ.filter (M.hidEv A₁ x A₂ F))
      ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    by_cases hc : M.collEv A₁ x F ω
    · exact Or.inl (Or.inr hc)
    · by_cases hh : M.hidEv A₁ x A₂ F ω
      · exact Or.inr hh
      · refine Or.inl (Or.inl ⟨hω.1, ?_⟩)
        rw [hrun ω hω.1 hc hh]
        exact hω.2
  · refine (card_le_card (s := univ.filter (M.unprogEv A₁ x A₂ F))
      (t := (univ.filter (M.progEv A₁ x A₂ F) ∪ univ.filter (M.collEv A₁ x F)) ∪ univ.filter (M.hidEv A₁ x A₂ F))
      ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    by_cases hc : M.collEv A₁ x F ω
    · exact Or.inl (Or.inr hc)
    · by_cases hh : M.hidEv A₁ x A₂ F ω
      · exact Or.inr hh
      · refine Or.inl (Or.inl ⟨hω.1, ?_⟩)
        rw [← hrun ω hω.1 hc hh]
        exact hω.2

omit [Inhabited D] in
open Classical in
theorem unprog_law_eq [Nonempty C] (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x x' : α → X)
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

omit [Inhabited D] in
open Classical in
theorem coll_card (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (F : α → Prop) (Kc : ℕ)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card ≤ Kc) :
    (univ.filter (M.collEv A₁ x F)).card ≤ (univ.filter (fun H : Q → D => F (A₁.run H))).card * Kc := by
  classical
  rw [card_filter_prod]
  calc ∑ H : Q → D, (univ.filter (fun s : C × (Fin M.k → D) => M.collEv A₁ x F (H, s))).card
      ≤ ∑ H : Q → D, (if F (A₁.run H) then Kc else 0) := by
        refine sum_le_sum (fun H _ => ?_)
        by_cases hF : F (A₁.run H)
        · rw [ite_eq_left hF]
          have hsub : univ.filter (fun s : C × (Fin M.k → D) => M.collEv A₁ x F (H, s))
              ⊆ univ.filter (fun s : C × (Fin M.k → D) => ¬ Function.Injective (M.pts (x (A₁.run H)) s.1 H s.2)
                ∨ ∃ i, M.pts (x (A₁.run H)) s.1 H s.2 i ∈ M.dep (x (A₁.run H)) s.1 H) := by
            intro s hs
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2⟩
          exact (card_le_card hsub).trans (hKc (x (A₁.run H)) H)
        · rw [ite_eq_right hF]
          exact Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun s _ h => hF h.1)))
    _ = (univ.filter (fun H : Q → D => F (A₁.run H))).card * Kc := by
        rw [← sum_filter, sum_const, smul_eq_mul]

omit [Inhabited D] in
open Classical in
theorem hid_card (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X) (A₂ : α → Out → OC Q D Bool)
    (F : α → Prop) (q₂ : ℕ) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (KU : ℕ)
    (hU : ∀ x (H : Q → D) (v : Fin M.k → D) (Z : Out → Finset Q), (∀ o, (Z o).card ≤ q₂) →
      (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z (M.out x c v))).card ≤ q₂ * KU) :
    (univ.filter (M.hidEv A₁ x A₂ F)).card
      ≤ (univ.filter (fun H : Q → D => F (A₁.run H))).card * (Fintype.card (Fin M.k → D) * (q₂ * KU)) := by
  classical
  rw [card_filter_prod]
  calc ∑ H : Q → D, (univ.filter (fun s : C × (Fin M.k → D) => M.hidEv A₁ x A₂ F (H, s))).card
      ≤ ∑ H : Q → D, (if F (A₁.run H) then Fintype.card (Fin M.k → D) * (q₂ * KU) else 0) := by
        refine sum_le_sum (fun H _ => ?_)
        by_cases hF : F (A₁.run H)
        · rw [ite_eq_left hF, card_filter_prod_right]
          calc ∑ v : Fin M.k → D, (univ.filter (fun c : C => M.hidEv A₁ x A₂ F (H, (c, v)))).card
              ≤ ∑ _v : Fin M.k → D, q₂ * KU := by
                refine sum_le_sum (fun v _ => ?_)
                let Z : Out → Finset Q := fun o =>
                  (OC.queries (M.progVis o H v) (A₂ (A₁.run H) o)).toFinset
                have hZ : ∀ o, (Z o).card ≤ q₂ := fun o =>
                  (List.toFinset_card_le _).trans (OC.length_queries_le _ _ q₂ (hA₂ _ o))
                have hsub : univ.filter (fun c : C => M.hidEv A₁ x A₂ F (H, (c, v)))
                    ⊆ univ.filter (fun c : C => ∃ i, ¬ M.vis v i
                      ∧ M.pts (x (A₁.run H)) c H v i ∈ Z (M.out (x (A₁.run H)) c v)) := by
                  intro c hc
                  obtain ⟨-, z, hz, i, hi, hpi⟩ := (mem_filter.mp hc).2
                  exact mem_filter.mpr ⟨mem_univ _, i, hi, by rw [hpi]; exact List.mem_toFinset.mpr hz⟩
                exact (card_le_card hsub).trans (hU (x (A₁.run H)) H v Z hZ)
            _ = Fintype.card (Fin M.k → D) * (q₂ * KU) := by rw [sum_const, card_univ, smul_eq_mul]
        · rw [ite_eq_right hF]
          exact Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun s _ h => hF h.1)))
    _ = (univ.filter (fun H : Q → D => F (A₁.run H))).card * (Fintype.card (Fin M.k → D) * (q₂ * KU)) := by
        rw [← sum_filter, sum_const, smul_eq_mul]

theorem real_count_eq [Nonempty D] [Nonempty C] (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (x : α → X)
    (A₂ : α → Out → OC Q D Bool) (F : α → Prop) :
    (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x A₂ F p}
      = (PMF.uniformOfFintype ((Q → D) × (C × (Fin M.k → D)))).toOuterMeasure
          {ω | F (A₁.run ω.1) ∧ apReal (fun a c H v => M.pts (x a) c H v) A₁
            (fun a c v => A₂ a (M.out (x a) c v)) ω} :=
  (apReal_marginal (y := fun a c H v => M.pts (x a) c H v) (fun a c v => A₂ a (M.out (x a) c v)) F).symm

open Classical in
/-- **One receipt, honest on `x` versus honest on `x'`** for `FSModelD` (same error as `ZKW16Step.fs_step`). -/
theorem fs_stepD [Nonempty D] [Nonempty C] (M : FSModelD Q D X C Out) (A₁ : OC Q D α) (q₁ : ℕ)
    (hA₁ : A₁.Bounded q₁) (x x' : α → X)
    (hHV : ∀ a (v : Fin M.k → D), (PMF.uniformOfFintype C).map (fun c => M.out (x a) c v)
      = (PMF.uniformOfFintype C).map (fun c => M.out (x' a) c v))
    (K Kc KU q₂ : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : C × (Fin M.k → D) => ∃ i, M.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : C × (Fin M.k → D) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card ≤ Kc)
    (hU : ∀ x (H : Q → D) (v : Fin M.k → D) (Z : Out → Finset Q), (∀ o, (Z o).card ≤ q₂) →
      (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z (M.out x c v))).card ≤ q₂ * KU)
    (A₂ : α → Out → OC Q D Bool) (hA₂ : ∀ a o, (A₂ a o).Bounded q₂) (F : α → Prop) :
    (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x' A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KU)) : ℕ) : ℝ≥0∞) / Fintype.card C)
      ∧ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x' A₂ F p}
        ≤ (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ x A₂ F p}
          + (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KU)) : ℕ) : ℝ≥0∞) / Fintype.card C) := by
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
    have hy : ∀ a c H, Causal (M.pts (u a) c H) := fun a c H => M.causal _ c H
    have hds : ∀ a c (H H' : Q → D), (∀ z ∈ M.dep (u a) c H, H z = H' z) → M.dep (u a) c H' = M.dep (u a) c H :=
      fun a c H H' h => M.dep_sep _ c H H' h
    have hse : ∀ a c (H H' : Q → D) v, (∀ z ∈ M.dep (u a) c H, H z = H' z) →
        M.pts (u a) c H v = M.pts (u a) c H' v := fun a c H H' v h => M.sep _ c H H' v h
    obtain ⟨c1, c2⟩ := apCountD (y := fun a c H v => M.pts (u a) c H v) (A₁ := A₁)
      (dep := fun a c H => M.dep (u a) c H) hy hds hse (fun a c v => A₂ a (M.out (u a) c v)) F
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
  obtain ⟨ux1, ux2⟩ := unprog_count M A₁ x A₂ F
  obtain ⟨uy1, uy2⟩ := unprog_count M A₁ x' A₂ F
  have hW := unprog_law_eq M A₁ x x' hHV A₂ F
  have cx := coll_card M A₁ x F Kc hKc
  have cy := coll_card M A₁ x' F Kc hKc
  have hx := hid_card M A₁ x A₂ F q₂ hA₂ KU hU
  have hy' := hid_card M A₁ x' A₂ F q₂ hA₂ KU hU
  set NF := (univ.filter (fun H : Q → D => F (A₁.run H))).card with hNF
  set NV := Fintype.card (Fin M.k → D) with hNV
  set Rx := (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
      (fun a c H v => M.pts (x a) c H v) A₁ (fun a c v => A₂ a (M.out (x a) c v)) ω)).card
  set Ry := (univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
      (fun a c H v => M.pts (x' a) c H v) A₁ (fun a c v => A₂ a (M.out (x' a) c v)) ω)).card
  have hB : NF * (q₁ * K + Kc) + (NF * Kc + NF * (NV * (q₂ * KU)))
      + (NF * Kc + NF * (NV * (q₂ * KU))) + NF * (q₁ * K + Kc)
      = NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))) := by ring
  have hxy : Rx ≤ Ry + NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))) := by rw [← hB]; omega
  have hyx : Ry ≤ Rx + NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))) := by rw [← hB]; omega
  have hΩ : Fintype.card ((Q → D) × (C × (Fin M.k → D))) = Fintype.card (Q → D) * (Fintype.card C * NV) := by
    rw [Fintype.card_prod, Fintype.card_prod]
  have hNH0 : (Fintype.card (Q → D) : ℝ≥0∞) ≠ 0 := by simp
  have hNHt : (Fintype.card (Q → D) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hNC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp
  have hNCt : (Fintype.card C : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hNV0 : (NV : ℝ≥0∞) ≠ 0 := by simp [NV]
  have hNVt : (NV : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hconv : ∀ R R' : ℕ, R ≤ R' + NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))) →
      (R : ℝ≥0∞) / Fintype.card ((Q → D) × (C × (Fin M.k → D)))
        ≤ (R' : ℝ≥0∞) / Fintype.card ((Q → D) × (C × (Fin M.k → D)))
          + (NF : ℝ≥0∞) / Fintype.card (Q → D)
            * ((((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (C × (Fin M.k → D))
              + (((2 * (q₂ * KU)) : ℕ) : ℝ≥0∞) / Fintype.card C) := by
    intro R R' h
    rw [hΩ, Fintype.card_prod]
    calc (R : ℝ≥0∞) / ((Fintype.card (Q → D) * (Fintype.card C * NV) : ℕ) : ℝ≥0∞)
        ≤ ((R' + NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))) : ℕ) : ℝ≥0∞)
            / ((Fintype.card (Q → D) * (Fintype.card C * NV) : ℕ) : ℝ≥0∞) := by gcongr
      _ = _ := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hNH0) (Or.inl hNHt), ENNReal.mul_inv (Or.inl hNC0) (Or.inl hNCt)]
          have hvv : (NV : ℝ≥0∞) * (NV : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hNV0 hNVt
          calc ((R' : ℝ≥0∞) + NF * (2 * (q₁ * K + 2 * Kc) + NV * (2 * (q₂ * KU))))
                * ((Fintype.card (Q → D) : ℝ≥0∞)⁻¹ * ((Fintype.card C : ℝ≥0∞)⁻¹ * (NV : ℝ≥0∞)⁻¹))
              = (R' : ℝ≥0∞) * ((Fintype.card (Q → D) : ℝ≥0∞)⁻¹ * ((Fintype.card C : ℝ≥0∞)⁻¹ * (NV : ℝ≥0∞)⁻¹))
                + NF * (Fintype.card (Q → D) : ℝ≥0∞)⁻¹
                  * ((2 * (q₁ * K + 2 * Kc)) * ((Fintype.card C : ℝ≥0∞)⁻¹ * (NV : ℝ≥0∞)⁻¹)
                    + 2 * (q₂ * KU) * (Fintype.card C : ℝ≥0∞)⁻¹ * ((NV : ℝ≥0∞) * (NV : ℝ≥0∞)⁻¹)) := by ring
            _ = _ := by rw [hvv, mul_one]
  have hreal : ∀ u : α → X,
      (PMF.uniformOfFintype ((Q → D) × C)).toOuterMeasure {p | M.realEv A₁ u A₂ F p}
        = ((univ.filter (fun ω : (Q → D) × (C × (Fin M.k → D)) => F (A₁.run ω.1) ∧ apReal
            (fun a c H v => M.pts (u a) c H v) A₁ (fun a c v => A₂ a (M.out (u a) c v)) ω)).card : ℝ≥0∞)
          / Fintype.card ((Q → D) × (C × (Fin M.k → D))) := by
    intro u
    rw [real_count_eq M A₁ u A₂ F]
    exact prob_filter _
  have hF : (PMF.uniformOfFintype (Q → D)).toOuterMeasure {H | F (A₁.run H)}
      = (NF : ℝ≥0∞) / Fintype.card (Q → D) := prob_filter _
  rw [hreal x, hreal x', hF]
  exact ⟨hconv Rx Ry hxy, hconv Ry Rx hyx⟩

end FSModelD

/-! ## 3. Plugging `FSModelD` into `ZKW16.zeroKnowledge_of_oneStep` -/

section ShapeD

variable {Q D Coins : Type} [DecidableEq Q] {M : IntModel} {P : Protocol Q D Coins M} [Inhabited M.Input]
  [Fintype Q] [Fintype D] [Nonempty D] [Fintype Coins] [Nonempty Coins]

open Classical in
theorem oneStep_of_fsModelD [Inhabited D] (W : M.Weights)
    (FM : FSModelD Q D M.Input Coins (P.Stmt × P.Receipt))
    (hP : ∀ H x c, P.prove H W x c = FM.prove H x c)
    (hHV : ∀ x (v : Fin FM.k → D), (PMF.uniformOfFintype Coins).map (fun c => FM.out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => FM.out (standin P W (M.publicPart (M.forward W x), P.leak x)) c v))
    (K Kc KU : ℕ)
    (hK : ∀ x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ K)
    (hKc : ∀ x (H : Q → D), (univ.filter (fun s : Coins × (Fin FM.k → D) =>
      ¬ Function.Injective (FM.pts x s.1 H s.2) ∨ ∃ i, FM.pts x s.1 H s.2 i ∈ FM.dep x s.1 H)).card ≤ Kc)
    (hU : ∀ (q₂ : ℕ) x (H : Q → D) (v : Fin FM.k → D) (Z : (P.Stmt × P.Receipt) → Finset Q),
      (∀ o, (Z o).card ≤ q₂) →
      (univ.filter (fun c => ∃ i, ¬ FM.vis v i ∧ FM.pts x c H v i ∈ Z (FM.out x c v))).card ≤ q₂ * KU) :
    OneStep P W (fun q₁ q₂ => (((2 * (q₁ * K + 2 * Kc)) : ℕ) : ℝ≥0∞) / Fintype.card (Coins × (Fin FM.k → D))
      + (((2 * (q₂ * KU)) : ℕ) : ℝ≥0∞) / Fintype.card Coins) := by
  intro α A₁ q₁ hA₁ x A₂ q₂ hA₂
  have hstd := FSModelD.fs_stepD FM A₁ q₁ hA₁ x
    (fun a => standin P W (M.publicPart (M.forward W (x a)), P.leak (x a)))
    (fun a v => hHV (x a) v) K Kc KU q₂ hK hKc (hU q₂) A₂ hA₂ (fun _ => True)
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
theorem zk_within_target_of_shapeD [Inhabited D] [Inhabited Coins] (Z : ZKShape)
    (pOC : M.Weights → M.Input → Coins → OC Q D (P.Stmt × P.Receipt))
    (hrun : ∀ W H x c, (pOC W x c).run H = P.prove H W x c) (hbd : ∀ W x c, (pOC W x c).Bounded Z.qp)
    (FM : M.Weights → FSModelD Q D M.Input Coins (P.Stmt × P.Receipt))
    (hP : ∀ W H x c, P.prove H W x c = (FM W).prove H x c)
    (hHV : ∀ W x (v : Fin (FM W).k → D), (PMF.uniformOfFintype Coins).map (fun c => (FM W).out x c v)
      = (PMF.uniformOfFintype Coins).map
          (fun c => (FM W).out (standin P W (M.publicPart (M.forward W x), P.leak x)) c v))
    (K Kc KU : M.Weights → ℕ)
    (hK : ∀ W x (H : Q → D) z, (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ∃ i, (FM W).pts x s.1 H s.2 i = z)).card ≤ K W)
    (hKc : ∀ W x (H : Q → D), (univ.filter (fun s : Coins × (Fin (FM W).k → D) =>
      ¬ Function.Injective ((FM W).pts x s.1 H s.2) ∨ ∃ i, (FM W).pts x s.1 H s.2 i ∈ (FM W).dep x s.1 H)).card
        ≤ Kc W)
    (hU : ∀ W (q₂ : ℕ) x (H : Q → D) (v : Fin (FM W).k → D) (Z' : (P.Stmt × P.Receipt) → Finset Q),
      (∀ o, (Z' o).card ≤ q₂) →
      (univ.filter (fun c => ∃ i, ¬ (FM W).vis v i ∧ (FM W).pts x c H v i ∈ Z' ((FM W).out x c v))).card
        ≤ q₂ * KU W)
    (hrK : ∀ W, (K W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ Z.δprog)
    (hrKc : ∀ W, (Kc W : ℝ≥0∞) / Fintype.card (Coins × (Fin (FM W).k → D)) ≤ Z.εcoll)
    (hrKU : ∀ W, (KU W : ℝ≥0∞) / Fintype.card Coins ≤ Z.δhid)
    (a b c r : ℕ) (ha : Z.chain + 2 * Z.leaves + Z.nodes ≤ 2 ^ a) (hb : Z.qp ≤ 2 ^ b) (hb6 : 6 ≤ b)
    (hc : Z.pts ≤ 2 ^ c) (hc' : 2 * c ≤ 132) (hr : r + b + 123 + a ≤ 256) :
    ZeroKnowledge M P (fun q R => ∑ j ∈ range R, zkStep Z q R j)
      ∧ ∀ q R, R ≤ 2 ^ r → ∑ j ∈ range R, zkStep Z q R j ≤ εzkTarget q R := by
  refine ⟨?_, fun q R hR => zkStep_within_target Z a b c r ha hb hb6 hc hc' hr q R hR⟩
  have hzk := zeroKnowledge_of_oneStep (M := M) (P := P) pOC Z.qp hrun hbd
    (fun q₁ q₂ => 2 * ((q₁ : ℝ≥0∞) * Z.δprog) + 4 * Z.εcoll + 2 * ((q₂ : ℝ≥0∞) * Z.δhid))
    (fun W => oneStep_mono W
      (oneStep_of_fsModelD W (FM W) (hP W) (hHV W) (K W) (Kc W) (KU W) (hK W) (hKc W) (hU W))
      (fun q₁ q₂ => fsStep_err_le q₁ q₂ (K W) (Kc W) (KU W)
        (Fintype.card (Coins × (Fin (FM W).k → D))) (Fintype.card Coins) Z.δprog Z.δhid Z.εcoll
        (hrK W) (hrKc W) (hrKU W)))
  exact hzk

end ShapeD

/-! ## 4. Exposure specification `B1ExposureSpecD` and budgets -/

section SpecD

variable {Q D X C Out : Type} [DecidableEq Q]

def ptAtD (M : FSModelD Q D X C Out) (x : X) (H : Q → D) (i : Fin M.k) (ω : C × (Fin M.k → D)) : Q :=
  M.pts x ω.1 H ω.2 i

open Classical in
/-- **The (b1) exposure specification for `FSModelD` at `(x, H)`**: identical to `B1ExposureSpec`, with `dep_sub`
bounding the oracle-dependent `M.dep x c H` at this `H`. -/
structure B1ExposureSpecD (M : FSModelD Q D X C Out) (x : X) (H : Q → D) where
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
  hsel : Fin M.k → (Fin M.k → D) → C → B1Lens C D
  hsel_line : ∀ i v, LineInv (hsel i v)
  hexposes : ∀ i v, ¬ M.vis v i → Exposes (hsel i v) (fun c => M.pts x c H v i)
  hout : ∀ i v, ¬ M.vis v i → ∀ c e, M.out x ((hsel i v c).set c e) v = M.out x c v
  nH : ℕ
  cntH : ∀ v, (univ.filter (fun i => ¬ M.vis v i)).card ≤ nH

namespace B1ExposureSpecD

variable {M : FSModelD Q D X C Out} {x : X} {H : Q → D}

open Classical in
theorem hK [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecD M x H) (z : Q) :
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
    exact (sum_le_sum (fun i _ => hS i)).trans (B1ExposureSpec.sum_card_le (fun i ω => ¬ S.dbl i ω) S.nS S.cntS)
  have sD : (∑ i : Fin M.k, (univ.filter (fun ω : C × (Fin M.k → D) =>
      ptAtD M x H i ω = z ∧ S.dbl i ω)).card) ≤ N * S.nD / Fintype.card (D × D) := by
    rw [Nat.le_div_iff_mul_le hDD0, sum_mul]
    exact (sum_le_sum (fun i _ => hDb i)).trans (B1ExposureSpec.sum_card_le (fun i ω => S.dbl i ω) S.nD S.cntD)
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
        sum_congr rfl (fun i _ => B1ExposureSpec.card_split (fun ω => ptAtD M x H i ω = z) (fun ω => S.dbl i ω))
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add sS sD

open Classical in
theorem hKc [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecD M x H) :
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
theorem hU [Fintype C] [Fintype D] [Nonempty D] (S : B1ExposureSpecD M x H) (q₂ : ℕ) (v : Fin M.k → D)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂) :
    (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))).card
      ≤ S.nH * (Fintype.card C * q₂ / Fintype.card D) := by
  have hD0 : 0 < Fintype.card D := Fintype.card_pos
  let hid : Finset (Fin M.k) := univ.filter (fun i => ¬ M.vis v i)
  have hsub : univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))
      ⊆ hid.biUnion (fun i => univ.filter (fun c => M.pts x c H v i ∈ Z' (M.out x c v))) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hid] at hc ⊢
    exact hc
  calc (univ.filter (fun c => ∃ i, ¬ M.vis v i ∧ M.pts x c H v i ∈ Z' (M.out x c v))).card
      ≤ ∑ i ∈ hid, (univ.filter (fun c => M.pts x c H v i ∈ Z' (M.out x c v))).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ hid, (Fintype.card C * q₂ / Fintype.card D) := by
        refine sum_le_sum fun i hi => ?_
        have hnv : ¬ M.vis v i := (mem_filter.mp hi).2
        rw [Nat.le_div_iff_mul_le hD0]
        exact b1_mem_card (S.hsel_line i v) (S.hexposes i v hnv) (fun c => M.out x c v) (S.hout i v hnv) Z' q₂ hZ
    _ = hid.card * (Fintype.card C * q₂ / Fintype.card D) := by rw [sum_const, smul_eq_mul]
    _ ≤ S.nH * (Fintype.card C * q₂ / Fintype.card D) := Nat.mul_le_mul_right _ (S.cntH v)

end B1ExposureSpecD

end SpecD

/-! ## 5. Deployed (b1) witness `JDeployedB1WitnessSD` and D63 zero-knowledge theorem -/

section WitnessD

open Classical in
structure JB1SpecD {Q X Out : Type} [DecidableEq Q]
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (FM : FSModelD Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X) (H : Q → Dig) where
  S : B1ExposureSpecD FM x H
  hS : S.nS ≤ jZKShape.chain + jZKShape.leaves
  hD : S.nD ≤ jZKShape.nodes
  hH : S.nH ≤ jZKShape.leaves
  hdep : 2 * S.depF.card ≤ jZKShape.pts

section JBudgetsD

variable {Q X Out : Type} [DecidableEq Q]
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {FM : FSModelD Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out} {x : X} {H : Q → Dig}

open Classical in
theorem jB1D_hK (E : JB1SpecD FM x H) (z : Q) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin FM.k → Dig) =>
      ∃ i, FM.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB FM.k := by
  unfold jProgBudgetK
  dsimp only
  have h := E.S.hK z
  rw [card_dig_eq, card_dig_pair, mul_div_of_dvd' (by positivity) (jB1_h256 rJ tJ rB tB FM.k),
    mul_div_of_dvd' (by positivity) (jB1_h512 rJ tJ rB tB FM.k)] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ E.hS) (Nat.mul_le_mul_right _ E.hD))

open Classical in
theorem jB1D_hKc (E : JB1SpecD FM x H) (hk : FM.k ≤ jZKShape.pts) :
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
theorem jB1D_hU (E : JB1SpecD FM x H) (q₂ : ℕ) (v : Fin FM.k → Dig)
    (Z' : Out → Finset Q) (hZ : ∀ o, (Z' o).card ≤ q₂) :
    (univ.filter (fun cs : JFullSaltedCoins rJ tJ rB tB =>
      ∃ i, ¬ FM.vis v i ∧ FM.pts x cs H v i ∈ Z' (FM.out x cs v))).card ≤
      q₂ * jHidBudgetKU rJ tJ rB tB := by
  unfold jHidBudgetKU
  dsimp only
  have h := E.S.hU q₂ v Z' hZ
  have h256 : 2 ^ 256 ∣ Fintype.card (JFullSaltedCoins rJ tJ rB tB) :=
    dvd_trans (pow_dvd_pow 2 (by decide : 256 ≤ 512)) (jFullSalted_h512 rJ tJ rB tB)
  rw [card_dig_eq, mul_div_of_dvd' (by positivity) h256] at h
  refine h.trans ?_
  generalize Fintype.card (JFullSaltedCoins rJ tJ rB tB) / 2 ^ 256 = M
  calc E.S.nH * (q₂ * M) = q₂ * (E.S.nH * M) := by ring
    _ ≤ q₂ * (jZKShape.leaves * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ E.hH)

end JBudgetsD

open Classical in
/-- **The (b1) zero-knowledge premise at J v2 with oracle-dependent public dependency sets (`FSModelD`).** -/
structure JDeployedB1WitnessSD {Hdr PB Θ : Type}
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
  expSpec : ∀ W x H, JB1SpecD (FM W) x H

/-- **D63 `ZeroKnowledgeL` and `SemanticHidingL` at `εzkTarget` for `jDeployedShieldProtocolS`** from
`JDeployedB1WitnessSD` (exact same conclusion as `B1Witness.jDeployedS_zkL_and_sem_d63_b1`). -/
theorem jDeployedS_zkL_and_sem_d63_b1D {Hdr PB Θ : Type}
    {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {R : ClassifyRunPublicP shieldS0}
    {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid}
    {cfg : JDeployedConfigS Hdr PB Θ R}
    {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (geom : JChunkGeom)
    (W : JDeployedB1WitnessSD Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) :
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
  have hbase := (zk_within_target_of_shapeD (M := classifyModelP R) (P := P) jZKShape
    W.pOC W.hrun W.hbd W.FM W.hP hHV
    (fun wt => jProgBudgetK rJ tJ rB tB (W.FM wt).k)
    (fun wt => jCollBudgetKc rJ tJ rB tB (W.FM wt).k)
    (fun _ => jHidBudgetKU rJ tJ rB tB)
    (fun wt x H z => jB1D_hK (W.expSpec wt x H) z)
    (fun wt x H => jB1D_hKc (W.expSpec wt x H) (le_of_eq (W.hk wt)))
    (fun wt q₂ x H v Z' hZ => jB1D_hU (W.expSpec wt x H) q₂ v Z' hZ)
    (fun wt => jPointCountSpec_hrK rJ tJ rB tB (W.FM wt).k)
    (fun wt => jPointCountSpec_hrKc rJ tJ rB tB (W.FM wt).k)
    (fun _ => jPointCountSpec_hrKU rJ tJ rB tB)
    29 29 28 64
    jZKShape_fits.1 jZKShape_fits.2.1 (by decide) jZKShape_fits.2.2 (by decide) (by decide)).1
  have heq : (fun q R' => ∑ j ∈ Finset.range R', ZK60.ZKW16.zkStep jZKShape q R' j) =
      (fun q R' => Budget.total jPrivacyBudget ⟨q, R'⟩) := by
    funext q R'
    exact (jPrivacyBudget_total_eq q R').symm
  rw [heq] at hbase
  exact Privacy.zeroKnowledgeL_and_sem_d63 (M := classifyModelP R) (P := P)
    (jPublishedLeak R geom)
    (leaksAtMost_jPublishedLeak_of_classifyLeakP R geom P
      (jDeployedS_leaksAtMost Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB))
    hbase (fun q R' _ hR' => jPrivacyBudget_le_d63 q R' hR')

end WitnessD

/-! ## 6. Concrete length-2 public chain fixture and failure control -/

section NonVac

/-- Root constant query `d0` of the length-2 fixture. -/
def fxD0 : Bool × Bool := (false, false)

/-- Depth-2 oracle-dependent public query `d1(H) = (false, H d0)`. -/
def fxD1 (H : (Bool × Bool) → Bool) : Bool × Bool := (false, H fxD0)

/-- The length-2 public chain's dependency set `{d0, d1(H)}`, self-separated. -/
def fxDep (H : (Bool × Bool) → Bool) : Finset (Bool × Bool) := {fxD0, fxD1 H}

theorem fxDep_sep (H H' : (Bool × Bool) → Bool) (h : ∀ z ∈ (fxDep H : Set (Bool × Bool)), H z = H' z) :
    (fxDep H' : Set (Bool × Bool)) = (fxDep H : Set (Bool × Bool)) := by
  have h0 : H fxD0 = H' fxD0 := h fxD0 (by simp [fxDep])
  have h1 : fxD1 H' = fxD1 H := by simp [fxD1, h0]
  simp [fxDep, h1]

/-- The length-2 fixture model: one point reading `H (d1 H)` and exposing the coin bit `c` (hidden). -/
def fxModelD : FSModelD (Bool × Bool) Bool Unit Bool Bool where
  k := 1
  dep _ _ H := ↑(fxDep H)
  pts _ c H _ _ := (true, xor (H (fxD1 H)) c)
  out _ _ v := v 0
  vis _ _ := False
  vp _ _ _ _ := (true, false)
  causal _ _ _ _ _ _ _ := rfl
  dep_sep _ _ H H' h := fxDep_sep H H' h
  sep _ _ H H' _ h := by
    funext i
    have h0 : H fxD0 = H' fxD0 := h fxD0 (by simp [fxDep])
    have hd1 : fxD1 H' = fxD1 H := by simp [fxD1, h0]
    have h1 : H (fxD1 H) = H' (fxD1 H) := h (fxD1 H) (by simp [fxDep])
    simp [hd1, h1]
  vis_pts _ _ _ _ _ hi := hi.elim

def fxCoinLens : B1Lens Bool Bool where
  get c := c
  set _ e := e
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def fxPairLens : B1Lens (Bool × (Fin 1 → Bool)) (Bool × Bool) where
  get ω := (ω.1, ω.2 0)
  set _ e := (e.1, fun _ => e.2)
  get_set _ _ := rfl
  set_get ω := by
    refine Prod.ext rfl (funext fun i => ?_)
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]
  set_set _ _ _ := rfl

open Classical in
noncomputable def fxSpecD (H : (Bool × Bool) → Bool) : B1ExposureSpecD fxModelD () H where
  sel _ _ := coinLens fxCoinLens
  sel_line _ _ _ := rfl
  exposes _ ω e e' he := by
    simp only [ptAtD, fxModelD, coinLens, fxCoinLens, Prod.mk.injEq, true_and] at he
    cases H (fxD1 H) <;> cases e <;> cases e' <;> simp_all
  pair i' i hlt := by
    have : i'.val < 1 := i'.isLt
    have : i.val < 1 := i.isLt
    omega
  depF := fxDep H
  dep_sub _ _ hz := hz
  dbl _ _ := False
  sel₂ _ _ := fxPairLens
  sel₂_line _ _ _ := rfl
  exposes₂ _ _ h := h.elim
  dbl_line _ _ _ := Iff.rfl
  dbl_line₂ _ _ _ := Iff.rfl
  nS := 1
  nD := 0
  cntS _ := (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 1))
  cntD _ := by simp
  hsel _ _ _ := fxCoinLens
  hsel_line _ _ _ _ := rfl
  hexposes _ _ _ _ e e' he := by
    simp only [fxModelD, fxCoinLens, Prod.mk.injEq, true_and] at he
    cases H (fxD1 H) <;> cases e <;> cases e' <;> simp_all
  hout _ _ _ _ _ := rfl
  nH := 1
  cntH _ := (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 1))

/-- Omitting the first query `fxD0` from the adaptive dependency set breaks self-separation `dep_sep`. -/
def fxBadDep (H : (Bool × Bool) → Bool) : Set (Bool × Bool) := {fxD1 H}

theorem fxBadDep_not_sep :
    ¬ (∀ H H' : (Bool × Bool) → Bool, (∀ z ∈ fxBadDep H, H z = H' z) → fxBadDep H' = fxBadDep H) := by
  intro hsep
  let H : (Bool × Bool) → Bool := fun p => p.2 = false
  let H' : (Bool × Bool) → Bool := fun _ => false
  have h0 : fxD1 H = (false, true) := by decide
  have h0' : fxD1 H' = (false, false) := by decide
  have hag : ∀ z ∈ fxBadDep H, H z = H' z := by
    intro z hz
    have : z = (false, true) := by simpa [fxBadDep, h0] using hz
    subst this
    decide
  have heq := hsep H H' hag
  have hmem : (false, false) ∈ fxBadDep H := by
    rw [← heq]
    simp [fxBadDep, h0']
  simp [fxBadDep, h0] at hmem

/-- **Non-vacuity**: the concrete length-2 adaptive public chain `{fxD0, fxD1 H}` at an oracle with `fxD1 H ≠ fxD0`
(`|fxDep H| = 2`) satisfies `FSModelD` (`dep_sep`, `sep`) and `B1ExposureSpecD` with positive single-point hit count
bounded by `hK`; failure control: omitting `fxD0` (`fxBadDep`) violates `dep_sep`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (Bool × Bool) → Bool
  premises H := fxD1 H ≠ fxD0 ∧ (fxDep H).card = 2 ∧
    (∀ H', (∀ z ∈ (fxDep H : Set (Bool × Bool)), H z = H' z) →
      (fxDep H' : Set (Bool × Bool)) = (fxDep H : Set (Bool × Bool)))
  honestAccepts H :=
    0 < (univ.filter (fun s : Bool × (Fin 1 → Bool) => ∃ i, fxModelD.pts () s.1 H s.2 i = (true, false))).card ∧
    (univ.filter (fun s : Bool × (Fin 1 → Bool) => ∃ i, fxModelD.pts () s.1 H s.2 i = (true, false))).card
      ≤ Fintype.card (Bool × (Fin 1 → Bool)) * (fxSpecD H).nS / Fintype.card Bool
        + Fintype.card (Bool × (Fin 1 → Bool)) * (fxSpecD H).nD / Fintype.card (Bool × Bool) ∧
    ¬ (∀ H₁ H₂ : (Bool × Bool) → Bool, (∀ z ∈ fxBadDep H₁, H₁ z = H₂ z) → fxBadDep H₂ = fxBadDep H₁)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  let H₁ : (Bool × Bool) → Bool := fun p => p.2 = false
  refine ⟨H₁, ⟨by decide, by decide, fun H' h => fxDep_sep H₁ H' h⟩, ?_, ?_, fxBadDep_not_sep⟩
  · refine Finset.card_pos.mpr ⟨(H₁ (fxD1 H₁), fun _ => false), ?_⟩
    simp [fxModelD, H₁, fxD1, fxD0]
  · exact (fxSpecD H₁).hK (true, false)

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1DepFS
