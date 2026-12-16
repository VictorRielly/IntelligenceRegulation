/-
Route (b1), D110, finding b1-inadm-2, option (b), twin framework step 3: **per-input exposure specifications for
output-reading models** through the existing `B1HidJoint.JB1SpecJ`.

On a fixed input the visibility of the deployed model does not depend on the coins: at an admissible input every output
has a statement (`o.1 = some _`), at an inadmissible one the output is constant. So the twin needs no new exposure
specification: `atD M x visA hvisA` is the ordinary `FSModelD` (input `Unit`) of `M` at `x` with visibility `visA`, given
`hvisA : vis (out x c v) v = visA v` for every coin `c`; a `JB1SpecJ` of it gives the three counting premises of
`zk_within_target_of_shapeO` at `x` (`hK_atD`, `hKc_atD`, `hUJ_atD`), because the programmed oracle of `atD` at the actual
output is `M`'s (`progVis_atD`). `fixD M x` fixes the input of an `FSModelD` and `fixSpec` carries a `JB1SpecJ` across
(every field is the same term); `fixD_congr` compares two such models field by field.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): for the one-point model of `ZkSOFS` at input `true`, the point is visible
in `atD` and `progVis_atD` holds at a concrete oracle; failure control (`nonVacuity_discriminates`): at input `false`
the point is not visible.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSOFS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSOAtD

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

/-! ## 1. Fixing the input -/

section Fix

variable {Q D X C Out : Type}

/-- **The `FSModelD` of `M` at the input `x`** (input type `Unit`). -/
def fixD (M : FSModelD Q D X C Out) (x : X) : FSModelD Q D Unit C Out where
  k := M.k
  dep _ := M.dep x
  pts _ := M.pts x
  out _ := M.out x
  vis := M.vis
  vp := M.vp
  causal _ := M.causal x
  dep_sep _ := M.dep_sep x
  sep _ := M.sep x
  vis_pts _ := M.vis_pts x

/-- **The `FSModelD` of an output-reading model `M` at the input `x`**, with the visibility `visA` that `M` has at every
output of `x`. -/
def atD (M : FSModelO Q D X C Out) (x : X) (visA : (Fin M.k → D) → Fin M.k → Prop)
    (hvisA : ∀ c v, M.vis (M.out x c v) v = visA v) : FSModelD Q D Unit C Out where
  k := M.k
  dep _ := M.dep x
  pts _ := M.pts x
  out _ := M.out x
  vis := visA
  vp := M.vp
  causal _ := M.causal x
  dep_sep _ := M.dep_sep x
  sep _ := M.sep x
  vis_pts _ c H v i h := M.vis_pts x c H v i (by rw [hvisA c v]; exact h)

/-- Two input-free models with the same `k` and equal fields are equal. -/
theorem mkD_congr (k : ℕ) (dep dep' : Unit → C → (Q → D) → Set Q)
    (pts pts' : Unit → C → (Q → D) → (Fin k → D) → Fin k → Q) (out out' : Unit → C → (Fin k → D) → Out)
    (vis vis' : (Fin k → D) → Fin k → Prop) (vp vp' : Out → (Q → D) → (Fin k → D) → Fin k → Q)
    (h1 h1' h2 h2' h3 h3' h4 h4')
    (hd : dep = dep') (hp : pts = pts') (ho : out = out') (hv : vis = vis') (hq : vp = vp') :
    (FSModelD.mk k dep pts out vis vp h1 h2 h3 h4 : FSModelD Q D Unit C Out) =
      FSModelD.mk k dep' pts' out' vis' vp' h1' h2' h3' h4' := by
  subst hd hp ho hv hq; rfl

/-- **The programmed oracle of `atD` at the actual output is `M`'s.** -/
theorem progVis_atD [DecidableEq Q] (M : FSModelO Q D X C Out) (x : X) (visA : (Fin M.k → D) → Fin M.k → Prop)
    (hvisA : ∀ c v, M.vis (M.out x c v) v = visA v) (c : C) (H : Q → D) (v : Fin M.k → D) :
    M.progVis (M.out x c v) H v = (atD M x visA hvisA).progVis (M.out x c v) H v := by
  unfold FSModelO.progVis FSModelD.progVis
  rw [hvisA c v]
  rfl

variable [DecidableEq Q]

/-- **A `JB1SpecJ` of `M` at `x` is one of `fixD M x` at `()`** (every field is the same term). -/
def fixSpec {rJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointFirstRung}
    {tJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointTailChain}
    {rB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkFirstRung}
    {tB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkTailChain}
    {X' : Type} (M : FSModelD Q Dig X' (JFullSaltedCoins rJ tJ rB tB) Out) (x : X') (H : Q → Dig)
    (E : JB1SpecJ M x H) : JB1SpecJ (fixD M x) () H where
  S :=
    { sel := E.S.sel
      sel_line := E.S.sel_line
      exposes := E.S.exposes
      pair := E.S.pair
      depF := E.S.depF
      dep_sub := E.S.dep_sub
      dbl := E.S.dbl
      sel₂ := E.S.sel₂
      sel₂_line := E.S.sel₂_line
      exposes₂ := E.S.exposes₂
      dbl_line := E.S.dbl_line
      dbl_line₂ := E.S.dbl_line₂
      nS := E.S.nS
      nD := E.S.nD
      cntS := E.S.cntS
      cntD := E.S.cntD
      accepts := E.S.accepts
      hsel := E.S.hsel
      hsel_line := E.S.hsel_line
      hexposes := E.S.hexposes
      hout := E.S.hout
      nH := E.S.nH
      cntH := E.S.cntH
      refDep := E.S.refDep
      oR := E.S.oR
      pR := E.S.pR
      href := E.S.href
      hsel_ref := E.S.hsel_ref
      hsel₂_ref := E.S.hsel₂_ref }
  hS := E.hS
  hD := E.hD
  hH := E.hH
  hdep := E.hdep

theorem fixSpec_counts {rJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointFirstRung}
    {tJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointTailChain}
    {rB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkFirstRung}
    {tB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkTailChain}
    {X' : Type} (M : FSModelD Q Dig X' (JFullSaltedCoins rJ tJ rB tB) Out) (x : X') (H : Q → Dig)
    (E : JB1SpecJ M x H) :
    (fixSpec M x H E).S.nS = E.S.nS ∧ (fixSpec M x H E).S.nD = E.S.nD ∧ (fixSpec M x H E).S.nH = E.S.nH ∧
      (fixSpec M x H E).S.depF = E.S.depF := ⟨rfl, rfl, rfl, rfl⟩

end Fix

/-! ## 2. The three counting premises at an input -/

section Counting

variable {Q X Out : Type} [DecidableEq Q] [Fintype Q]
  {rJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointFirstRung}
  {tJ : ZK60.Lib.SegmentRun.JPrivacy.Level1View.JJointTailChain}
  {rB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkFirstRung}
  {tB : Fin blocks → ZK60.Lib.SegmentRun.JPrivacy.Level1View.JBlkTailChain}

open Classical in
theorem hK_atD (M : FSModelO Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X)
    (visA : (Fin M.k → Dig) → Fin M.k → Prop) (hvisA : ∀ c v, M.vis (M.out x c v) v = visA v) (H : Q → Dig)
    (E : JB1SpecJ (atD M x visA hvisA) () H) (z : Q) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin M.k → Dig) =>
      ∃ i, M.pts x s.1 H s.2 i = z)).card ≤ jProgBudgetK rJ tJ rB tB M.k :=
  jB1J_hK E z

open Classical in
theorem hKc_atD (M : FSModelO Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X)
    (visA : (Fin M.k → Dig) → Fin M.k → Prop) (hvisA : ∀ c v, M.vis (M.out x c v) v = visA v) (H : Q → Dig)
    (E : JB1SpecJ (atD M x visA hvisA) () H) (hk : M.k ≤ jZKShape.pts) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin M.k → Dig) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H)).card
      ≤ jCollBudgetKc rJ tJ rB tB M.k := by
  have hfil : (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin M.k → Dig) =>
      ¬ Function.Injective (M.pts x s.1 H s.2) ∨ ∃ i, M.pts x s.1 H s.2 i ∈ M.dep x s.1 H))
      = univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin (atD M x visA hvisA).k → Dig) =>
        ¬ Function.Injective ((atD M x visA hvisA).pts () s.1 H s.2)
          ∨ ∃ i, (atD M x visA hvisA).pts () s.1 H s.2 i ∈ (atD M x visA hvisA).dep () s.1 H) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [hfil]
  exact jB1J_hKc E hk

open Classical in
theorem hUJ_atD (M : FSModelO Q Dig X (JFullSaltedCoins rJ tJ rB tB) Out) (x : X)
    (visA : (Fin M.k → Dig) → Fin M.k → Prop) (hvisA : ∀ c v, M.vis (M.out x c v) v = visA v) (H : Q → Dig)
    (E : JB1SpecJ (atD M x visA hvisA) () H) (q₂ : ℕ) (Z : (Q → Dig) → Out → Finset Q)
    (hZ : ∀ H' o, (Z H' o).card ≤ q₂) :
    (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin M.k → Dig) => ∃ i, ¬ M.vis (M.out x s.1 s.2) s.2 i
      ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2))).card
      ≤ q₂ * jHidBudgetKUJ rJ tJ rB tB M.k := by
  have hfil : (univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin M.k → Dig) =>
      ∃ i, ¬ M.vis (M.out x s.1 s.2) s.2 i
        ∧ M.pts x s.1 H s.2 i ∈ Z (M.progVis (M.out x s.1 s.2) H s.2) (M.out x s.1 s.2)))
      = univ.filter (fun s : JFullSaltedCoins rJ tJ rB tB × (Fin (atD M x visA hvisA).k → Dig) =>
        ∃ i, ¬ (atD M x visA hvisA).vis s.2 i
          ∧ (atD M x visA hvisA).pts () s.1 H s.2 i ∈ Z ((atD M x visA hvisA).progVis
            ((atD M x visA hvisA).out () s.1 s.2) H s.2) ((atD M x visA hvisA).out () s.1 s.2)) := by
    refine Finset.filter_congr (fun s _ => ?_)
    rw [hvisA s.1 s.2, progVis_atD M x visA hvisA s.1 H s.2]
    rfl
  rw [hfil]
  exact jB1J_hUJ E q₂ Z hZ

end Counting

/-! ## 3. Non-vacuity -/

section NonVac

private theorem fx_hvisA (x : Bool) :
    ∀ (c : Unit) (v : Fin fxModelO.k → Bool), fxModelO.vis (fxModelO.out x c v) v = fun _ => x = true :=
  fun _ _ => rfl

/-- Premise: the input `x`; honest: the point of `atD` at `x` is visible, and `progVis_atD` at a concrete oracle. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := (atD fxModelO x (fun _ _ => x = true) (fx_hvisA x)).vis (fun _ => true) ⟨0, Nat.one_pos⟩ ∧
    fxModelO.progVis (fxModelO.out x () (fun _ => true)) (fun _ => false) (fun _ => true) =
      (atD fxModelO x (fun _ _ => x = true) (fx_hvisA x)).progVis (fxModelO.out x () (fun _ => true))
        (fun _ => false) (fun _ => true)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, rfl, progVis_atD fxModelO true _ (fx_hvisA true) () (fun _ => false) (fun _ => true)⟩

/-- Failure control: at input `false` the point of `atD` is not visible. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := fun h => Bool.false_ne_true h.1

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSOAtD
