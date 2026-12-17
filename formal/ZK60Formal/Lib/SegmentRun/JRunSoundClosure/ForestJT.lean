/-
D108, J7 instance: **J's forest roots** for `ForestJ.forestJ`: the root type, the start map `st`, its injectivity
`hinj`, the start premise `hst`, the transcript key set, and the root distinctness facts that
`TwinJT.J7FixedStmtVerifyDataT` reads (`hRT`, `hAR`, `hAT`, `hPR`, `hPT`).

J's run forest has four roots, one per transcript start (`vOCJsF` is a single run transcript; every block's tower,
outer anchor and tower plan start from a constant under `K_open`, `TermPos.jcBindBlockOC_eq`, `jcContextOC_eq`,
`TailRep.tailPos_first`):

* `JRootT`: `run` (`cR`, start `(key, startMsg domain)`), `tower` (`cT`, `(some kO, startMsg firstOpeningProfile)`),
  `anchor` (`cA`, `(some kO, startMsg "b6b-source-bat-outer-anchor")`), `plan` (`cP`,
  `(some kO, startMsg "b6b-native-tower-plan")`);
* `stT` (the start map), **`stT_inj`** (injective when the run key is not `some kO`: the three `K_open` domains are
  distinct strings), **`stT_hst`** (no start decodes as a link: the run's by `hs`, the three constant domains by
  `decodeLink_none_of_long`, evaluated by the kernel), `stT_run` / `stT_tower` / `stT_anchor` / `stT_plan` (the start
  equations in the forms the window and position lemmas read);
* `KsT key kO` (the run key and `K_open`) and **`ksT_J`**: at J's pinned keys (`KeySepJ.litRunJ`, `litOpenJ`) every key
  of `KsT` is in `KeySepJ.jKsJ` (so `KeySepJ.hsep_J` applies); `keyJ_ne` (J's run key is not `some litOpenJ`);
* **`forestJT`**: `ForestJ.forestJ` at these roots; the distinctness facts `rootT_*`.

There is no block root: all 26 blocks share the run root (one transcript), so the tower windows' block split reads the
run chain's position, not its root (the ranged predicate of the coordinator's ruling on option (a)).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at J's keys and the development domain `rungGDomain`, `stT` is injective
and no start decodes as a link; failure fixture `fxSt_collide`: with the run key `some kO` and the run domain the tower
plan's, the start map is not injective (the key premise is load-bearing). No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeySepJ
import ZK60Formal.B6bFirstExec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec (firstOpeningProfile)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (litRunJ litOpenJ jKsJ litRunJ_lit litOpenJ_lit)

/-! ## 1. The roots and their starts -/

/-- **J's run-forest roots**: the run transcript, and per-block tower, outer anchor and tower plan starts (shared by
all blocks: each is a constant start under `K_open`). -/
inductive JRootT
  | run
  | tower
  | anchor
  | plan
  deriving DecidableEq

/-- The outer anchor's domain (`new_tagged("b6b-source-bat-outer-anchor", K_open)`). -/
def anchorDom : List UInt8 := ascii "b6b-source-bat-outer-anchor"

/-- The tower plan's domain (`new_tagged("b6b-native-tower-plan", K_open)`). -/
def planDom : List UInt8 := ascii "b6b-native-tower-plan"

/-- The first rung's domain (`firstOpeningProfile`). -/
def towerDom : List UInt8 := ascii firstOpeningProfile

theorem towerDom_len : (startMsg towerDom).length = 55 := by decide +kernel
theorem anchorDom_len : (startMsg anchorDom).length = 39 := by decide +kernel
theorem planDom_len : (startMsg planDom).length = 33 := by decide +kernel

theorem towerDom_hs : decodeLink (startMsg towerDom) = none :=
  decodeLink_none_of_long _ (by decide +kernel) (by decide +kernel)
theorem anchorDom_hs : decodeLink (startMsg anchorDom) = none :=
  decodeLink_none_of_long _ (by decide +kernel) (by decide +kernel)
theorem planDom_hs : decodeLink (startMsg planDom) = none :=
  decodeLink_none_of_long _ (by decide +kernel) (by decide +kernel)

theorem towerDom_ne_anchorDom : startMsg towerDom ≠ startMsg anchorDom := fun h => by
  have := congrArg List.length h
  rw [towerDom_len, anchorDom_len] at this
  exact absurd this (by decide)

theorem towerDom_ne_planDom : startMsg towerDom ≠ startMsg planDom := fun h => by
  have := congrArg List.length h
  rw [towerDom_len, planDom_len] at this
  exact absurd this (by decide)

theorem anchorDom_ne_planDom : startMsg anchorDom ≠ startMsg planDom := fun h => by
  have := congrArg List.length h
  rw [anchorDom_len, planDom_len] at this
  exact absurd this (by decide)

section Gen

variable {L : ℕ}

/-- **The start map** (run key `key`, run domain `domain`, opening key `kO`). -/
def stT (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (kO : Dig) (h64 : 64 ≤ L) :
    JRootT → QB L
  | .run => (key, ⟨startMsg domain, hL⟩)
  | .tower => (some kO, ⟨startMsg towerDom, by rw [towerDom_len]; omega⟩)
  | .anchor => (some kO, ⟨startMsg anchorDom, by rw [anchorDom_len]; omega⟩)
  | .plan => (some kO, ⟨startMsg planDom, by rw [planDom_len]; omega⟩)

variable (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (kO : Dig) (h64 : 64 ≤ L)

theorem stT_run : stT key domain hL kO h64 .run = (key, ⟨startMsg domain, hL⟩) := rfl

theorem stT_tower (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L) :
    stT key domain hL kO h64 .tower = (some kO, ⟨startMsg (ascii firstOpeningProfile), hLT⟩) := rfl

theorem stT_anchor (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L) :
    stT key domain hL kO h64 .anchor = (some kO, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩) := rfl

theorem stT_plan (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L) :
    stT key domain hL kO h64 .plan = (some kO, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩) := rfl

/-- **`hinj`**: the start map is injective when the run key is not `K_open`. -/
theorem stT_inj (hkey : key ≠ some kO) : Function.Injective (stT key domain hL kO h64) := by
  have hm : ∀ {a b : List UInt8} {ha : a.length ≤ L} {hb : b.length ≤ L} {k k' : Option Dig},
      ((k, ⟨a, ha⟩) : QB L) = (k', ⟨b, hb⟩) → k = k' ∧ a = b := by
    intro a b ha hb k k' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact h
  intro x y h
  cases x <;> cases y <;> first
    | rfl
    | exact absurd (hm h).1 hkey
    | exact absurd (hm h).1.symm hkey
    | exact absurd (hm h).2 towerDom_ne_anchorDom
    | exact absurd (hm h).2 towerDom_ne_planDom
    | exact absurd (hm h).2 anchorDom_ne_planDom
    | exact absurd (hm h).2.symm towerDom_ne_anchorDom
    | exact absurd (hm h).2.symm towerDom_ne_planDom
    | exact absurd (hm h).2.symm anchorDom_ne_planDom

/-- **`hst`**: no start decodes as a link. -/
theorem stT_hst (hs : decodeLink (startMsg domain) = none) :
    ∀ c, decodeLink (stT key domain hL kO h64 c).2.1 = none
  | .run => hs
  | .tower => towerDom_hs
  | .anchor => anchorDom_hs
  | .plan => planDom_hs

/-! ## 2. The key set and the forest -/

/-- **J's run-forest transcript keys**: the run key and `K_open`. -/
def KsT (k : Option Dig) : Prop := k = key ∨ k = some kO

instance : DecidablePred (KsT key kO) := fun _ => instDecidableOr

/-- **At J's pinned keys every forest key is one of J's transcript keys** (`KeySepJ.hsep_J`'s `hKs`). -/
theorem ksT_J : ∀ k, KsT (some litRunJ) litOpenJ k → k ∈ jKsJ := by
  rintro k (rfl | rfl)
  · rw [← litRunJ_lit]
    exact List.mem_cons_self
  · rw [← litOpenJ_lit]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- J's run key is not `K_open`. -/
theorem keyJ_ne : (some litRunJ : Option Dig) ≠ some litOpenJ :=
  fun h => absurd (Option.some.inj h) (by decide)

/-- **J's forest** at these roots. -/
noncomputable def forestJT (R : List UInt8 → Bool) (hkey : key ≠ some kO) (hs : decodeLink (startMsg domain) = none) :
    RunFS.ChainEncF JRootT (ItF R (KsT key kO) L) (QB L) Dig :=
  forestJ R (KsT key kO) L (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
    (stT_hst key domain hL kO h64 hs)

end Gen

/-! ## 3. The root distinctness facts -/

theorem rootT_RT : JRootT.run ≠ JRootT.tower := by decide
theorem rootT_AR : JRootT.anchor ≠ JRootT.run := by decide
theorem rootT_AT : JRootT.anchor ≠ JRootT.tower := by decide
theorem rootT_PR : JRootT.plan ≠ JRootT.run := by decide
theorem rootT_PT : JRootT.plan ≠ JRootT.tower := by decide

/-! ## Non-vacuity -/

/-- The development domain's start length. -/
theorem rungG_len : (startMsg rungGDomain).length ≤ 64 := by decide

/-- **Failure fixture**: with the run key `some kO` and the run domain the tower plan's, the start map collides (the
run and the plan roots have one start). -/
theorem fxSt_collide (kO : Dig) :
    ¬ Function.Injective (stT (L := 64) (some kO) planDom (by rw [planDom_len]; omega) kO le_rfl) := by
  intro h
  exact absurd (h (a₁ := .run) (a₂ := .plan) rfl) (by decide)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kO := kO = litOpenJ
  honestAccepts kO := Function.Injective (stT (L := 64) (some litRunJ) rungGDomain rungG_len kO le_rfl)
    ∧ (∀ c, decodeLink (stT (L := 64) (some litRunJ) rungGDomain rungG_len kO le_rfl c).2.1 = none)
    ∧ ¬ Function.Injective (stT (L := 64) (some kO) planDom (by rw [planDom_len]; omega) kO le_rfl)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨litOpenJ, rfl, stT_inj _ _ _ _ _ keyJ_ne, stT_hst _ _ _ _ _ startMsg_ok_rungG, fxSt_collide litOpenJ⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT
