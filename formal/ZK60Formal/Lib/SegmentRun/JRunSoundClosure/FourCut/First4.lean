/-
D102 step 7, lane J7 closure, the four-cut layer's remaining item 2: **`evFirst` at the four-cut instance is the
three-cut first-rung event** when the claim semantics is `withIO4` over an `A`/`H` semantics that reads no fourth cut.

`evFirst` (`JRunSound.lean`) reads the claim semantics only through `TowerTrue`, i.e. at the `.a` and `.h` claims, and
`withIO` changes only `.inp`/`.out`. So:
* `jcTowerTrue_withIO`: `TowerTrue U P (withIO U ev k csAH Xc cu rt) acc ↔ TowerTrue U P (csAH cu rt) acc`;
* **`jcEvFirst_atG`**: for `bi : BlkInst4` with `bi.csX4 = withIO4 U ev k (fun cu _ _ rt => csAH cu rt) Xc4` (the
  `A`/`H` semantics `csAH` is three-cut, as the tower lane's `tieCsX … (VxJ …)` is), at every `G`,
  `evFirst … k (bi.atG … G) G ↔ evFirst … k (bi.at3 csAH) G`, where `bi.at3 csAH` (`jcAt3`) is the three-cut
  instance `bi.base` with `csX := csAH`; it reads no fourth cut. The tower lane's `hFirst` bound at `jcAt3 bi csAH`
  therefore bounds `jrun_knowledge_4c(N)`'s `hFirst` premise (`jcHFirst_of`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the equivalence at every field (the theorem, universally), and the
failure side `jcWithIO_inp`: at `.inp` the `withIO` semantics is `ioSem` of J's matrix, not `csAH` (so the event's
independence of the IO part is a property of `TowerTrue`, not of `withIO`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.End
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.First4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Circuit (gP GF)
open scoped ENNReal

section First

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- `TowerTrue` reads only the `.a`/`.h` claims, which `withIO` leaves to `csAH`. -/
theorem jcTowerTrue_withIO (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : Cuts3 L → RootsO → ℕ → K) (cu : Cuts3 L) (rt : RootsO)
    (P : BlockParams) (acc : Acc) :
    TowerTrue U P (withIO U ev k csAH Xc cu rt) acc ↔ TowerTrue U P (csAH cu rt) acc :=
  Iff.rfl

/-- The three-cut instance of a four-cut block with the claim semantics `csAH` (no fourth cut read). -/
def jcAt3 (bi : BlkInst4 K L SrcC FP S Lay) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) :
    BlkInst K L SrcC FP S Lay :=
  { bi.base with csX := csAH }

/-- **`evFirst` at the four-cut instance read off `G` is the three-cut event at `jcAt3 bi csAH`.** -/
theorem jcEvFirst_atG (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k (fun cu _ _ rt => csAH cu rt) Xc4) (G : QB L → Dig) :
    evFirst U key domain hs hL k (bi.atG key domain hs hL G) G ↔ evFirst U key domain hs hL k (jcAt3 bi csAH) G := by
  unfold evFirst BlkInst4.atG BlkInst4.at jcAt3 BlkInst4.base BlkInst4.at
  rw [hcs]
  exact Iff.rfl

/-- **The tower lane's first-rung bound plugs into the four-cut endpoint's `hFirst`.** -/
theorem jcHFirst_of (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k (fun cu _ _ rt => csAH cu rt) Xc4) (ε : ℝ≥0∞)
    (h3 : prH (evFirst U key domain hs hL k (jcAt3 bi csAH)) ≤ ε) :
    prH (fun G => evFirst U key domain hs hL k (bi.atG key domain hs hL G) G) ≤ ε := by
  have e : (fun G => evFirst U key domain hs hL k (bi.atG key domain hs hL G) G)
      = evFirst U key domain hs hL k (jcAt3 bi csAH) := by
    funext G
    exact propext (jcEvFirst_atG U key domain hs hL ev k bi csAH Xc4 hcs G)
  rw [e]
  exact h3

/-- **Failure side**: at `.inp` the `withIO` semantics is J's IO semantics, not `csAH`. -/
theorem jcWithIO_inp (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : Cuts3 L → RootsO → ℕ → K) (cu : Cuts3 L) (rt : RootsO)
    (c : Block.ZClaim) :
    withIO U ev k csAH Xc cu rt .inp c = ioSem U ev (Xc cu rt) (2 * k + 1) c :=
  rfl

end First

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (K : Type) [Field K] [Algebra GF K] (L : ℕ) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
      (k : ℕ) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : Cuts3 L → RootsO → ℕ → K) (cu : Cuts3 L)
      (rt : RootsO) (P : BlockParams) (acc : Acc),
      TowerTrue U P (withIO U ev k csAH Xc cu rt) acc ↔ TowerTrue U P (csAH cu rt) acc)
    ∧ (∀ (K : Type) [Field K] [Algebra GF K] (L : ℕ) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
      (k : ℕ) (csAH : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (Xc : Cuts3 L → RootsO → ℕ → K) (cu : Cuts3 L)
      (rt : RootsO) (c : Block.ZClaim),
      withIO U ev k csAH Xc cu rt .inp c = ioSem U ev (Xc cu rt) (2 * k + 1) c)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ _ _ _ U ev k csAH Xc cu rt P acc => jcTowerTrue_withIO U ev k csAH Xc cu rt P acc,
    fun _ _ _ _ U ev k csAH Xc cu rt c => jcWithIO_inp U ev k csAH Xc cu rt c⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.First4
