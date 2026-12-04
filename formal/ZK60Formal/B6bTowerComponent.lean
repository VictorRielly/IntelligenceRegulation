/-
D102 step 4 (`ZK60_D102_LEAN_COMPONENTS.md` §4 row 4; D63 profile J): **the B6b row-fold tower as one component**:
its soundness budget and its zero knowledge, both over the list of its rungs, bundled for a geometry.

* `TowerComponent F g fieldSq`: for a tower geometry `g` (`TowerGeom`: the first rung, the middle rungs, BASE),
  (1) the proved soundness terms `g.provedFull fieldSq` (`B6bFirstSound.lean`: the first rung's `Rung.firstErr`, each
  middle rung's `Rung.laterErr`, BASE's `Rung.baseErr`; each an explicit function of the rung's numbers and `p²`,
  D103) are within the accounting's allowance `g.allowance fieldSq` (`B6bTowerGeom.lean`), and (2) the tower hides,
  first rung included (`TowerGeom.Hides`, `B6bTowerChain.lean`, proved by induction on the list of rungs).
* `TowerGeom.component_of`: a geometry meeting the side conditions (`TowerGeom.chainOk`) whose budget fits is a
  component.
* **`blockTowerV2_component`**, **`jointTower_component`**: the installed /2 block tower and J's tower at
  `p = gP` (Goldilocks), from `blockTowerV2_provedFull_le_allowance` (proved `2^-104.0179` against `2^-104.0138`) and
  `jointTower_provedFull_le_allowance` (`2^-104.9439` against `2^-104.7522`), and `*_hidesAll`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bTowerChain
import ZK60Formal.B6bFirstSound

set_option autoImplicit false

namespace ZK60.B6b

/-- **The B6b tower as one component**: its proved soundness terms within its allowance, and its zero knowledge over
all its rungs. -/
structure TowerComponent (F : Type) [Field F] [Fintype F] (g : TowerGeom) (fieldSq : ℚ) : Prop where
  sound_le : g.provedFull fieldSq ≤ g.allowance fieldSq
  hides : g.Hides F

/-- A geometry meeting the side conditions whose budget fits is a component. -/
theorem TowerGeom.component_of {F : Type} [Field F] [Fintype F] (g : TowerGeom) {fieldSq : ℚ}
    (hok : g.chainOk = true) (hle : g.provedFull fieldSq ≤ g.allowance fieldSq) : TowerComponent F g fieldSq :=
  ⟨hle, g.hides_of_chainOk hok⟩

/-- **The installed /2 block tower is a component** at the Goldilocks `p²`. -/
theorem blockTowerV2_component (F : Type) [Field F] [Fintype F] :
    TowerComponent F blockTowerV2 ((ZK60.Circuit.gP : ℚ) ^ 2) :=
  blockTowerV2.component_of blockTowerV2_chainOk blockTowerV2_provedFull_le_allowance

/-- **J's tower is a component** at the Goldilocks `p²`. -/
theorem jointTower_component (F : Type) [Field F] [Fintype F] :
    TowerComponent F ZK60.J.tower ((ZK60.Circuit.gP : ℚ) ^ 2) :=
  ZK60.J.tower.component_of jointTower_chainOk jointTower_provedFull_le_allowance

end ZK60.B6b
