/-
D102 step 7, lane J7 closure, session 10 (ruling 04:30:00Z, option (b')): **the extracted table's A rows read the A cut
and root alone**, the core of `hDA` after the tower lane's `wAH` normalization (`JTowerSound/Vx.lean`, `6b249dca2`).

`wAH nA oa oh` is A's words normalized to exactly `nA` words, then H's. So:
* **`jcWAH_getD_lt`**: below `nA` the column's word does not depend on H's column (`oh` replaced by `none`);
* **`jcVxJ_cutA`**: every row `rowIdx b < nA` of `VxJ … cu rt` equals the same row of `VxJ` at the A cut alone
  `(cu.1, [], [])` and the A root alone `(rt.1, none, none)`, at EVERY cut, root and position.
Hence `HbrD4`'s `hDA` holds for a data family `D4` whose A planes read `VxJ`'s rows below `nA` (through `LayJ4.jcLayA`,
whose packed rows are below `36 = nA`) and `DofA cut := D4 (cut, [], []) (rootOfCut … cut, none, none)`
(`rootOfCut_cutsOf` identifies the A root on the run); the instance step waits on the installed `D4` (record plan).

No premise added.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcWAH_fix` (a one-word A column at `nA = 2` beside a one-word H column:
word `1` is the pad `0`, not H's word, which is what `jcWAH_getD_lt` asserts) and the failure fixture `jcWAH_fix_h`
(word `2`, at `nA`, IS H's word, so the bound `r < nA` is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.Vx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.VxA4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (Role srcTab colRow rowIdx)
open ZK60.Circuit (GF)

section A

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **Below `nA` the table's column word is A's alone.** -/
theorem jcWAH_getD_lt (nA : ℕ) (oa oh : Option (Link.ColV L)) (r : ℕ) (hr : r < nA) :
    (wAH L nA oa oh).getD r Fp.zero = (wAH L nA oa none).getD r Fp.zero := by
  rcases oa with _ | a
  · rfl
  · rcases oh with _ | h
    · rfl
    · show ((a.1 ++ List.replicate nA Fp.zero).take nA ++ h.1).getD r Fp.zero
        = ((a.1 ++ List.replicate nA Fp.zero).take nA).getD r Fp.zero
      have hl : r < ((a.1 ++ List.replicate nA Fp.zero).take nA).length := by
        rw [List.length_take, List.length_append, List.length_replicate]
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- **The table's A rows read the A cut and root alone**, at every cut, root and position. -/
theorem jcVxJ_cutA {K : Type} [Field K] [Algebra GF K] {ι : Type} (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (cu : Cuts3 L) (rt : RootsO) (b : Fin kr → Bool) (j : ι) (hb : rowIdx kr b < nA) :
    VxJ (K := K) tags L h64 nA dA dH pos kr rows cu rt b j
      = VxJ (K := K) tags L h64 nA dA dH pos kr rows (cu.1, [], []) (rt.1, none, none) b j := by
  show colRow (K := K) rows (wX tags L h64 nA dA dH pos cu rt j) (rowIdx kr b)
    = colRow (K := K) rows (wX tags L h64 nA dA dH pos (cu.1, [], []) (rt.1, none, none) j) (rowIdx kr b)
  unfold colRow wX
  rw [jcWAH_getD_lt L nA _ _ _ hb, jcWAH_getD_lt L nA _ (colXR tags L h64 .h dH [] none (pos j)) _ hb]

end A

/-! ## Non-vacuity -/

section NonVac

theorem jcWAH_fix :
    (wAH 64 2 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.one], by simp⟩)).getD 1 Fp.zero = Fp.zero := rfl

theorem jcWAH_fix_h :
    (wAH 64 2 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.one], by simp⟩)).getD 2 Fp.zero = Fp.one := rfl

/-- The component's non-vacuity (gate convention): below `nA` the word is A's (here the pad), at `nA` it is H's. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (wAH 64 2 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.one], by simp⟩)).getD 1 Fp.zero
    = (wAH 64 2 (some ⟨[Fp.one], by simp⟩) none).getD 1 Fp.zero
  honestAccepts _ := (wAH 64 2 (some ⟨[Fp.one], by simp⟩) (some ⟨[Fp.one], by simp⟩)).getD 2 Fp.zero = Fp.one

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcWAH_getD_lt 64 2 _ _ 1 (by norm_num), jcWAH_fix_h⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.VxA4
